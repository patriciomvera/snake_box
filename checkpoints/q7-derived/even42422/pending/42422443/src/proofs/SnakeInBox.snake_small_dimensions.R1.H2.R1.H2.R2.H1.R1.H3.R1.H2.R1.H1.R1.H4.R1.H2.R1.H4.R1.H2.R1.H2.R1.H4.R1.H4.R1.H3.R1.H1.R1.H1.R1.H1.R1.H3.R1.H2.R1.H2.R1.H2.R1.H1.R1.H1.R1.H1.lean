import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s34508 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13087522846) (lf 155655) (lf 155655)) (node (lf 95119098552453) (lf 8412471985918548705304) (lf 95119098552453) (lf 95119098552453)) (node (lf 127557309112518) (lf 990890333842407438) (lf 127557309112518) (lf 127557309112518)) (node (lf 68727060930667) (lf 108861986488346) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 229389) (lf 1135014320024813612) (lf 229389) (lf 229389)) (node (lf 33538124849165) (lf 900818891990007836) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553853078) (lf 8190984947447971807240) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1728691) (lf 9445804910420125663264) (lf 1728691) (lf 1728691))) (node (node (lf 405355854314045467) (lf 1144050654123114616) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 8120705081) (lf 6862999537914772619308) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612375) (lf 8707502790911056789516) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224768221) (lf 8781695117560772362300) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 105014166282383) (lf 105565196386356) (lf 105014166282383) (lf 105014166282383)) (node (lf 103915996946589) (lf 1008923977697722454) (lf 103915996946589) (lf 103915996946589)) (node (lf 134705812644005) (lf 84671925010446) (lf 134705812644005) (lf 134705812644005)) (lf 141304358772929))) (node (node (node (lf 1335443) (lf 1736899) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 7896044216647034552344) (lf 6912598055) (lf 6912598055)) (node (lf 5436465223) (lf 11006271524) (lf 5436465223) (lf 5436465223)) (node (lf 138554371817644) (lf 8781587012478017601562) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 95667109314694) (lf 1144021520219095098) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403384938639) (lf 1135017067730141212) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967087323) (lf 7674539163777948139528) (lf 14967087323) (lf 14967087323)) (node (lf 16443547861) (lf 8117504231320823922724) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 92369446043676) (lf 1286173) (lf 1286173)) (node (lf 4094124059) (lf 1035937877001551916) (lf 4094124059) (lf 4094124059)) (node (lf 70925010329681) (lf 8117288045344570212364) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513899808129212) (lf 8781641085360360095824) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 35736342749213) (lf 123158187999296) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341871) (lf 1008923978503028822) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 8707583856803861233678) (lf 128108608413863) (lf 128108608413863)) (lf 3522857))) (node (node (node (lf 4765048839) (lf 878297595049787416) (lf 4765048839) (lf 4765048839)) (node (lf 10920940888539839889416) (lf 1035944472729141272) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7516979281) (lf 14764925020) (lf 7516979281) (lf 7516979281)) (node (lf 131407344877742) (lf 8560027928508030550048) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2080579607) (lf 139651400097918) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447589) (lf 8265006123018195828766) (lf 103916265447589) (lf 103916265447589)) (node (lf 68175962783772) (lf 103363220307976) (lf 68175962783772) (lf 68175962783772)) (node (lf 113643749955258445950943288) (lf 140750105870396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384602653) (lf 123155906297886) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504365) (lf 954868686198931508) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345490641) (lf 140746884644876) (lf 141302345490641) (lf 141302345490641)) (node (lf 140203773386943) (lf 9445795942803289505896) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677893785) (lf 15436775526) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241696) (lf 1117015860944175200) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454227497) (lf 130851414065166) (lf 62129454227497) (lf 62129454227497)) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 1116978478823964700) (lf 92919001325703) (lf 92919001325703)) (node (lf 3959808045) (lf 954849992890368028) (lf 3959808045) (lf 3959808045)) (node (lf 134155184283858) (lf 1062958375723958342) (lf 134155184283858) (lf 134155184283858)) (node (lf 13577380161132323209296) (lf 8560181050895361425440) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 204809) (lf 1135030264486920288) (lf 204809) (lf 204809)) (node (lf 1564851) (lf 1117002670025932840) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 8707800026287440527368) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 129757136912476) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084556) (lf 98967589650476) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557187765) (lf 109964048597056) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504023779) (lf 9445669791436188024844) (lf 15504023779) (lf 15504023779)) (lf 70927023611969)) (node (node (lf 1017911383462019235) (lf 136354877866086) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1859779) (lf 1044933528968298504) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425576) (lf 9445723835731228196878) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 7084324427007554584600) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249747592) (lf 936847139119169562) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930605) (lf 127553684439066) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049477) (lf 837768496066019380) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 900822190524940316) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120885273) (lf 5903597689503081414664) (lf 8120885273) (lf 8120885273)) (node (lf 8121131109) (lf 120957285662756) (lf 8121131109) (lf 8121131109))) (node (node (lf 102815008792731) (lf 94568200896536) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 8412526040109193527340) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708973726) (lf 6936669403027247153164) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224719085) (lf 9445669823322025230406) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 105014032031887) (lf 138550545711156) (lf 105014032031887) (lf 105014032031887)) (node (lf 7084401006900703232156) (lf 1117015866312949856) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1062977070778040484) (lf 8117261024846317568014) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141303956119745))) (node (node (node (lf 9463472261) (lf 15033983072) (lf 9463472261) (lf 9463472261)) (node (lf 15503532199) (lf 954868684319883288) (lf 15503532199) (lf 15503532199)) (node (lf 6375989319) (lf 936847139790258212) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 8781641055673546145818) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 188435) (lf 1008911878976176192) (lf 188435) (lf 188435)) (node (lf 130853629116558) (lf 1135023664799907868) (lf 130853629116558) (lf 130853629116558)) (node (lf 14967070931) (lf 8707556831907562078216) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 9445723847825856102436) (lf 991351) (lf 991351))) (node (node (lf 51129505521691) (lf 105563585773596) (lf 51129505521691) (lf 51129505521691)) (node (lf 138001394393243) (lf 1026937274816561196) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838173) (lf 90169349013516) (lf 8657838173) (lf 8657838173)) (node (lf 70927023726687) (lf 9445777915210640457808) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53330676293663) (lf 139650862661696) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 123159530307680) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394278) (lf 7305649321597894688782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522869))) (node (node (node (lf 13355786375) (lf 1035935126880305176) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 8412679151501408124952) (lf 92919941079177) (lf 92919941079177)) (node (lf 1835217) (lf 15570722920) (lf 1835217) (lf 1835217)) (node (lf 62129856946281) (lf 108862389141536) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 14228676720) (lf 10268893319) (lf 10268893319)) (node (lf 9002857885867424759972) (lf 8412490009113151242280) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890977949) (lf 122054918258696) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956185273) (lf 127556637229126) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569869) (lf 139648580960286) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 1135017069340753972) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890896033) (lf 8781496932788888633356) (lf 123709890896033) (lf 123709890896033)) (lf 9445881518900173848766)) (node (node (lf 864779649745649816) (lf 123159664394326) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557171361) (lf 9372063005305799114848) (lf 106115557171361) (lf 106115557171361)) (node (lf 540493534982864936) (lf 8560136005003482988558) (lf 540493534982864936) (lf 540493534982864936)) (lf 3539301))) (node (node (node (lf 110511187370117) (lf 864777999202385950) (lf 110511187370117) (lf 110511187370117)) (node (lf 31888924573730) (lf 8412471988117571960860) (lf 31888924573730) (lf 31888924573730)) (node (lf 1761367) (lf 1062963873282097232) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8191291205416773091360) (lf 2023669) (lf 2023669))) (node (node (lf 828750302635278472) (lf 1117018065000661092) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564823) (lf 1026937274548125736) (lf 1564823) (lf 1564823)) (node (lf 69825364418639) (lf 8560280116893024223240) (lf 69825364418639) (lf 69825364418639)) (node (lf 16846250171) (lf 129757271130206) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282853224588) (lf 14228488236) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 103916399665325) (lf 9371909865326282195008) (lf 103916399665325) (lf 103916399665325)) (node (lf 8634112179769926238370) (lf 8781641047976964751372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889525345)) (node (node (lf 55528357437477) (lf 138555109113976) (lf 55528357437477) (lf 55528357437477)) (node (lf 56080328089606) (lf 12013633548) (lf 56080328089606) (lf 56080328089606)) (node (lf 1925227) (lf 87971265249306) (lf 1925227) (lf 1925227)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 774702706307989528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876635) (lf 10737836064) (lf 876635) (lf 876635)) (node (lf 558507933760831532) (lf 8117414153830718210074) (lf 558507933760831532) (lf 558507933760831532))) (node (node (lf 94568470126730) (lf 1026927929504596020) (lf 94568470126730) (lf 94568470126730)) (node (lf 103365704188044) (lf 954868684588318748) (lf 103365704188044) (lf 103365704188044)) (node (lf 8053850136) (lf 7305550239107557474312) (lf 8053850136) (lf 8053850136)) (node (lf 7852564533) (lf 130852890460196) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073885339) (lf 105563317338136) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526441) (lf 9297996777246626889772) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 8191048000041778364428) (lf 1843297) (lf 1843297)) (node (lf 141304224522429) (lf 8560289158177139441734) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7010483411371519295630) (lf 123157785346106) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298010295745849426076) (lf 1117018065336205412) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1892455) (lf 6051252710184853962766) (lf 1892455) (lf 1892455)) (lf 1157564759124213952))) (node (node (node (lf 1105927) (lf 1138800) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 116561655562264) (lf 15503581351) (lf 15503581351)) (node (lf 6375989263) (lf 13289021510) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574767) (lf 8781650062872800903194) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161240211) (lf 107215269527616) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 9371954881531346681884) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 7674566185375712411656) (lf 16846119067) (lf 16846119067)) (node (lf 2040055) (lf 9445795905419894161444) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025421) (lf 125354795368476) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 9371972904725949218860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313249) (lf 103363488743436) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358985967) (lf 9445732885811436437596) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 432363708182921240) (lf 15436677222) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 17114325179) (lf 1117018066141511780) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 9445471634152094990350) (lf 1908841) (lf 1908841)) (lf 3522871))) (node (node (node (lf 13355901063) (lf 810733704162213916) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160357) (lf 1026904285441196056) (lf 128105521160357) (lf 128105521160357)) (node (lf 14698586323) (lf 15973376110) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913489) (lf 127554087092256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546503) (lf 139652204945534) (lf 10671546503) (lf 10671546503)) (node (lf 466983) (lf 954865386858692648) (lf 466983) (lf 466983)) (node (lf 123709890928797) (lf 140746616209416) (lf 123709890928797) (lf 123709890928797)) (node (lf 1121531563521933496) (lf 120960238452816) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914386186381) (lf 14228455464) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311925) (lf 9298023806540972556346) (lf 68723839311925) (lf 68723839311925)) (node (lf 1013431976714698912) (lf 8560181039900245147660) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70927023841393)) (node (node (lf 1008911880453079192) (lf 15033303136) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 869299194305118368) (lf 1117019159479058534) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136904835915977) (lf 8707754993589701623822) (lf 136904835915977) (lf 136904835915977)) (lf 3457393))) (node (node (node (lf 900812293645844612) (lf 1144001176099864606) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 58278008963106) (lf 6862963500321660567580) (lf 58278008963106) (lf 58278008963106)) (node (lf 103367511432038389123694614) (lf 1153057309057876060) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007219) (lf 8560280130087163756576) (lf 2007219) (lf 2007219))) (node (node (lf 828750302635278472) (lf 1117019164512288870) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023575) (lf 1008898683024703528) (lf 2023575) (lf 2023575)) (node (lf 4649011904371877330974) (lf 9445795890026731372552) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 68727732019293) (lf 130857453863016) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52229017165839) (lf 136350985551916) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021037) (lf 9371954901322555981888) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258149) (lf 8781650055176219508748) (lf 7047258149) (lf 7047258149)) (lf 70926621089857)) (node (node (lf 450384154677518370) (lf 6420169582758764707864) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 1035945575462789314) (lf 990890333708189708) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 876643) (lf 8191075029336124031002) (lf 876643) (lf 876643)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 7084360455804573614104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925339) (lf 1112497970349654048) (lf 1925339) (lf 1925339)) (node (lf 139104127639725) (lf 8560181047596826542106) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42884040613894) (lf 1144021519816441908) (lf 42884040613894) (lf 42884040613894)) (node (lf 1062952877763625100) (lf 9298023790048298139676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8255152219) (lf 9445372551661757775880) (lf 8255152219) (lf 8255152219)) (node (lf 16712114357) (lf 7674737337554715590692) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043492070650799079562) (lf 10201464856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622825) (lf 9371810775139363586092) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051105) (lf 9445426597056309575692) (lf 53332690051105) (lf 53332690051105)) (node (lf 139104127525053) (lf 9445777909713082318918) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140627843072142) (lf 138550948364346) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 1117019164847833190) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777123) (lf 7674566188674247294990) (lf 131407277777123) (lf 131407277777123)) (lf 3375401))) (node (node (node (lf 4764803079) (lf 16912572540) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 1144024266716463128) (lf 22542605918217) (lf 22542605918217)) (node (lf 6443114574) (lf 13959618640) (lf 6443114574) (lf 6443114574)) (node (lf 131407411994799) (lf 90170691190816) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1879244818) (lf 1135014321366990912) (lf 1879244818) (lf 1879244818)) (node (lf 1466515) (lf 9298275991627431346204) (lf 1466515) (lf 1466515)) (node (lf 68725987057693) (lf 8707583853505326350344) (lf 68725987057693) (lf 68725987057693)) (node (lf 2039929) (lf 122058407919676) (lf 2039929) (lf 2039929))) (node (node (lf 4093911069) (lf 139648446742556) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026805) (lf 7084387492795500675124) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010214945) (lf 122055186694156) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358887615) (lf 8781713149551467921500) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123705863954589) (lf 17047289982) (lf 123705863954589) (lf 123705863954589)) (node (lf 9371810785588751483038) (lf 9371954913417183887446) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66528037642343) (lf 120955809267726) (lf 66528037642343) (lf 66528037642343)) (lf 3522875))) (node (node (node (lf 1610686470) (lf 116558702665756) (lf 1610686470) (lf 1610686470)) (node (lf 1044936279962468516) (lf 9150620972045170425880) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14698569875) (lf 1112503470458011718) (lf 14698569875) (lf 14698569875)) (node (lf 70926084186193) (lf 8117414157129253093408) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1253401) (lf 1144031966183538774) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 1008916278968844328) (lf 1564857) (lf 1564857)) (node (lf 1008927827197329564) (lf 8191246156226359771144) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8389615675) (lf 130855843250256) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682637) (lf 136350717116456) (lf 121506840682637) (lf 121506840682637)) (node (lf 33538661785629) (lf 9298167921729048674362) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214430625952) (lf 8117504218126684389388) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70927023808609)) (node (node (lf 811043) (lf 126459138850916) (lf 811043) (lf 811043)) (node (lf 1153027620231119008) (lf 9127223304) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835899561) (lf 8781587005880947834894) (lf 136904835899561) (lf 136904835899561)) (lf 3375481))) (node (node (node (lf 1155211) (lf 109962706640940) (lf 1155211) (lf 1155211)) (node (lf 7315234853) (lf 9150359765465805717532) (lf 7315234853) (lf 7315234853)) (node (lf 122609976533143) (lf 1153057309863182440) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 8707863089876363362336) (lf 2056403) (lf 2056403))) (node (node (lf 32437673631771) (lf 138551552344176) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 1035920280788975656) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195679) (lf 7305550241306580729868) (lf 123710025195679) (lf 123710025195679)) (node (lf 68726792364093) (lf 8117459208518689669180) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 105014166282395) (lf 14228504622) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472885) (lf 123159531028576) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108474425509) (lf 9445777877827245113356) (lf 128108474425509) (lf 128108474425509)) (lf 141304359002337)) (node (node (lf 99517413499043) (lf 8264843990133075312664) (lf 99517413499043) (lf 99517413499043)) (node (lf 128107132035271) (lf 1153057303689166860) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943843) (lf 7674584209669826576410) (lf 16040943843) (lf 16040943843)) (lf 13087473688))))) (node (node (node (node (node (lf 286727) (lf 11275427880) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 8486258962213521129496) (lf 125905692598437) (lf 125905692598437)) (node (lf 114362699792520) (lf 1153057303823384590) (lf 114362699792520) (lf 114362699792520)) (node (lf 68726792478765) (lf 114359544709146) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 360461) (lf 109962840858670) (lf 360461) (lf 360461)) (node (lf 59927477723173) (lf 810733702350274588) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798001593970114710) (lf 8559919828922833928200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 103365099356196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 405355854179819538) (lf 1144052853146370172) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 3825541145) (lf 7084360466799689891884) (lf 3825541145) (lf 3825541145)) (node (lf 122610245099679) (lf 8781289767206029213708) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067180253) (lf 8191291226307494019142) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606352326799) (lf 13423247412) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905971885) (lf 1117010368754810966) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079461) (lf 6936669404126758780942) (lf 134706081079461) (lf 134706081079461)) (lf 141304224751841))) (node (node (node (lf 1597587) (lf 14362435670) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 8264979098121896673304) (lf 11342766243) (lf 11342766243)) (node (lf 6376005711) (lf 12013830180) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598572) (lf 8191345245313766752282) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95668115988618) (lf 109964048818240) (lf 95668115988618) (lf 95668115988618)) (node (lf 131404458745999) (lf 1008922875233304604) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832853203) (lf 8117261021547782684680) (lf 14832853203) (lf 14832853203)) (node (lf 16443547829) (lf 8781587017975575740452) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214830107) (lf 94568469331996) (lf 2214830107) (lf 2214830107)) (node (lf 94905178124558541550665754) (lf 109962706419756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332689952801) (lf 8191075021639542636556) (lf 53332689952801) (lf 53332689952801)) (node (lf 9335178535360133824700) (lf 9445723872015111913552) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53328528793629) (lf 12885819456) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341855) (lf 117661972168790) (lf 8523341855) (lf 8523341855)) (node (lf 131407143526599) (lf 9445453619753585475598) (lf 131407143526599) (lf 131407143526599)) (lf 3440943))) (node (node (node (lf 9597689991) (lf 878307490654584856) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826474012186542088) (lf 116558434009112) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15034097864) (lf 16577691740) (lf 15034097864) (lf 15034097864)) (node (lf 139654017663150) (lf 8707601881097975398432) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5838675991) (lf 117661972848726) (lf 5838675991) (lf 5838675991)) (node (lf 134702591025317) (lf 116561655611422) (lf 134702591025317) (lf 134702591025317)) (node (lf 68176164134940) (lf 108860778528776) (lf 68176164134940) (lf 68176164134940)) (node (lf 141303956283625) (lf 114362497499206) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4093878285) (lf 125354929586206) (lf 4093878285) (lf 4093878285)) (node (lf 33539064504349) (lf 8265006135112823734324) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025113761) (lf 7305757406889440149516) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445881521099734106334) (lf 9445804950002544263272) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123705863938201) (lf 1736816) (lf 123705863938201) (lf 123705863938201)) (node (lf 11806492703664705568800) (lf 1135030259722092640) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500738601) (lf 140747018862606) (lf 66527500738601) (lf 66527500738601)) (lf 3408215))) (node (node (node (lf 110511187370119) (lf 1116999920441557020) (lf 110511187370119) (lf 110511187370119)) (node (lf 7181033517) (lf 8264852999531353325596) (lf 7181033517) (lf 7181033517)) (node (lf 16376307922) (lf 990906279244038224) (lf 16376307922) (lf 16376307922)) (node (lf 13577380161132188991568) (lf 8707755003485306273824) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 2214797321) (lf 1144037463741677664) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 1144024267790204968) (lf 1466535) (lf 1466535)) (node (lf 69825498701911) (lf 8781587002582412951560) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816747) (lf 130856648556636) (lf 17114816747) (lf 17114816747))) (node (node (lf 990895282853224602) (lf 102266124582956) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557187757) (lf 1008922877649223744) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772475619) (lf 8191345237617185357836) (lf 15772475619) (lf 15772475619)) (lf 70926889590897)) (node (node (lf 1351717) (lf 16643981424) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1112516660436992008) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 8707908115977032499214) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 11678081070) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 900814493674995736) (lf 125906229502117) (lf 125906229502117)) (node (lf 127557309112456) (lf 990890334647713818) (lf 127557309112456) (lf 127557309112456)) (node (lf 68726792429613) (lf 129752707727386) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 774704907278172292) (lf 878304193998700596) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812884133) (lf 837755300114546716) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967193) (lf 6051171642093026263048) (lf 8120967193) (lf 8120967193)) (node (lf 8121131061) (lf 122056797306916) (lf 8121131061) (lf 8121131061))) (node (node (lf 120407194837147) (lf 95667712540696) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622761) (lf 9297969755648862617644) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479582) (lf 7305604284502109274124) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224719069) (lf 8560280150977884684358) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218076303) (lf 105565599039546) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697964) (lf 1135030264822464608) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099005867797004452) (lf 8191048001141289992206) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 1157564759124410592))) (node (node (node (lf 11074084997) (lf 15301959780) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 8265006119719660945432) (lf 11745419427) (lf 11745419427)) (node (lf 7449731143) (lf 1112503468176310308) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574827) (lf 9445723842328297963546) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 221203) (lf 1026927930309902400) (lf 221203) (lf 221203)) (node (lf 130854635823246) (lf 9371909845535072895004) (lf 130854635823246) (lf 130854635823246)) (node (lf 16846151899) (lf 87970057289736) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 8707863092075386617892) (lf 1040503) (lf 1040503))) (node (node (lf 1946378253) (lf 13423050780) (lf 1946378253) (lf 1946378253)) (node (lf 138001528610971) (lf 1135023665873649708) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510321697) (lf 7674584201973245181964) (lf 6510321697) (lf 6510321697)) (node (lf 115457138711704186634747966) (lf 8560289170271767347292) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 35736342732825) (lf 1736904) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 1117015867118256224) (lf 17114341567) (lf 17114341567)) (node (lf 9076843046387410583718) (lf 7674584203072756809742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 107212585173016) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 8412724187497681911832) (lf 128104447402149) (lf 128104447402149)) (node (lf 15034097864) (lf 15839158380) (lf 15034097864) (lf 15034097864)) (node (lf 70926084202605) (lf 114359947362336) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429659287) (lf 136353670062200) (lf 14429659287) (lf 14429659287)) (node (lf 1098981675520925874) (lf 8412499016312405999656) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103053766869) (lf 127552476479496) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284712) (lf 129755660517446) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521223397517) (lf 102265856147496) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860061) (lf 1008922876843917364) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474209) (lf 7674737324360576057356) (lf 141302345474209) (lf 141302345474209)) (lf 9408965512754617893054)) (node (node (lf 1008894837821505688) (lf 125358687682646) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197728441) (lf 1035953266137808996) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835916005) (lf 8117459183229922230286) (lf 136904835916005) (lf 136904835916005)) (lf 3408231))) (node (node (node (lf 110512261243017) (lf 1008893187278503966) (lf 110512261243017) (lf 110512261243017)) (node (lf 58277203640354) (lf 756690506821730332) (lf 58277203640354) (lf 58277203640354)) (node (lf 6376054867) (lf 1153035865829670992) (lf 6376054867) (lf 6376054867)) (node (lf 2056437) (lf 8781587015776552484896) (lf 2056437) (lf 2056437))) (node (node (lf 87971199107208) (lf 1135032463510175844) (lf 87971199107208) (lf 87971199107208)) (node (lf 2023615) (lf 116559507750952) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 8560289124092278980616) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846119099) (lf 130856782774366) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 117659287601196) (lf 1302559) (lf 1302559)) (node (lf 103916399665309) (lf 1008911877164236864) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 9445723834631716569100) (lf 1876069) (lf 1876069)) (lf 70926889525313)) (node (node (lf 55528894308389) (lf 139654620758136) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 16577036300) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 6936696432321592819738) (lf 7449976939) (lf 7449976939)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 12483387450) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855906) (lf 9297933715856727310360) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7114276942) (lf 12013797408) (lf 7114276942) (lf 7114276942)) (node (lf 558506284292014124) (lf 8560136011600552755226) (lf 558506284292014124) (lf 558506284292014124))) (node (node (lf 774704907278172292) (lf 1035935128759353396) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 129754989961380) (lf 8265006121918684200988) (lf 129754989961380) (lf 129754989961380)) (node (lf 1794139) (lf 7674485120582419595272) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 140748495257636) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008776339) (lf 14228324376) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526425) (lf 900825490133614636) (lf 12953526425) (lf 12953526425)) (node (lf 6510338141) (lf 8559982881516640485388) (lf 6510338141) (lf 6510338141)) (node (lf 139104664527069) (lf 8781650087062056714310) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191075032088930599054) (lf 125356808634426) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808193998979228) (lf 1135032463845720164) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 61029942616135) (lf 87970459942926) (lf 61029942616135) (lf 61029942616135)) (lf 1157564758855778496))) (node (node (node (lf 1006706695) (lf 1597552) (lf 1006706695) (lf 1006706695)) (node (lf 15503515783) (lf 963880281621315608) (lf 15503515783) (lf 15503515783)) (node (lf 7449731087) (lf 16577511494) (lf 7449731087) (lf 7449731087)) (node (lf 4649083970763082219598) (lf 8707908122574102265882) (lf 4649083970763082219598) (lf 4649083970763082219598))) (node (node (lf 945853788618670227) (lf 1116998270033264704) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482931) (lf 1026906484464451612) (lf 1482931) (lf 1482931)) (node (lf 9224371956933029675162) (lf 8117288043145546956808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 108864268189756) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069837) (lf 10469900316) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126003273486450842) (lf 1008922876441264174) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838161) (lf 108861046964236) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985951) (lf 8707908158857985982556) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 432380750814494744) (lf 1638512) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 12819226783) (lf 1144039663905783908) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243941) (lf 103363622961166) (lf 62129454243941) (lf 62129454243941)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 837755301926486044) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 9150611964845915668504) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295916691) (lf 15972884590) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202577) (lf 129753110380576) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14429708439) (lf 1026938375871692886) (lf 14429708439) (lf 14429708439)) (node (lf 516135) (lf 8412553059507934543912) (lf 516135) (lf 516135)) (node (lf 139103322218653) (lf 8117414143935113560072) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315186360) (lf 122059750096976) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506572230797) (lf 123156577386536) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221912093) (lf 1135017069743407162) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564941984) (lf 8707754992490189996044) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023841377)) (node (node (lf 1008911880453062808) (lf 136354475212896) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1153027620231151800) (lf 1135043453861691504) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835915945) (lf 9445624756539425865742) (lf 136904835915945) (lf 136904835915945)) (lf 3482023))) (node (node (node (lf 7379454317793297612932) (lf 1144021518340046878) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 7084324429206577840156) (lf 1417261) (lf 1417261)) (node (lf 122609976631495) (lf 1153057309192093790) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056439) (lf 8707854082677108604960) (lf 2056439) (lf 2056439))) (node (node (lf 101165808427144) (lf 1144040762276560998) (lf 101165808427144) (lf 101165808427144)) (node (lf 9076653869361316282518) (lf 8486529186987256873000) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 4649011904371608895518) (lf 5682236762817187397644) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 70926889492573) (lf 140753058660456) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52228882915343) (lf 138550008840236) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021021) (lf 1116998268758130752) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 9445732841830971326476) (lf 7315693605) (lf 7315693605)) (lf 70926620958785)) (node (node (lf 450388552992464930) (lf 6641530511643681980440) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 963880284776317062) (lf 1112510063635562508) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 8707583863400931000346) (lf 16040960235) (lf 16040960235)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 1638539) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855876) (lf 8264952076524132401176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794187) (lf 936847139521822752) (lf 1794187) (lf 1794187)) (node (lf 139104127590573) (lf 8707755000186771390490) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42884040736783) (lf 864793392365174842) (lf 42884040736783) (lf 42884040736783)) (node (lf 1433647) (lf 1026930676673052700) (lf 1433647) (lf 1433647)) (node (lf 6241869851) (lf 84671522357256) (lf 6241869851) (lf 6241869851)) (node (lf 16980549861) (lf 8117459195324550135844) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618172539944263818) (lf 138548666662936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622809) (lf 116561655726124) (lf 16711622809) (lf 16711622809)) (node (lf 6510338129) (lf 87970325725196) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513900345131228) (lf 8191345275000580702288) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140077751713934) (lf 139650460008506) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341807) (lf 136352864600176) (lf 4228341807) (lf 4228341807)) (node (lf 128108608643271) (lf 8117288046444081840142) (lf 128108608643271) (lf 128108608643271)) (lf 3408169))) (node (node (node (lf 2617368583) (lf 16913031292) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 963886878691082264) (lf 31338833158153) (lf 31338833158153)) (node (lf 7516856398) (lf 16577593424) (lf 7516856398) (lf 7516856398)) (node (lf 140203773485231) (lf 6936714450018637217824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3489857554) (lf 1144019867797536832) (lf 3489857554) (lf 3489857554)) (node (lf 1482805) (lf 9372062967922403770396) (lf 1482805) (lf 1482805)) (node (lf 68176164135002) (lf 8781370829800298774536) (lf 68176164135002) (lf 68176164135002)) (node (lf 8121131113) (lf 127555966140476) (lf 8121131113) (lf 8121131113))) (node (node (lf 6241394717) (lf 102265185058846) (lf 6241394717) (lf 6241394717)) (node (lf 35738222026797) (lf 900822192135553076) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025212113) (lf 127552744914956) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358756543) (lf 8707908159957497610334) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 106113677910169) (lf 14363033686) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 9371981935014948159574) (lf 1581121) (lf 1581121)) (node (lf 62129454243881) (lf 122055320911886) (lf 62129454243881) (lf 62129454243881)) (lf 3375425))) (node (node (node (lf 2684428294) (lf 116561320050716) (lf 2684428294) (lf 2684428294)) (node (lf 1044928033423917192) (lf 1116976278525575192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8043744303020015894674) (lf 1112510067527876678) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084153425) (lf 8191201133424225517600) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 18143619768329) (lf 123154631360608) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515687) (lf 1026930677478359080) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520860) (lf 9445624753240890982408) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114833147) (lf 140751448047696) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719763613) (lf 138549740404776) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810925) (lf 116561655889984) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 8191291194421656813580) (lf 6913040483) (lf 6913040483)) (lf 70927023808577)) (node (node (lf 11208532131) (lf 15301738596) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620096901280) (lf 12013600776) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 128108474212521) (lf 8191345238716696985614) (lf 128108474212521) (lf 128108474212521)) (lf 3408249))) (node (node (node (lf 1171595) (lf 1008913530458210348) (lf 1171595) (lf 1171595)) (node (lf 4094009357) (lf 954858788983521308) (lf 4094009357) (lf 4094009357)) (node (lf 1108007568553951430) (lf 76974940848136) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056371) (lf 8781650066171335786528) (lf 2056371) (lf 2056371))) (node (node (lf 50029859676187) (lf 139651063988336) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639541) (lf 9150620980841263448104) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 7674485122781442850828) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419772) (lf 8560181066288524214332) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606352326811) (lf 123156980039726) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557073053) (lf 14228717680) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307497681061) (lf 9445804899425009385484) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002305)) (node (node (lf 125905692565667) (lf 9371648634557661675544) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614601) (lf 806229005224329230) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 8191093043734633545754) (lf 16846282987) (lf 16846282987)) (lf 10470121500))))) (node (node (node (node (node (lf 286739) (lf 13087604776) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 756688307798474776) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044949476249747592) (lf 12013748250) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930661) (lf 120956614574106) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2953019405) (lf 116559910625326) (lf 2953019405) (lf 2953019405)) (node (lf 59926403915789) (lf 9297969746852769595420) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967255) (lf 8781280757807751200776) (lf 8120967255) (lf 8120967255)) (node (lf 2007157) (lf 108862657576996) (lf 2007157) (lf 2007157))) (node (node (lf 405355854314037266) (lf 85772107743256) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 8120639529) (lf 900818893063749676) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 5903651734897633214476) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067180221) (lf 8560226107782356140102) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365609119) (lf 123157382692916) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971869) (lf 1144031966519083094) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099008067021611234) (lf 7305604285601620901902) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304224751809))) (node (node (node (lf 1597603) (lf 14362894422) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 9150422813661565763608) (lf 11745435815) (lf 11745435815)) (node (lf 7449747535) (lf 11006828580) (lf 7449747535) (lf 7449747535)) (node (lf 138554371768492) (lf 8560280126788628873242) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 783713206178758790) (lf 116561118584896) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 104465350049934) (lf 1026937273742819356) (lf 104465350049934) (lf 104465350049934)) (node (lf 16846135515) (lf 8191047997842755108872) (lf 16846135515) (lf 16846135515)) (node (lf 16443416757) (lf 8191345250811324891172) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143888236557) (lf 98966515908636) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 1117002670294368300) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329633) (lf 8560009903114404757516) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872510601273245884) (lf 8781650092559614853200) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 35736342749209) (lf 136352327729216) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575611) (lf 1117010369560117334) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 90169483231246) (lf 131407143297191) (lf 131407143297191)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 116561320017944) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 1117009266021957656) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15034097864) (lf 14899634270) (lf 15034097864) (lf 15034097864)) (node (lf 139654017630382) (lf 9445471644047699640352) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10268893331) (lf 123159530987616) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460773) (lf 1117009266424610846) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709890978005) (lf 114358336749576) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956283577) (lf 120959567364166) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6241361933) (lf 136350046027806) (lf 6241361933) (lf 6241361933)) (node (lf 68723570860085) (lf 9298023803242437673012) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490593) (lf 8117414146134136815628) (lf 141302345490593) (lf 141302345490593)) (lf 9445881521099734106302)) (node (node (lf 123708011454621) (lf 16644735096) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 1144037459111051360) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642281) (lf 7305757407988951777294) (lf 66528037642281) (lf 66528037642281)) (lf 3391845))) (node (node (node (lf 110512261111943) (lf 1134992877333479452) (lf 110512261111943) (lf 110512261111943)) (node (lf 3959791651) (lf 6346436651858344083484) (lf 3959791651) (lf 3959791651)) (node (lf 134155184283858) (lf 1044949474772582480) (lf 134155184283858) (lf 134155184283858)) (node (lf 1007715) (lf 9445624766435030515744) (lf 1007715) (lf 1007715))) (node (node (lf 88520954929289) (lf 1035953271707844708) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466519) (lf 963886879764824104) (lf 1466519) (lf 1466519)) (node (lf 53332690001951) (lf 9445669789237164769288) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816731) (lf 140752253354076) (lf 17114816731) (lf 17114816731))) (node (node (lf 8117414157133615939724) (lf 105564659515436) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187741) (lf 116561118363712) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504007331) (lf 8560280119092047478796) (lf 15504007331) (lf 15504007331)) (lf 70926889590881)) (node (node (lf 29139809902627) (lf 16912449648) (lf 29139809902627) (lf 29139809902627)) (node (lf 56080865017927) (lf 806229005090111500) (lf 56080865017927) (lf 56080865017927)) (node (lf 1117020816129196200) (lf 9445777878926756741134) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 13087653934) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 8264916047727113371672) (lf 125905692565637) (lf 125905692565637)) (node (lf 745551) (lf 1112511164086730778) (lf 745551) (lf 745551)) (node (lf 558507933760831588) (lf 130852219371546) (lf 558507933760831588) (lf 558507933760831588))) (node (node (lf 85771370446980) (lf 878307492533633076) (lf 85771370446980) (lf 85771370446980)) (node (lf 130303739076749) (lf 9297996768450533867548) (lf 130303739076749) (lf 130303739076749)) (node (lf 8053850198) (lf 78074452492296) (lf 8053850198) (lf 8053850198)) (node (lf 8389566565) (lf 127554355527716) (lf 8389566565) (lf 8389566565))) (node (node (lf 102814874558611) (lf 98966247473176) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622745) (lf 7084387488397454164012) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621446814) (lf 7674539165976971395084) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224653533) (lf 8781641079862801956934) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606218043535) (lf 13423296570) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697948) (lf 1035953272043389028) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099008066820260004) (lf 8559982882616152113166) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1157564759124410560))) (node (node (node (lf 11074117765) (lf 15302418532) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 9298023787849274884120) (lf 15503515811) (lf 15503515811)) (node (lf 5302181903) (lf 12617932860) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574823) (lf 8560289133987883630618) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403111059) (lf 1035935129564659776) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176664227982) (lf 1008892085954936860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967070875) (lf 6936696422425988169736) (lf 14967070875) (lf 14967070875)) (node (lf 974951) (lf 9445732855025110859812) (lf 974951) (lf 974951))) (node (node (lf 4093878299) (lf 14228357148) (lf 4093878299) (lf 4093878299)) (node (lf 855787295844221082) (lf 1026915280557473836) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010313297) (lf 8117306059743079727116) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634616894) (lf 8707863122861712195676) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53328528777241) (lf 15034024032) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325103) (lf 1135030265627770976) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266164902) (lf 8117306060842591354894) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408183))) (node (node (node (lf 11208351879) (lf 756690508633669660) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 1008889886931681304) (lf 128104447402121) (lf 128104447402121)) (node (lf 49483795292178) (lf 16577822828) (lf 49483795292178) (lf 49483795292178)) (node (lf 62129856946257) (lf 120957017227296) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546515) (lf 138552693317756) (lf 10671546515) (lf 10671546515)) (node (lf 1098979476296319140) (lf 810740299420041256) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053766813) (lf 129751499767816) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445854497302812360888) (lf 130855172161606) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914654638235) (lf 105564391079976) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221977645) (lf 9298167918430513791028) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345375905) (lf 8117459182130410602508) (lf 141302345375905) (lf 141302345375905)) (lf 2105473)) (node (node (lf 8265006124671624773784) (lf 14362214486) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197728417) (lf 9150621013826612281444) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608659657) (lf 8191246159524894654478) (lf 128108608659657) (lf 128108608659657)) (lf 3424615))) (node (node (node (lf 756688309476966532) (lf 1116979578335592478) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 58278008963116) (lf 9150341751067296202780) (lf 58278008963116) (lf 58278008963116)) (node (lf 6376054855) (lf 1044956071842349148) (lf 6376054855) (lf 6376054855)) (node (lf 2007267) (lf 9445669802431304302624) (lf 2007267) (lf 2007267))) (node (node (lf 101165808427158) (lf 1144039662764933220) (lf 101165808427158) (lf 101165808427158)) (node (lf 1368215) (lf 1117009267095699496) (lf 1368215) (lf 1368215)) (node (lf 4649011904371877396558) (lf 8707863076682223829000) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 9372081034554964132026) (lf 140752387571806) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022454287) (lf 125355869110316) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021045) (lf 9150593972437638709312) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315726437) (lf 8560289126291302236172) (lf 7315726437) (lf 7315726437)) (lf 70926889394241)) (node (node (lf 55528894341157) (lf 139654889193596) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520135) (lf 1112497969007476748) (lf 127007083520135) (lf 127007083520135)) (node (lf 893035) (lf 7674566195271317061658) (lf 893035) (lf 893035)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 13087752250) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 9371720692151699734552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794243) (lf 10738393120) (lf 1794243) (lf 1794243)) (node (lf 139104127639781) (lf 8781496940485470027802) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1171471) (lf 107214464221236) (lf 1171471) (lf 1171471)) (node (lf 129753983254668) (lf 864776897878818844) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376104027) (lf 8117206978352254140424) (lf 6376104027) (lf 6376104027)) (node (lf 16712114405) (lf 8560136017098110894116) (lf 16712114405) (lf 16712114405))) (node (node (lf 120407194820755) (lf 125354526933016) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711688377) (lf 8412580083304722071596) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051153) (lf 8707556834106585333772) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664527037) (lf 9445732873716808532038) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627843104918) (lf 12483166266) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592315) (lf 1144039663100477540) (lf 4362592315) (lf 4362592315)) (node (lf 61029808136231) (lf 6936696425724523053070) (lf 61029808136231) (lf 61029808136231)) (lf 1157563659344150720))) (node (node (node (lf 1543577607) (lf 16644137080) (lf 1543577607) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 1008916277895102488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 13959299123) (lf 1712209) (lf 1712209)) (node (lf 4132570630350539702318) (lf 9445777885523826507802) (lf 4132570630350539702318) (lf 4132570630350539702318))) (node (node (lf 3557007385) (lf 1116999922857476160) (lf 3557007385) (lf 3557007385)) (node (lf 1532083) (lf 9150611967044938924060) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 8191075019440519381000) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 114361826410556) (lf 2023655) (lf 2023655))) (node (node (lf 51131384569883) (lf 136349911810076) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004372998078618) (lf 1144030865262624814) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510223393) (lf 114358605185036) (lf 6510223393) (lf 6510223393)) (node (lf 141304358985919) (lf 8781695135152958406748) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 88521357631641) (lf 16644636792) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325167) (lf 136353669906544) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 108861181181966) (lf 66527500755045) (lf 66527500755045)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 878304192388087836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160329) (lf 9371972893730832941080) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698602707) (lf 17181335680) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186217) (lf 130852622024736) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429642887) (lf 1035945575126450262) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123072213014) (lf 864783494948585512) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053717661) (lf 8560136001704948105224) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056315) (lf 127557308317776) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 125355600674856) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311917) (lf 1026937275756085306) (lf 68723839311917) (lf 68723839311917)) (node (lf 9445746397716005126304) (lf 8781541968785162420236) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70927023841345)) (node (node (lf 1335331) (lf 138553498501216) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545760) (lf 1144050653250650224) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608430249) (lf 8117504219226196017166) (lf 128108608430249) (lf 128108608430249)) (lf 3391859))) (node (node (node (lf 900812294652502150) (lf 1144021519011135528) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4094009381) (lf 8486276978811053899804) (lf 4094009381) (lf 4094009381)) (node (lf 122609976631447) (lf 1062977067421630568) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 9445723845626832846880) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 136348770959472) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 1026913081534218280) (lf 1515577) (lf 1515577)) (node (lf 123710025195735) (lf 5903597691702104670220) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889492541) (lf 130857722298476) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88521357615255) (lf 139649520484396) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138605) (lf 9298276011418640646208) (lf 106115557138605) (lf 106115557138605)) (node (lf 107598678076773038304280612) (lf 8707908114877520871436) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926084087873)) (node (node (lf 95119098552483) (lf 7084252369413516525592) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035937878814244998) (lf 1044933529236733964) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726115) (lf 90170288537626) (lf 15906726115) (lf 15906726115)) (lf 3441023)))) (node (node (node (node (lf 1335435) (lf 1638595) (lf 1335435) (lf 1335435)) (node (lf 3154452519) (lf 9150395792063801491480) (lf 3154452519) (lf 3154452519)) (node (lf 1925259) (lf 1062947929088426016) (lf 1925259) (lf 1925259)) (node (lf 138554371817700) (lf 8117504225823265783834) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 96217938911367) (lf 878307492936286266) (lf 96217938911367) (lf 96217938911367)) (node (lf 7449468943) (lf 109961632677916) (lf 7449468943) (lf 7449468943)) (node (lf 8255168603) (lf 6936669400828223897608) (lf 8255168603) (lf 8255168603)) (node (lf 16980549845) (lf 8191246171619522560036) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043618171440365453450) (lf 139648178307096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9150449853405299277976) (lf 1008916279237279788) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838175) (lf 6936696424625011425292) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345131196) (lf 8560280156475442823248) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1318945) (lf 13423345728) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 138551887888496) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777095) (lf 8191075022739054264334) (lf 131407277777095) (lf 131407277777095)) (lf 3424553))) (node (node (node (lf 4764852231) (lf 17046790270) (lf 4764852231) (lf 4764852231)) (node (lf 57727112224777) (lf 1008922874964869144) (lf 57727112224777) (lf 57727112224777)) (node (lf 61579094270030) (lf 14764703795) (lf 61579094270030) (lf 61579094270030)) (node (lf 140203773452463) (lf 7674584212968361459744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3489890322) (lf 13422911600) (lf 3489890322) (lf 3489890322)) (node (lf 4094074917) (lf 954855490582806558) (lf 4094074917) (lf 4094074917)) (node (lf 52782799994908) (lf 90169080578056) (lf 52782799994908) (lf 52782799994908)) (node (lf 8658034793) (lf 129754989428796) (lf 8658034793) (lf 8658034793))) (node (node (lf 33537319477261) (lf 14228373534) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026781) (lf 8264979113515059462196) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345490653) (lf 129751768203276) (lf 141302345490653) (lf 141302345490653)) (node (lf 140204578824415) (lf 9445777922907221852254) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123705863954585) (lf 15034122336) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567457) (lf 1117010363386036310) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500754985) (lf 127552879132686) (lf 66527500754985) (lf 66527500754985)) (lf 3440961))) (node (node (node (lf 21991843241990) (lf 85771236016156) (lf 21991843241990) (lf 21991843241990)) (node (lf 1044936279962468488) (lf 6641539521041959993372) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134155184283858) (lf 1112511167039520838) (lf 134155184283858) (lf 134155184283858)) (node (lf 111225898279995991999184976) (lf 8560136014899087638560) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 2214797321) (lf 123158389456992) (lf 2214797321) (lf 2214797321)) (node (lf 1515671) (lf 1035937876733116456) (lf 1515671) (lf 1515671)) (node (lf 1135028616763703452) (lf 8117504215927661133832) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599019) (lf 122060555403356) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730829) (lf 139649252048936) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 1008916280579457088) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181492323) (lf 8560226075896518934540) (lf 7181492323) (lf 7181492323)) (lf 70927023743073)) (node (node (lf 15235063971) (lf 136354743648356) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 9127780360) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 8560280120191559106574) (lf 136904835670185) (lf 136904835670185)) (lf 3424633))) (node (node (node (lf 1269899) (lf 1026927928967725100) (lf 1269899) (lf 1269899)) (node (lf 7315365933) (lf 6862999529118679597084) (lf 7315365933) (lf 7315365933)) (node (lf 1108007568553951382) (lf 7674476113383164837896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 9445732852826087604256) (lf 1859795) (lf 1859795))) (node (node (lf 261225272941174802) (lf 1135043454868357240) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 4362543145) (lf 1116985074618597416) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 8117206980551277395980) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658288700) (lf 8781541995173441486908) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521357582479) (lf 11677859886) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472877) (lf 136353670561912) (lf 139101174472877) (lf 139101174472877)) (node (lf 134706081112293) (lf 5903651735997144842254) (lf 134706081112293) (lf 134706081112293)) (lf 141304358969569)) (node (node (lf 125906229436579) (lf 8264852997332330070040) (lf 125906229436579) (lf 125906229436579)) (node (lf 128106595147913) (lf 806232303759261710) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764565946594) (lf 8707601877799440515098) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 13087506460))))) (node (node (node (node (node (lf 2281848838) (lf 11543863340) (lf 2281848838) (lf 2281848838)) (node (lf 125905424130181) (lf 6420241640352802766872) (lf 125905424130181) (lf 125905424130181)) (node (lf 127556839325832) (lf 16577151002) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129722662957) (lf 122056126218266) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 2953019405) (lf 107214061568046) (lf 2953019405) (lf 2953019405)) (node (lf 59927477723149) (lf 7084387479601361141788) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510272537) (lf 5682236760618164142088) (lf 6510272537) (lf 6510272537)) (node (lf 8389599349) (lf 114360215797796) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421711769747) (lf 86871619387416) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639513) (lf 954862088592195628) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621479638) (lf 84671790792716) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 139105067049149) (lf 8781587036667273412678) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 87421577519247) (lf 12080513076) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905906333) (lf 123158725001312) (lf 139100905906333) (lf 139100905906333)) (node (lf 9003074085041039229092) (lf 7674539167076483022862) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304224555201))) (node (node (node (lf 7158066364012550996100) (lf 15033524320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 900825488791437336) (lf 11342766215) (lf 11342766215)) (node (lf 5436465167) (lf 16577232932) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 8707854079378573721626) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 963877535526600768) (lf 1204243) (lf 1204243)) (node (lf 130854635823270) (lf 1117009266290393116) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832853147) (lf 8559982879317617229832) (lf 14832853147) (lf 14832853147)) (node (lf 9298276040562678857908) (lf 8707854084876131860516) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537319477275) (lf 102265050841116) (lf 33537319477275) (lf 33537319477275)) (node (lf 138001528627387) (lf 963886880033259564) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510321745) (lf 9445453618654073847820) (lf 6510321745) (lf 6510321745)) (node (lf 2089087) (lf 9445732879214366670928) (lf 2089087) (lf 2089087))) (node (node (lf 53328528793625) (lf 138551351017536) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575599) (lf 1144031967324389462) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394310) (lf 6936714440123032567822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473717))) (node (node (node (lf 11208302727) (lf 1026927927625547800) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378424328) (lf 1135023664531472408) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1712328) (lf 16577708126) (lf 1712328) (lf 1712328)) (node (lf 1144045712696983726) (lf 103364830920736) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671562903) (lf 14228217968) (lf 10671562903) (lf 10671562903)) (node (lf 846777897163571364) (lf 900814494748737576) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139103322218715) (lf 120955406614536) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641238713) (lf 122059079008326) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6241624093) (lf 138549069316126) (lf 6241624093) (lf 6241624093)) (node (lf 33539064438813) (lf 116561655791668) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345474257) (lf 8560136003903971360780) (lf 141302345474257) (lf 141302345474257)) (lf 9445881521099733975230)) (node (node (lf 123708011454617) (lf 16913170556) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744801) (lf 9298276029010826690656) (lf 141300197744801) (lf 141300197744801)) (node (lf 540489686490841128) (lf 8117414147233648443406) (lf 540489686490841128) (lf 540489686490841128)) (lf 3457381))) (node (node (node (lf 92919001325701) (lf 1135014318951071772) (lf 92919001325701) (lf 92919001325701)) (node (lf 7181131821) (lf 954855490448588828) (lf 7181131821) (lf 7181131821)) (node (lf 16376365269) (lf 1112516665268830288) (lf 16376365269) (lf 16376365269)) (node (lf 111830139851395718072385586) (lf 8117504229121800667168) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715631349897) (lf 125357412712548) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564839) (lf 1008922876038610984) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 8191345235418162102280) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 127558247841886) (lf 17114816699) (lf 17114816699))) (node (node (lf 990895282651873420) (lf 13423181868) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472891) (lf 1117009268706312256) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772442787) (lf 8707854071681992327180) (lf 15772442787) (lf 15772442787)) (lf 70926889590849)) (node (node (lf 29140078370853) (lf 17046683760) (lf 29140078370853) (lf 29140078370853)) (node (lf 47284235067398) (lf 1112473779751305228) (lf 47284235067398) (lf 47284235067398)) (node (lf 1117020815994978472) (lf 9445795893325266255886) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 12080734260) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 8412490000317058220056) (lf 125906229436549) (lf 125906229436549)) (node (lf 876623) (lf 1112518860668239898) (lf 876623) (lf 876623)) (node (lf 504463088763568172) (lf 140747824168986) (lf 504463088763568172) (lf 504463088763568172))) (node (node (lf 94567463469188) (lf 116561320247348) (lf 94567463469188) (lf 94567463469188)) (node (lf 130304812884109) (lf 900825489059872796) (lf 130304812884109) (lf 130304812884109)) (node (lf 6443155480) (lf 6936615357632695353352) (lf 6443155480) (lf 6443155480)) (node (lf 8389566517) (lf 129753378816036) (lf 8389566517) (lf 8389566517))) (node (node (lf 120407060603027) (lf 102264782405656) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 900822191598682156) (lf 16711622837) (lf 16711622837)) (node (lf 1144036915530088606) (lf 8117261023746805940236) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224653501) (lf 9445723866517553774662) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365592719) (lf 14228602938) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401632412) (lf 125357748256868) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008067021611172) (lf 9445426598155821203470) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 9482770506747171569856))) (node (node (node (lf 90169349832837) (lf 15436636262) (lf 90169349832837) (lf 90169349832837)) (node (lf 11745419399) (lf 9371810764144247308312) (lf 11745419399) (lf 11745419399)) (node (lf 7449862223) (lf 16577429564) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 8707863086577828479002) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161207443) (lf 105562445316160) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 9150593952646429409308) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 7305631303900850290696) (lf 14698569883) (lf 14698569883)) (node (lf 974935) (lf 9445777891021384646692) (lf 974935) (lf 974935))) (node (node (lf 6241361947) (lf 123155772080156) (lf 6241361947) (lf 6241361947)) (node (lf 1126004373065261234) (lf 9298185928430976794668) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332555735073) (lf 8781388846397831544844) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457138711701987074490430) (lf 8781650099156684619868) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 53330676293657) (lf 15302459492) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 125358553563236) (lf 12819325087) (lf 12819325087)) (node (lf 9076870067985174806694) (lf 8191093037137563779086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 878296495806578716) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 8486529178191163850776) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430150867) (lf 15972810803) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202601) (lf 122056528871456) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14429642899) (lf 138552693776508) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675319574692) (lf 900822191330246696) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103322218709) (lf 130851011411976) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284664) (lf 140750776959046) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682651) (lf 13423149096) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221977629) (lf 8265006138411358617658) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564942032) (lf 8191246158425383026700) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023841401)) (node (node (lf 1008911880453079196) (lf 139652339056726) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695649) (lf 1117018059967430756) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608659625) (lf 8560181040999756775438) (lf 128108608659625) (lf 128108608659625)) (lf 3441009))) (node (node (node (lf 900803497552822404) (lf 1134993976845107230) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 58278008946722) (lf 6641602571436743295004) (lf 58278008946722) (lf 58278008946722)) (node (lf 6376054807) (lf 1112518865097424988) (lf 6376054807) (lf 6376054807)) (node (lf 2007251) (lf 8191345248612301635616) (lf 2007251) (lf 2007251))) (node (node (lf 101165338640520) (lf 126456924340326) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023591) (lf 8412724196293774934056) (lf 2023591) (lf 2023591)) (node (lf 3542202753600629358622) (lf 8781713103371979554824) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 2072701) (lf 129757942218856) (lf 2072701) (lf 2072701))) (node (node (lf 52229017165851) (lf 11543642156) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399599773) (lf 9298167925027583557696) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930430971941) (lf 8707863078881247084556) (lf 59930430971941) (lf 59930430971941)) (lf 70926621089889)) (node (node (lf 234211372563734562) (lf 5829873772398985314328) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 127008023044231) (lf 936847138179645452) (lf 127008023044231) (lf 127008023044231)) (node (lf 909419) (lf 8117288053041151606810) (lf 909419) (lf 909419)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 12886040640) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 8264925054926368129048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925315) (lf 16577200160) (lf 1925315) (lf 1925315)) (node (lf 130307900350637) (lf 7674737332057157451802) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 42882966872070) (lf 1116999922052169780) (lf 42882966872070) (lf 42882966872070)) (node (lf 129754989961356) (lf 9150449837458353291292) (lf 129754989961356) (lf 129754989961356)) (node (lf 6241869907) (lf 8190993954647226564616) (lf 6241869907) (lf 6241869907)) (node (lf 16712114389) (lf 8781496945983028166692) (lf 16712114389) (lf 16712114389))) (node (node (lf 6862900449933387776138) (lf 126454038577176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416524441) (lf 9298023798844391161900) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329693) (lf 8781343810401557757964) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104664395965) (lf 8707908146763358076998) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140627843104910) (lf 136351925076026) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592303) (lf 126457259884646) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563847118798886) (lf 7305631307199385174030) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 16644595832) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 1117002668952191000) (lf 1384489) (lf 1384489)) (node (lf 61579094270030) (lf 13960110160) (lf 61579094270030) (lf 61579094270030)) (node (lf 140203773485287) (lf 8781713113267584204826) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 28589181566994) (lf 1135012668542779456) (lf 28589181566994) (lf 28589181566994)) (node (lf 1466531) (lf 1116978477548830748) (lf 1466531) (lf 1466531)) (node (lf 68725987057755) (lf 8560009900915381501960) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023639) (lf 120958896275516) (lf 2023639) (lf 2023639))) (node (node (lf 2214830093) (lf 138548935098396) (lf 2214830093) (lf 2214830093)) (node (lf 1548349) (lf 1008901981559586862) (lf 1548349) (lf 1548349)) (node (lf 8657838113) (lf 120955675049996) (lf 8657838113) (lf 8657838113)) (node (lf 141304358887647) (lf 9445777921807710224476) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677910173) (lf 16913072252) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325151) (lf 1144050659022061688) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498665) (lf 114358739402766) (lf 57731273498665) (lf 57731273498665)) (lf 3440955))) (node (node (node (lf 1122313) (lf 864776899690758172) (lf 1122313) (lf 1122313)) (node (lf 828755251310133384) (lf 1035911484695953432) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430134419) (lf 936857586157355078) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 140748226822176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7895918115861830975622) (lf 117660831318102) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515699) (lf 116561655693352) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520916) (lf 8117459179931387346952) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8523849851) (lf 129756331606096) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914654638221) (lf 11275206696) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311901) (lf 1117009268303659066) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564843680) (lf 9445624755439914237964) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70927023808625)) (node (node (lf 303139) (lf 139653010145376) (lf 303139) (lf 303139)) (node (lf 1153027620231151776) (lf 1144052852273938544) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835899593) (lf 8191291195521168441358) (lf 136904835899593) (lf 136904835899593)) (lf 3539315))) (node (node (node (lf 900812294652502148) (lf 878304193461829676) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3020201997) (lf 774704905331245084) (lf 3020201997) (lf 3020201997)) (node (lf 118211661586583) (lf 1112519965414375528) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 8560289137286418513952) (lf 2056419) (lf 2056419))) (node (node (lf 17044376608787) (lf 136352529055856) (lf 17044376608787) (lf 17044376608787)) (node (lf 4362543157) (lf 9150611973642008690728) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862875) (lf 78074720927756) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889361469) (lf 140753327095916) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88521357615247) (lf 13423198254) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138589) (lf 9372062987713613070400) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307766132963) (lf 8781695091172493295628) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002361)) (node (node (lf 125905424130211) (lf 954848893110288408) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035945575395639430) (lf 1112516660705427468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 7305649328194964455450) (lf 16846266603) (lf 16846266603)) (lf 10201686040)))) (node (node (node (node (lf 1597579) (lf 1736843) (lf 1597579) (lf 1597579)) (node (lf 6912548903) (lf 7084387477402337886232) (lf 6912548903) (lf 6912548903)) (node (lf 128657491771530) (lf 1153057305031344160) (lf 128657491771530) (lf 128657491771530)) (node (lf 130307833233580) (lf 8191291202118238208026) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 86871016292486) (lf 1135009370007896122) (lf 86871016292486) (lf 86871016292486)) (node (lf 11142328850567594819598) (lf 1117002669220626460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6376087579) (lf 7305604282303086018568) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 9445624768634053771300) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043618172539877081226) (lf 86871887822876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 1026930677746794540) (lf 1531963) (lf 1531963)) (node (lf 6510338081) (lf 7674566187574735667212) (lf 6510338081) (lf 6510338081)) (node (lf 9445872513900345000124) (lf 8707854109065387671632) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 18144022470681) (lf 14228652096) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228243487) (lf 1144050658216755320) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777063) (lf 8560009904213916385294) (lf 131407277777063) (lf 131407277777063)) (lf 3457321))) (node (node (node (lf 4764917767) (lf 17047249022) (lf 4764917767) (lf 4764917767)) (node (lf 10920940896786378440740) (lf 1026937273474383896) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 61579094270030) (lf 14765416540) (lf 61579094270030) (lf 61579094270030)) (node (lf 139654017663206) (lf 8191093047033168429088) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3489890328) (lf 136352864755832) (lf 3489890328) (lf 3489890328)) (node (lf 93091568025198314593337380) (lf 900822190659158046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 558499136593936412) (lf 8191093033839028895752) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 8121032761) (lf 130854501072956) (lf 8121032761) (lf 8121032761))) (node (node (lf 51129505521677) (lf 117658348077086) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311931) (lf 9297996781644673400884) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025212065) (lf 130851279847436) (lf 123710025212065) (lf 123710025212065)) (node (lf 140204578824383) (lf 9445804944504986124382) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123708011454623) (lf 15302557796) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806492703664705601592) (lf 1144031961552912470) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642341) (lf 129751902421006) (lf 66528037642341) (lf 66528037642341)) (lf 3522881))) (node (node (node (lf 2684551177) (lf 107212853608476) (lf 2684551177) (lf 2684551177)) (node (lf 1044936279962452104) (lf 7084261378811794538524) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14765695186) (lf 1112516664597741638) (lf 14765695186) (lf 14765695186)) (node (lf 13577380161132323242088) (lf 7674737335355692335136) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 270361) (lf 1117015862219309152) (lf 270361) (lf 270361)) (node (lf 2023609) (lf 109962437984296) (lf 2023609) (lf 2023609)) (node (lf 1135030266232471708) (lf 8191291192222633558024) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980599003) (lf 127558113624156) (lf 16980599003) (lf 16980599003))) (node (node (lf 846764701413228684) (lf 95669054717996) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570745373) (lf 1026930679088971840) (lf 68723570745373) (lf 68723570745373)) (node (lf 477437642305986594) (lf 8781587004781436207116) (lf 477437642305986594) (lf 477437642305986594)) (lf 70927023743041)) (node (node (lf 15235080355) (lf 15435956326) (lf 15235080355) (lf 15235080355)) (node (lf 1728707) (lf 936847137911209992) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425608) (lf 8707854072781503954958) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3449251))) (node (node (node (lf 1155085) (lf 107213927350316) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 7084360458003596869660) (lf 7315234829) (lf 7315234829)) (node (lf 1108003719927611542) (lf 8117197971152999383048) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859763) (lf 8707908125872637149216) (lf 1859763) (lf 1859763))) (node (node (lf 405340461017030674) (lf 1135043458626453624) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 4362543129) (lf 783720900679024684) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 8190993956846249820172) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768237) (lf 8560280145480326545468) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606352326807) (lf 102266661453876) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472861) (lf 139652205445246) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307766132901) (lf 6051225688587089690638) (lf 130307766132901) (lf 130307766132901)) (lf 141304358969537)) (node (node (lf 99517413531813) (lf 954855490180153368) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035209) (lf 12013649934) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 103364428267546) (lf 1941613) (lf 1941613)) (lf 10604339230))))))
set_option maxRecDepth 524288 in
private def p34508 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c20d886d1ffe143c41e875b0d6e3f7c41a8fe1107121b6438886f0eb621b43588fe11fbd21ae7c38fe70646106c2858fff10d621a43b088709f0f0c8c20d8f87033a01f403c88df11a214f40b043239fc6007c0ce83231f823f2c41c87791fb13f2e0ce83231f82007c7e587790a823ffc4374fcb803e20e47f386b31fc23f2c41a4ff19ffe3f6429d878902c2215a7f1c323033a3f047ef88169fb306747ec85589fc30c6c7b34f878a16237a411c07d00f60ea43f7c0d303210c8e7f18816803f0c8c41387ef003e208c3fb401f91be1fbc191819d003d237e0ce807d00f6064c800482380f6067403e81a70ffe0ea40c880d3090e208a00fc313003e03b23f9c4db0f11007e00f801d0016004c0658f868fdf0c8c0ce8827102e3f840d790030fee1eee06380ec86470c8c3dd881686471fbc0ce83230fe63fc446f87fa8fe7067c3fb4323864606743f98ffd87b20ba407647f386463f9c18a83130fde3ffc41a87f70e9e20f427d87f18912208a3f7d00f0ffd1ed616d83d886471eec19188168f1301f403c90091a0e1cb609f8e0486471e243c0874d201e067403e80790ffe20f441888351ffa3ffc35583a30dae1a1c29e872d0fde1fcc3f887e90fca1ed480981651f621fec409834b05630ac407c8322a0270cdc37e86fb0c12201c1bd83630ff6204c094901185620c8a807c7bb033a01f403d819309fa403c411881707521e240c88835018e12243fb500f833a1eec7f68816a00701f403d8ffb85ba0b640c84fed80fa01ec7f647bb833a1eec7f387551ff63f0441e4ffba0061ffa3ddc74d20063fec0ce807d00f201ec3ff8fc10326138441e86ab0dae40341cc872d0fee1fbc0d582ff0fe21fec3dd8165066e0efa806c07d033a01ec063819120170b640765009824a04a469b50078f7640163f887eea0073fec1dd819d00fa01e40b5816111a13fee7fd853d1fce1dac4184ffb9ff640063ff8fff80fa01ec7fe8e0702da36ea7fec07d00f605bc0b88d809ff7067403e807b1f82064c29e8fe70eaa20f27fcc6b106321b327fbc49f02e603fa7fac2e907b13fce05580fe9fe31fec268881e9fdf1a5c7cd4fed87520f6416e81909fcf3f9c03c80811a813e362ee8f8c9fd7122c3fb4fe981a6113c23f4fe780fa383c03c812b1a813f961d982a505da06423dfc7bf0f821fb27f1c19d00fa007c00e800b002601ec7f081930a0a0edc0c88f87104e06bc3fb4fe18ffe06a44134fdf8ffe06943fb47b38fe21eca7eec225054a0b6412c4fdb87660a927ecc4d311a31fec46887fe9faf01f403d80791a4634140b98cf49fab205c41a875b10793f4e11485aa9fa30e9c4594fcf8aee1a0a7d4c6b106323ea27e6c6b10bb21b3247ac6b11f51236e1d483d89167089415248af8cf21c7a454c3b50c811eae3d588db11ea1dcc45747ab91661eac3b788a88f571dc43b988da8f330eac1e9423f847e0b543d587989f7f051c68747a987623efa3cbc7970f513f2e40b877110613f2635986db0e8523460d08816914b23443ad88a49f8f215c3b8885c9f4f134c0e28fa69f8b0acc1bc83090d3e0b2a7d3c07d00f23e9a7e1c8390ece205a3cfc7d30f3d3f0603e807b09fe064a7dfc07d056a1b9c19a4fbd8f7a1f763ef87dc9f771a6c38f42cf85660b3a7d8c07d056a3ec27dcc79f0fa61f823d2c2b306120b2a0cbc7a50fb5064e0c982e9032d3ede0978d049be30c846f84fb58d3e1c7a7d9c7970f7d3ec61d2832c9f5f1ac434c830f0d993eb62b085aa8f4b1fa43d24fab8dce1d1a3cec7bd0fbe1e727d4c6930d991f463e987d09f4f0dfc0b24fa58cf60bca7d1c6a30599237e03e807902c122ce459877511bd3e8606b82f285930acc16442cd85660b32480c27704f234f247ec8fd12021d544594f9f9d1e09fc69442ab8db61d12154c2a905ce0aaa7cec0cb01dd29365068a4d0c0e292a11ac1db04693e6e22784628e4b129c08c42c785660b1a390c7250cd61c825eac2b50dc20cca5e9c6b70196113c23e4aed8d621a547c4458f856a0cb22c4c6b115d90f6e35a822d0aca16a2079c5890cda163a075c0f305ba03aa1ebc3db05b20f5a5b9cb7317a61d545ea4f998f020eac3a34f97862e09727cac02d1ef5023e03c828d005a023a7c9c31104ba3e4617383d28f470c54369429f853e0b543d187df0f5d0fd61ee83f49f1f1ac47c6c3190da5119e188831703a1117e22f866f08cd3e2e335867908b9097e18b82b9018a3d4a12dc25b05b6097a7c4c3190da13e1e06380c50a12106c0134f839f0629127c2c31b0da52bb618d86d095cb2bb4573848515c93e0e51e8a3b890a28ea7c0c07b01413dfe34a86ca9efb01ec04f80a100e201bc06983b3062e3d4a7bdc079011d3de62b6860e9eef08f402d4f75804a00747b9c5f3083d3dc625486829edf17cc30f4f6d895a107a7b5c6f90c253da601c805a9ecf1a4c3674f658ae207c27b1c31904ad3d8618b82589ebf0c4c1ec47d58fd21f527aec5ed0c1d1eae3f887aa9eb700f404c4f5984a601c27aac3b70db63d527abc0e505e53d5635984ff0ef21d1a7a9c6b504520bca7a8c3b10dce0cc25e8c6b30c7a2bf611885ae95f72bf45e885c115f52bf62d985b715f93d3e11485a89e9b16cc2ad85749e97032c23e4f4980a20fda7a3c55b0b2d3d160fa8201004d287617b82ff1439) (ReplayFast.packedGroup 6 0x16ba2d3c6b50b4d3d3e35a8f4e8b531ad42d445ad8d6a16b21f9c3dd07e515a61f0856883c30adc0f0409f80f6027a046c07901193d2e35b8f4a88f71adc23d44838d6e120a23ec6b708f9120635b848095db176457650b78256021a85ac0e1216700cc02c509f894a427a7d3c4a10a7e3e9a0f2c1e5016d42c623683e6a15f05ec28440c3807a016402d809701320f9c061839f047f087411f50ad850a020a855c059012e03640b581ca9fb301147ec50a984fe020a853c533086d3f6602382f2860701e47ec423f80b60164181823ea03f01e40ac901e80ef038402c407580ea002403b50a58a8e11223eac6f9097d1eb616a86670faa1eb210dc25105e5084e10d800f0425028603d804d05420282851c451096542860c382f2a13f128c3414f25800a040a781cf03085210ac792509d82ca248a12ac25505e5426e15e80bc8f630b543e087b09bdb426c09a81411bd9426e73381271c39426618883d0a12f179c2f285610b5d425601582530435421603d84ad03164212849d0931a3a34240948d44a127424c092813f1c21424e72c81331bd54246101825aa11f0f7c20f508d84e63de2845c03920f13d4615a8f50a1131034260508789421362842c119002a027a841d0831ac604d468850838262052471150818dca1d1a83fc2d9054d41f62038444a0f71ce4151864286630ad41d78330a0f3038c02c501780f2405a682cd05027a049c0a08d0e9a0b41e40a481351a0941e669081311bdd41de190898aa0eb19dc2fd85ab0c8d41ce0a98190a0e326a44d0875913491fbe1d987eea0df03b416d82a68f9b1f7c3e6506d8286051c6ac506b839e072c18983d2a0d3020c6b05067889e1a0a832c0e30365417682e8102a0c7005c10a5061802e084282fc0e312214176002826ea0b70a6c0b580a2a0b314ac25e5057818e240a82ac019083d414e0a18084a0a30f4417480eea09f0524042504d881e3de2825c1490101412617483d09fd33fc439b85070d6e3fa2823c0df017141163c8878b062a0f4223fc6b701a611fa821c0ab0205286650c8345143d410611282a6865f0ad4197503f86360bca367c4a10d9d40f620f903b8bf617e4341503981ba40de05580b8a06b060c7e140a380f6028a819c0ab1e0f0c840814f039e263c1c2178f029e2710942118f12a06302ac05b502f8a5212ea816c549088940ae03c8159202d3f0e2a28fc2a0531d0428550278056039c127807699f3020c67c50258e6e190a811c6e1065d40861f08682a03f00a4046501d86260f4280dc517097d40662a68448a02f0234048802d052540562a08448a02704c4042500f80863e02082c32101560412806c4a920131adc23f50038106355a800c07b1fbe002404f4fff8a6a11027fec4a10a153fc625087370a7a142a7f6c53908813fae34e871c9fc701e47f14fe780f63f8a7f2c53308813f8e021809e9fbf01ec7ecc15901193f5635b86b30a1d3f2e35b86b30a0d3f0e39b850a9f830f1c1e782f29f630ae415b80269f57149c29a8e6e9f4f060c2844f9988723e3620684bc9f0f3e1c7c6851b0a4e3cc27c6cf871e46144c7934f878a3a14cc2948f1a8127006c00680929ecf04dc040490380e201bc18b80ec91fb05f40c082f291bf0c5c07848bb8832142245bc0cf08f921be35983b11f551d1e359874690db0c6412e46318dae1aac3a886310e5521ae159830d05950cb615a832c907b23f441e88b70e9e22ea41ec75b0ece240a411cd1b026639323f9c2dd05b2066a3c4cfc310691b3e29f84da865b0ebc196437f8d621b3a191c3230f1220e441181c5037e0dfc3ff83c5107a14fc3f9483d8ff601f403c883d103e21ac40980f9028a341a435c07d056a3e2c19a483d8ff601f403c880a904720e43c48fe7104e1da4418480b9a6e04ac70247f78d623e323f9cfe706fe20c41e487510ec620f441a86b31f3219ac36746d38d621b4a3c4c323079a3ec420e80791072204c1bf87f3036e1e241a28349101e201c1488297041618723c4c7ff079a0dfc20d807d00f637fc6d9878902e620d475c877f0a151fce41388390836136c3fd84b906963ada3c4c3cd06fe209c7d8881301f21fec0e08fea86ff3ec4409807d038a06fc3fd87ff069603e46ff4323883a01ec1bf878906460aa41d387f1854a08c431f4323803e01ec6c9841d0c860c8a3c4c7a907563f043c487fe86ff007c03d8d9300fa37a41bf81731c9e1fc43d483ab0f13007c03e8de900f2346c00e800b00f6204c19080f91c8e1fec1bd8377100e098413b880b1c7222cc108437f803e01ec6c9807d0ffe064c7f6886d0fe21cdc191c80b053a395200fc01f10721e24191819d06fe208c1eb47898f120c8c0ce87f30fee208e4118323033a1dec3f888de8fe7208c00f841b0fe62192411c01f10721e24191819d0f0e1fde7f687fe8f130c8c0ce8fff10461fec0d1819f0f12209c3fb853d06263ff2411cfff0646007c411819d0fe220e41bf877b07ad208e191801f1f4e20e23f8c41b0a16208c2834323864621ac3f8819d00fa01ec20d81930a0e034c8018827102e06bc07687f68fe3007c41c886f10d601f40ce807b032613f480183231ece3f9c3c188350fe21fda7b3c74d1faa21c63588f6690df4034435486d80fa01ec7f2486b8646007c0ce807d00f23e1c435886d116e3fc4434486d9fce)) (q (ReplayFast.packedGroup 6 0x1122922c04f1f010afe36b82bea4871d541cc83c0a48319ac33784fb08fa0ba43a3523f8cd219d4231523d8d3e21aa5c6cb8d15c22b742da8ada971b48f42e185bd171948f65cc85b7172148ee213843aa47317cc31052378db61d1a80dc495203548d6250841ea4671094328843aa4630edc3a5522f8a5a48b63298436a2c3116c8b0522b8a2a4422914c8bb0a0e0edc3a252278be618723cfc79f0f4d48962508508a447106430f5221829e487e25384d88f373d343d7879a9f7b1aa47de83bea43b14f487b521b894e047290cc133242f126c25e52158d6217828b0c6250c3e1b748b0515b895a456a909c2d90fa548460958080a41f0f9c24380b8a41b060c04f520b8e1a152c26d920988321872903c67d0bf9481607080b8a407109c21c51ff84f247fa900c52f087147fe32b85ed23fb15bc30751fb8e6e128428351f98e1a135a8fbc1d703e147d62108eb2a3e714f426d503d87ba40f28f8c30d01d947be2568198a3db17cc32151eb807201da8f1c6a323c547a60f8800300b506360c6809ea3cf00f42168096a3cb11b427751e384160b228f0c7370c7d477e7f183b3201d47760c78fe2a3b717b41355183823a460c08c472f80921cba8ecc0292385475e17d86a8a3ab0a747ad51d385da0a9a8e8c0ab208d46868d08724a39f03748e5d1cb017127ee39489faa39b136c26c869d0dba1a0a8e5c00100b14726055910ca38f1b9c1d88744a38b129c0cc83af0239470e0a9808ca383062c7f151bf8f8a1bea8dec16b0135415e82b806ea37700cc8c351b9845a15940f0472f87e61cbc1fa51b781a6120212ac24d04a946d624f91b3885e104a8d8c49f02de13ba8d7c3ad065d46b609f8080a3570a8415182f2a35306348d3c18f05e5469622b9008a347146488451a18312467e20f811d0dd20cba8cec4a109ad466e23a845aa33311cc22d519783fa009a8cac2d9032944360b7910c83cb079400351938bde09aa850c1892141464600b8216a31f40ec7b6518d87ba3dca8c5c277010d462602982f2a30f10c40b88096a30b17cc7b6c07d1ed9460e1d787d2920b03744825181847a3da28bfc0e3216545f628b84baa2f700cc02d5179805202322f1c59d0bc545de146802d011545d6055812b017145ce3868870a28b1a648a250fd805643f28b8c699059545962369164a2df10c40b9809aa2db060c7f3516b814223f47f35169893e3fca8b3c54b09b54596215859307c9458e2fb91618bea1a0a8afc621083e1bbc24984c0a2bb1a8c167515b82f604628acc0ab02563fda8abc211042a160c16545c98d7a193c2e451558042029c10882bb0175454e1f4829b0b2219028a8c2772189453e13b90d58bde43528a6d09f0d0617dc20f514b80f644f62f9857f227945262f990baa25b10c4896514783ba166c2b45145861e0dfa8a1c25b129d45060108214a27f0c3c165513da04644d289dc273010544e60bb80a4a26f12bc34147cb8f961ebc2ba51358c3a423e3898703213e423c3415133875a1f4a898c5ef08253fce0958ff2a25f0514040512d82e6025a895c277010544a60b58fe2a24f1c2434151258e1a1872891c74b0f2144862c883e8a23f0ec4373874a9f9f15f47e7511d8ac216a288dc7770e3d44662198f7ca22f027c02582f2a22b1bbc2605113889e11f2888c0291ef5443e01c8006a21b127c07f50bf807210ac85f510b8d4a21aa884c49509793d5e0738f56a20f11e406b50e3892a438a882c1210101440e219803d217d440634e871ea1ff14a426150fd84a601b287dc5730c2543e6024806e9f8716747e1873721a143de39b8506a1eb02ac09780fea1e7127c87840d1819a034401350f18bda104a877c179023a43b619787d30cf219ac23184dca1d7056404846038c061302874c01500dd439e33e858ca1cb16741f850e38a2612f2870c049004d437e05590dd83ae001a86dc46d091d43667ec806ca1af17ac20950d5853a434e0eb826aa1a3106431f502383ba408a867c27f2189433633c9008a197076c01350c9895a3f0a863c7370f2143160a28084a187126c20950c18936410a85fc59307d142f623687dea177167432050758066025a811c5790b3215a27bec033053a02627a3c03301313c4e02780a49e071b9c1d8832e947705cc7fb87e98002025a3f3c59d07e91f7e01e83e68faf013c04f472f80863df2395c67320e91b06210843a8d5f122c51d46ad8d5a3d1a2cbc6ad0b2d11c635784708d531aa436046ab8d561cba15fc6ab0e550abe15782be8fa70ad481147c19e06108478947b98f821ee23d0c7c10f410b563ef82d48f8f1f4c3e347c58fd21f9a3d7c7e90f89199e3eb866685ab1ebc16a50b980fa01ec0c94fe1829602327adc42d1eb518c63588fe087430e843184fd38d6a3f4a45bc457116d0aae35982aa9f9b0c647e64fad8d6a3eb2392c07d0e493e163588f849eff1ac47bf47a38d621e8a7c4c6b11f11046e03e811a822f01f408b411d80fa047208fc07d023d0fde1ee83f687e30f741f840a580f602927a4c3dd1e911d0e3598742943b0c0450e4335856a0cd2199c2b506651d2e359874a8e8b1acc3a2411980fa046222dc3df08b5024603c8090811701e404546d18d621b42366c6b10d991b2e35886ca8e931acc3a440b3857202ca165c2b3059516ae35a85aa95fb1ad457e45af8d6a) (ReplayFast.packedGroup 6 0x3848e5538f8a324e3624a84eea717109c9005389889e11ea9c3c1bd00dd4e1624a91b2a6eb09cc86a52cb83764b2a0cbd375032e475a865c3dd00a6432a858c42921614e0e06580eca6ef18ec20f52438dae4ddc9214df180fa37c26f5cdeb02e6396a37ec6d90df9424e34686d90c0a1bea682c12b025e359a356cd0521250886110862f0d594e061aa860b0df54dfe34485c326fb0c143545007883a01ec3f882a88337034c0cd46aba00e1aaa9bdc8710c393ef617e85c50d161dc47de53798d0e171435443c186021a1c19f86d907824dde3df86faa6eb1a2c15753738f0a0c544384d7d80fa01ec6ca83211af94dc60ad936ca6df1a4c3654f25876a1d2244fc3ad0669226e1d686429113007400591451f1e085a136c89b11120d4444f426984da09a42088f24813310cc04c484d909a1714430536d8e22136a3f3c3f90fcd4da634c9368a6d70ea41ea5369861e1b42164c30f0d320b228a9c42d22a53f1e7e38860a6cf0eb42c7523d80fa01e40af81c3247a059a9b2c7190c414d8e0eb81f2a47b106c186815b059648f435284d6a6c30f741ef92c8a6bf20a44138026a6bb0c543bf8798a0a30c4c0e09050a6b7005404f53598e760614285535788be26f29aacf851f1e01d29a9c31705e54d463fb8f8500d94d3e1bd83d6a69b05dc7f151e5892a47929a5c02b0582093c108534980524c4a9a3c15d26694d160a9808aa687149c21e53418496168411a47178e2e1a0a99cc4a126714cfe2548506a67b013c013533b8582094410853398a76142a957c431255d4cd60169334a66f1a0c81d83e12469416e01682891ef5244607589108207126c1908103000a416a99ac28901154cce02682a6a663150c222532f83064002996c30d058d4cae06f81b0a65317bc31a5327809201c2992c535086d4c8e20b8026a0c700248315321802e0f6c1fa531f87f64c7602483f4a63715842d3531981b214440e84103864204d40815317815a05d408c531586160b1a989c15701154c4602787e6a61f09240ed8210a61b160c2bd8682a61706e43eb5309853a4a5a917c425245d4c1e18680eea60b013c2d183f4812f10b404b530387f2110c27d90e4a603109421d52ff8be648d4840841ea5fb15fc1468f6ea2a700f48a98098a5f7085410981dd25f30b1434152f784fa0c84081800524c94bd61478090a5e7010c82bd0571fcd1f560a08519092a1f5282dc10120b609a23f4d0571fc51f7e2998438812f00f43ef809708d21fa2978c0331eed4bbe01c83e8a5db14ec22252eb847a017a974c0d308f94b9e2bf8624a5cb01bc1f980cb12054b8e2a08442a5c3144425d52df87f22dea96ec70f0c494b6e250853d23f10a7e207826b04de0a6c1cd80a5053e05ac17e81b2a31301448c452d982a6487a96bc18b023d4b5606385089683196c2204a918752065416e83d494532a4451480b516814b4e1ee841ea5a303744f9c2bd13e541d62139074a59f049404052cd809e0fca965c31307a94b260659008a58f0ba416c80f0a58b1ebc3ed52c380124642960c42725794afe21092bd8a6a10e295dc021042d4ae62918438a56f464403640fd864203f295ac0df12254ace19d8980a56310b43ef52af82e641d2956c14325570a0404352a989fe4a9e1db8748a54b057404552a388fa1aba950c98713460ce44ca4a7186a60d641a38b3894df29c45cc8a6f067229ca5ccca71067a0d0c5814add97322b842dc8adca53f2c8c58f85bf16492afe0b98321157d2c3621192669603167432082a5009e11f41fb4a7194e22c041a78b0ca53b0af46115293856a0acc949529b970234f2583cb2b0d1e2c1a941d2831a652c4694d8b1716160ce4588529ba5362c341a28b02a5370cfc1a88b00a533031c0cd40c5819203140135297884e3d1a94ac15b0e22137a949c15b079a1c441c64a3b886228ea948c577213d4a3e0678026a51b168c1fb4b898d6a1acc3234b838d4a0b32143c287050a3a0a5c0cebd05023a3a51bc70b0d42137a3cec397043a1e7251acb81170628d42428a36970712242438b8897032e04519848b17052d4e1ae834316a5284628d843f884610fa507ca131422181450751d78d16475a3f2c7970fd91f3e3ee87ce8f671ecc3f24b998b8a16ec5cc528b88324a2635a86b30c7d426e055909aa50f00f40198cc29f0701441fa4ba182860202357cf830d5e2e942438baa8d5f1abc2448ba0a50b17347d64b91a50a2e445c785c317352e462e085c517214a1656f8ae10b7e2b6a941c46d1a714a062f58425082518063008412a4ff062c7f347e982d6142207fc7e901fd49f60c187d6a4f71be42615279827612f293bc49b0252416293ac03d07d149ce1d982a69ec301bc03882251ec149c6006808ca4df053c39250af895a42ba936d0c1017a0d14260526b8df2130287ac49b21e949a61fd8444a1df05dc04f439f82ee3f9a11fd0ef023103060198f47012e016c02c839f018208fa933c51b087149962f6826ea4c700e41f352618a4e10e292fc1330101497606e8123206d496e0048015094e054c08e87250116136c1d783710fa51e7617e879ca4b31d243a182d90cd60dfa92bc5dd1f11495611885a8a4a712b408d5251804e3ec411582f28f3b09143ce83c2a49f1b7436f841ea49b0a8c0c080a2a4970ff402487e6a493056426c52478a92))) (q (q (ReplayFast.packedGroup 6 0x40dc18d831328ea1cdc3c6906f0dde14d48e48e0528ef04ec2615475a392383a837c7370a7a1e4a70dc9cb20de398c70d507f85b641fa70dcfe323be031c0ca91d91c3551461a88196a25315cca34506fa38214d44e68421086d40de807818d23ba41ba4e6d1c91c01272e014804300da01bc20090fd0baa176c2ee89cd0cb2193481b91291fc6034ca28857313ba272c2448914a8a34ae47455129808600a4037840121fa13be01484ef22f251447bd50378052010c03d91291f623154628841723c12736021802900de01b42ee85db21fa01ec81b91df04aa27347f15471815a009a4e6c0d3139a278a894d1dd031a095281bcfb1184615cc4734e7985660adc10b4e638842108c7634e1b886e10fc2978edc983b010c014806d1ef6080c8bc815300f63f8c27780cd105a3d12277d1df032a3f8a0d8d3c3081e010ca3881b11cc6108460e8e790a3611b486d80d921fa51cc7398495225213ba60ecc1d0052010c8e091dd031a37cc12a806d01b240da0d8c40f278606c495c8ee898c3472470541b1831a4774a3881b104aa4afc63041b1808600a40368fe302d6470406c92bd0a6a10840d881231c3551ce01491791ef60574149547188021fa2a37c2b3056e19c433f8585042d51b617682db01d951ae1738194a8c7093c12482f2a8c30a6c86953c3881e34cc21092bd1a35423695c8d38a09b031c179440f808601ec1ee904d28c600a47f1900f1f621cbc1fe840f278540de8bc8121206d103e14d840f21a638e2207c02928c214d432b84371ef6103c846546185363a34869c5ed04f2434a992d4611a76492c99254698bd6183a826c04328c61fa47f1900f07fa41349e1ceef1ca614d403d80df2392123c705846903164f0c1fb8ee91dea18e49e093e31dc1519624d813525ed4ec632b864d1de1413680783dd288a1fa41fe91df0056010c82691c1031a519472885ed0cae15b49d8860ea8cb519432b9467a3923822a32c53501be47242478e0908d215b42f68f790c1a12449e183f704fa1bbc35c86bd1c1a08c431e8dff1c1e0bcc1e5878ca09b00ac8268e511c9e195c508504da09a195c77391c9278238248ec8edea09b14d48e48a11086e3b9c703904d04e609f404581511d713eae2918faaa8c734f468d9463264b34fc32684252649518e68d8d3d249634eca30c6571ffd517e1d682a6a8bb0084108545b831e0a8c7895039825240e29adc18b26b6047aa2cc49b025212f2a2bc0c7015a1c92a2ac2a3031e029210dc24b0435514e056811ea8a3054414942358b3e08d2a27c153289b129c08d52738fae49cc922544b82aa046aa24c3a907a11fa602180290fd1511e0a88194a88b01ec021802b1f61510e021804f080d37be0958137028a37ba8cbc20f232d45060069140a8830acc15b8218a87f2bf41fc85a8a87b506c08e80b122c527664ec89db0b7227720c6c04b031950ee0c59439814a005408f54378d661adc0c1850ea86b0f74202881ca867106431054318d6a1adca17c04f07ed50b60bb811a9cb305140a18e58a81f1094a074e9784ee09ec74b4e819d02148473d4e7d8a2a14b473e542b8ae247daa14c1451ce1509e35a83f6a84b1004038519383ae464aa11c61d0832135aa10c42b24c546d62f791b4a83f108c24f8412a36712542f791b29e1b10942108f0c9c3f126c24a8e1e8203127c0b78100a83b0acc15a8390a8370ae415a811ca833148c29c8f30a82f062c04f4bbb8e5211b45dd5415829e05dc9ad8724a827093c0365137896244da21fc523087d504620c8622a81f194c21d540d884a4982a05c6bd0921502634f82caa80f102c1fa54058306028aa01c011004a0842a00c2c104254ffe33586770b15445e47e9116a7fb0fdc20353fb82c20e229fcc6b701a60bca9fbc38b02120e4a9fac70f246d485635a9214a7e7194c36053f18e32056c36753ef827a02029f6cba11d694fae39489e6a703153c0e752438eaa490a809c27b20252e66346938087831d9c1e04a7194e22e629f4c421240147f614291fca7cf04a488646038822180a0cbc2fb032d22267bf8888a6b315149ac53798ec64de285ec42d2179441e0289106a5970ea496542218b660882987c02b261d49d62169274a52b152c94a50c982f64322860c12f218118c63c1863097070c345c150238bf2408a45bc6b7116d3f3634a8fcc93db27ac4d4876713d94f961658212a7c7129c96953e18bde09ba9efc3f9088d4f761ff8446a7b7109c3ef53d987f6111a9ebc4a7029e136a9eac3a705594f4e38c93c4a7a3094c03a48a9915218fa9e7c3fb20594f362b085cf1e9d4f2e32b843aa79309cc0434059807201629e3c42125dd4f16253815509b94f0e212865108794f0609d91a2a77f05341928179022d4ef61478f7aa77717cc32053b98a7611229dbcfe724e6403a9dac42724c14ece21292bca76309cc7bd52e5805201241fd92e4a75f04849c853ad88be24b29d5c42108714ea62118438a15700cc85553a7898e107a9d2c4230a2a10e295cc423257140861ef9020a74703740ce805723a303ac48951c9824647428d0c153094e01e4046800d0022468214fc1232391079e0f3829ea7430a34311539f881a10e28e5c0dd0276472a4e6c919091227329cec6970d954e6e21293998c9a10ea9cbc4950852104a9cac4ff0e8d4e4e01c90b0a723) (ReplayFast.packedGroup 6 0x19342f5860f1e0e09cc8758edca5030a4c8755263801243ba8fdd0d31d1547ce2f6941ea063126c09784bc988f00d44618c47206247cc667864d23f600249068a11199147ee7f08fdf19363c1c66351f3a2da00a480f8fe1214f41949d28e071e0e3baa832cedd1c0a3b8c24f9280a063311c666916d203e3bd477491b31dc1311e8538c47206200240168f8128c232f2818cc471fc23f7c64d8cc7093640c40278cc3084243c2818d20d1992108c8784c47a49a028401480431fc605f4623901f274a310c61f8f5720ca40c40364c47a2da010c6238c451eae41940f28ee723fe3a2a853cccd203e3f8c9a68ee102d643d470550659eae09540365039a1ea38ca2c9cedf1d8a164c7715031988630fc76f946323fe3a227f6c28926253f0e35b86b30a192b9612a8f5700e9230e01a8d3d15ca109421084231a7e34cc69c8183118634dc7ff86570cb234ec7e18d409187230c6a08c538cb23f92572c0351a7a2b949338d3895cb2b949308d3695cb2b949cc8d3e95cb230c6a08659214d273624a90f09187060c7f847b79f8a085a378c17724dd0e6e23688c285ab1a8c165423ba2160b2c34f84de847301ec1ee92450fae060447e92510462079e45b83f683cb010c0d8802b15ca01b41ee94310fae0924a2288fc836300ac0739412816f0e9c1e94037874e0a9a01ac1b1006e079c6628ed71c9627347438573016e3b4401a828301b71be42f68612806b15cc61a8c39207217b413c81d723ee434c309826f047208ec1cd86f120221edc16a80a901b600d409d81e4816f3b5c743857318a63b4c14f8e031fda3ad414180dd057a04e405b81f29fdb054c25385730bda09e40eb861304de07cc377831f0576136ca27838d0a2205ac1dd906498a73b5c74391c91c06062c0a98725002a51840524c4f824e037415e9030939b392c66289cd23963b424e6ce4b139a331260bc5eb2709301e0279484816f001405b49cda68e47cc75a43cb827641620f3c0371a6901661d58748806f06c460b948700b20f2c4e684251caa301c748842508423b340278c53189e025406e907900be000c0008035006e14d40f380ba980f10941e58e55180e10949a38ebf084a0f2c8f98e54939b521c02c89cc980f472c77149cda57a4e6472a43cba736333a02cc059079613be5868e4e8797523402c8c07079639249c98e4e8797398c95e4059a91a521c03d83cb00b2013ca188c071c725184789818b1bd2521423484730a0613f428284ef1c9a149c7ff849b091a12ec32c86b90dde1e2c72b44ef98260f7491a85f923f5016602c8e490842498c97784690b22108436084390cb2144472b8737292101662778059257a10847678ff1031627322c0c7010e164cda277c6591fd90f2ea43807b005a524c1ee804f2862516c7d88c07290a11a423c85811c9a149c24686b90795040e09a81028797149c9308fff081a195c32c84bb1ca2395c37786f904361cdc3c68e47079613ba2c0c5ed268e391c13e858116973944363c6571ef1160603d83dd009e00b47d8943108e6128481e847928b6086c2c084ef05861b1c5a59244a9275234a499497a3d63922a49d493292e10848e58ec4a92f422ca4ad2611d89524e9a3908b23e63acaa48d0d121ed01668e580dd00b23b12a46ccab291a301e0278c0729095236a468caaa91f11a470d548da57e330aa45c6e90665521e729948727663bd2a44c16f093e13c2a43cccd1ca6038c29a908b1d96013ca428469091d52161f983f70b3a102aa41c5a507ed04060938321020152060969042a8fb108493053e981c2123a8fdd3af239947ce09c91ce9fff149c2204c1d894247ca308c5eb0c211f2e39e86ec8b2f16dc2ad87cb0b2d305e5f581b11a7a31ec68d8c171a52307495c8d391ffe34cca3092449fff1084931843b27d210e423486591a6e14448fd8d40982f34f460b8c1da73634fa60bcd1b1a7a305c02792bf1a65305e0508be91f020a8c95f8d331ffe4ae432b86591a7234ec6a0818d0b3a086c39b82f307ee18fc36484730bc2160481d4c0788d214d470d41b1836230746268029201e3f8c14d816b180e51f48698c26980f3134617900f05363f8c60b8c070316476462387d51885301e13e8c17180e049ca3fc32104d151f69a382891886022c0a890f5180d30765f581b1836234d460e8ed6a8f741bc76153c3a1ea3b4260ed00f053630748d3d0d31d0d30767f18e4b0086469c76993c3018e4f0487e8ed11daa15b460e53c39da6477c7f18e4b032a47649e08ed0a34f47048e48e02a1b7076c10b506f8a3e40de2368e1b81be123a277d1ab014a08d48d3440fa39234320d8c043081e4f0c01481b109de392486d8e3915ca036483790371c3541be021802921b638e457280d91c9210846098fe30142477c06382f306360c4ca3d86591cae41bc70dce1b1c9d41be7f1816b238241bc6f490f51c9951ee21b8a110a4e14cc7278e4d20de395aa3ccde923a705ac87a50dba8c2403a783c49b2501390617491d29c37146c86d4b4b842e009420f86390bc12b9603790fd0801272e33e85848fd315cc2b68e408f43127c78344ef9396386c32b865928f21e847f180c709dd1e860f187e900d6015c7f191df018e065424080ed23b20bd4186831b1f56154422f8ae5048e1e843f18bab23ae2d2aa3cce1b0cb2272c0c691c101da)) (q (ReplayFast.packedGroup 6 0x24ec48780270322010c074554b85c20b5c48283d1185a304c09c954902a60c846025549856a0accaa3c927124a0ce4494490598260b5c172954702ba550c8bc8c0517b603a40918904aa8f304c61f852f0ce21a0423289bcaa8b0a3c0455543894e506aaa0c57d229954fe3ca87910d921cec179553d8cf2481aa9dd11309b954e62b185a8aa6f1a8c34152eb81ba4baaa9ac6a11f354a462be9290a1db054c8e184a7001a046408e83af21d954ce0a892f494731ca451c423b861a08eaa98c18b014954be256818b0a11508e3869422aa0f541c26f552d857a02faa95c27527c154a6256818b0231549e4b0932d12114f8619093e0aa4b051c93d55238df251daa90c69f059d10f632b843caa3f01b416d87ba83df17040f74ab3956629ac0f58a82aa3b19e438e551b819612029f0c1d727c140ce0969032aa3315c4799548f8d424f128c9c3fd291e4b325f3c27323252f965f38be505e5545e24f8104817b02ac05e47a1815604b43d0522da392345a637c539084a48b2607cc6f21ea303aa8ac6210c4a17d42c54e1182563842a72c13f29c9544e1c993f702c110de32d84369d2b09dc13d8e94915f19bc4575511a81e3b02a46c06929194d8e15e9362aa1f031c0ca550d823e04640a6832eaa171c642af550989fa11f2a0cc285010d1c5e388855e8e0f1c1c38b4f1b8a5e5062298c5311e353c9e79393c11e453e963398fa49cb7396c75a5507894e057aa82c31301d92e5e08f816695bb2b745cd8b970b7a2b7aa81c93312521d7c49c55018d42117433e858a84df1044137540b8a52502aa7fc6bd0a6e1242a51c2132282528a98cd0f5015640c40b59319017153f68978f1c9e033c043298ec0a9f701241fd83f297572eac3b18ba8a9f302c42315251a4a208bc17954f781c228c2a7ac27b1d8153cea1994f1a20a136a8dec29d237953be9698406a93b14eca4e4e5b9d8214e42908e5aa9db052480dc6f7203553ae20185e6977314743948bb8a9d3106426e4b5d970e1dac5ae54e78dee130a843c53b210d53960928e26a9c712a42874df39ce604cc6f95161a4464582a70c3fd07e506b60d690b2a9bf1bfc34154dd8e32188aa6dc67508b953661d58642a9af0ebc0cc45e58d6a1ac42f254d585660adc108532787f64c9aa69c4d108bd53468978ea0a99f10cc04d54cd9eb618bc93a54cb823a53260588682a3ef08f48fb54c7880e111aa62c87106fe1a5c26e4fed85663fb2a61c427279508d60268234a9831e0c8a254bf8e4e41c43ad876113a552f60159424a97705240988e1c9d5f12cc20f44378a4210da5d9c5730ada3aba5d8cbb30eae2ec2a5cc59d21ca3e0c31f88a908fa19e43a354b78862104aa5ac6f30c2152ce0ad838ca9631a8c43543b982f20ee25f1c01507e52f865f18be105e552be8c4847907ed52b62969030a957152426d54a98bd6192430654a782863bfaa52c1431d69528e1b6811ca9430acc15a8388a93f104425d45e387f2178aa4ec4a1012d526e32c923a8c23192c30854998cf2118aa34c5730c9651a2a49c3eb0d5d524635886b30f2552367d88f56a90f074c06381cea90b0d444b0547fa26e047aa26c54d089550ee3e98f030f214d361fe932684d30c840988268a33b02ac3d0515585b603ba2afc4a702aa136a0ecc1d90abd08e62a3844283cb50c462d405f8a76467201ac03500fe50ec02f8e8f12024d3202fd43b006a4d341398f671ca6079466680e1010244bc02f812b1dc208dc70591550de10796a1d8ed722da079477480d901ca146c247823908da3b2a8aac00d22a950ee85480348473010c0d8802b22da0f74a18944504714f0e02181b122d54e66256943aa69b020c01a4f798bd619247bc5313829e5132931c49524d547ee1e6814d039947ce1d283670fa5469e0a784a7285930ae14a896c985330a46158254a253057c26f510d8b862aca2d6c2310b59435e092910c8c03109430050a782b6137a7f6c30905e53d660158f589e1b00b47f64f07809e0fd407dd245046249ca01acf0d01f600d47838e0320cb498c7f04f0d9e1a3c1c8328009005a03ec86b8f80a0cb03ec7869065214e028c86bc29b234d429e07d80351e0e3fb475a90651e1a3f7c051829b1da204d413e947ea0cb00d40b58f071fbe03ec9e14f0d81f63b5a783c0fb1a69311e070812f01712b0e29f84a12051230e28b90308c6b10bc561462b8c7a1782300c5eb0c6903ee01a88c3188e18ac30080fb001200b4931920d1e0e146c78690eb20ca284432693129e1b09cc8f98e0d1bea301e3269128817b0af409680bc9587127c86b40fb8c5618047f08fdf214e3f7c7f0862b0c02015c0c1927d08064d3402b84031dc6381478685eb01f518063008009005a48347c0829b23f6146c02b93e908d211b4a4290d31d09180656193990846146c60384951422180425d4c079fbe015c9f4846908da301c76253999fbe3f8476e93371c0d2b0e7ef8fe100ae060c93e840315864d36293845f16f215149a684370cb240c4707534d881a108425d86f31d9d2b0e7ef8fe11c0a3b1421085ed01f7117c07080ab1586104c07d80b88c57015c9a6800924c648347058ee901c2108c28d849f091e104c234846d14223b2c3eb948502d63bd431584f0a69b3f847ef8e0b1dc24cde293812f1f314c4e8188e0c9e0f3a2c7758e070ae6) (q (ReplayFast.packedGroup 6 0x383c76795db815640c401e842d241d57669e08e57092a575c871812f028e383c76090651b8610c420985ed2ac23bdaad7ccd12bae472c72b9391024204bc0a38e0f1d8205ec256906502323c346e180a72b5e3a4aaebd12f1a8153d66a08f671cad437ea7a9052a14300f486f4b1785460292585c45308a20472581c27f1ded0d5e1ab8b0306be0d645a24b0386ae2c5c1ae8b0286af0d4c1ab834f1615424e15090a08cc31f3c33047bf8ed60cfc1df87bf2125575636c86fb1e831ecc8084bb397663d027cfc5cd22392ce61ad8349167124064808f9e967f0cec1aa834d167d0a1e1438d30ab8315cc746557184f6570211ac24b04694f8e03e93e29f5706747d54e7d8a5e39f2a1fc231287d0f061ca83c08e5f4cf439752498a7e49222f8c57b2ae107662f881d89587061456155ab8012470a9bcc30526f1469606995aa819f033c8d24c1b81d2306a634ca9918d1030e21680c2a33f01f48cf52fb9cf24bea8e6c41923994aa6371841e97174aa479280a296bb2d745c54c478156311aae9c4292b21574635e95cf81be1242ae6c5270979572e781850ca493128492455c989ca3ae2ae3c03d0e6e4486890863ea4cf109c93355c58852499aae1c0a1249a445aae0c27f1d7956fe89d956cab7b17fc01a55bb811e00d2aa0c5772a8155c60ee85a32ae156e60708908ab6f0a3430f55b591520a92ad9c59d231a56c631f88a9210156be01990dcab5b0fe4221405180a202b41f980d30e4956ae27e9112ab531bcc37c8ec0ab4f04848bc50e9801a43a2ad2c2e905494e1e7f38043270d568e4b789730c0a25b2955c149255555d61da87449703003400a8070850f0a1c5c04bd7802e003c0384b75a8520a9a5b9c2a5074e0ecc0e849ed93da2dd45b98bd72ae92dd63ab875f0ea22dd2ad0c67d1e952f5e3b8875b0ece2f5aacfc2e50d0211f2acec311016d566e3f98466a657147c995559982d6479aacbc5132061565622f89aaab2718e41189538ab2311b4289938ca2cf1c348b35263828e498aac7d43309b5563614792a4ab1701241fa93cd00e156261a28196ab0f533491d508582a24212ac2d417031628b4026945f014549be0bd926eab071a5c36855818a5e40c2abfc18b0a15431e2a290c6aafb0a3ca28c70f24712f262a1844896ef13e42244a8782a24cd2538c0430149159611685650b551e7e3b3945084870abc3cf824294df29bc5388a8714fa0cec53f4a87869a0d045434b7196e22ddc5b6875f17912dde3ae877516ed2dc63b8876f0eae2dc2064c0c70192027aabdcd45025e3422abccf87137955de85e8d4caaeb1d3c4d35573a97e275aab8c5f50ad1455617691549e033b0432d8f009fd312847f454299f020ecc04f4d25aae250a46925571827604dc6b2519180564644039556f89ee107aab6c70d247155ae22b80cf0165559e1d583a50dd955961538f80a177013c1fa4c55864243025f0c15722ed2a666258a9917c242ecab58c5118aa15fc97e8be9010609cc7b74c55856a42ec07482e305ae0acc12e8c492aca196c5f48c55010609cc13d8c2d0e1e0f341c550bb886a19fc33882e305ae095c5ed95672ad642ec2c5840b0da22e4462450bb98a217cc2ce863f217603a439b8c550a66480c93e8bfeaad703a43388681084a194c9308c55187e1c342a58b0d188a1284ab4c46309ad559e8f58c30aac708f45ed4be19532312c33f867105c60b5c5f085b104ba558cab2858b18462f6c2b8823d12a9559615b82b3005a0a34108556397d2558c91d8bfeaac703a415a912f187e469caafd2111809552e145954a97c32f849808c5097c32a6462580e90ce20b5c34082e52abe2f8423180ef01c2290a85dc5f305c60b8434082e516012f862f982e305c20b5c34082e517c242ec580927d054955860ab92f4aabf1b04618533d80f60adc15c83dd2679550e0a79542aabb17cc91a55598ce21a04231555588da209254ccc4b153255545f495592ab747bc0415559953203a4145954b2aaf2fa48978c3eaaab312c54c8be9174230b254cc0e9011e00a403f8a991845554e12c806c930b26444c2834513a955460a59178aa9f204c4078339102d55364c689830672267254ccbe922f24ef40a58c2d15323012aa5c2b505661c640ad8390a4031c3c1484a99856a0acc54c51ef84ee308a84ac1250109019e3a5878a80c3019c03080269f1b14bc7c6920094570a2c2bf909493eb00a49de41a782a247ba0cfc9f5034e067c54949f59456068c4fa55499302262c1a289a6a6b701e4014890ea3df0b8417282b50572045c8f7941aa1c317cc8a940fd815603f254cc2bd064225fa50cc0dd1225243e15b82b907ba4382074c90f188a03a428893a8921f243c50c4a2d895a4d6a50ccc130ce20b5c34082e508c203b495a490f81d2304c17082d70a7a0f6462a80df121e03a460982d705ca03b450c4a1f95320d145434a19856a0acc50c8c2d145a0e340aa8a1e945b134caa18a1fa392301250cc2b505660ef450c8a1f145a0d0c26989f492770b5c17280f0921f304c16b82e5056603b4486c0df121903a60748be9120b3d9c60940e9920a30b417082d707a2304c15a82b301d230fc29781919322261419c89a081d30b8416b890507a230b460981392a92007c15b82e5056a0acc15c81532a9625fc4c8898b102a4a740d481af005a) (ReplayFast.packedGroup 6 0x139c4e74669861a19a47f64fbf813e0a92134c27b04d13aee1868e829d6f014ca414eb39a26351c09a8d649d07071c0764e2583b60852708c69927ca0b2257bcaf71c4a05147084e2595ee55ea6d9c971068e265a698c13102923892660cd47028a3bfa5e7c923124e0d2449b49c9939226641a3897293930d7c1a5896289d7275c4e484eb12812f3635886b30f152bee2bf85e68b53432c2d449df8d660eac7f645bd8b7a277a4f0c5bb13c119a633482ca95ef050c0968fbe95e72bcc57d8bcf15ee2f32617c4b913792e061d2832e9553013404f48bb861a0e94165866b065d180e1f59008844f1be40a38aa88447089c1114287a4aa0fda131c8bb1d7230bc75b8263274a3ad2131cc2f1d6e22ec75c8495050e330428984bd02422e0474186031b6610c42098e471a62020c1318f469c8f00b40464603850e330445d8eb9185e3adc9c98eb30c06391c02787d721de05ac87a8dfe97030a1c66088bb1d7230bc75b93931d66125428984bd0242180c7238145206203846988dff091e02348328469001236cc1f9803307f22e0475d4c2f985e3afe75a88bb21ad30be30192471c8d22ee14388bb2b5e3aca5c0c23d00b922ee3018e4724fa0a1caeb8cc0850f40dc3018e47050e2f2475a42878c06391c81b88bb1a620a1c29f95e0850f180c723903722da36cc21388bb1a620a1c75e92611d6e51d43ef8ec0850f180c723903722da36cc213828727963aea143c6031c8e40dc45d8d31050e0ffc1fe8eb51d6647d493080831d6e14fc75f9570850f40dc3018e47050e4cc475a42878c06391c81b916d1b6622ec698842717020a1c9308eb70a7e51d44d685331d810a1e45d82869703180c723903722da36cc45d8d31185e30b412990271eb22e047ec8185010248449da81211bfe1c9475b428785320a1c4b35037a06e4c6675a90d7961a3ae281bd037088d22ee3018e47203e3adc45d8db322da4194ac88eb89177180c723802911763f846ff80ab203e3adc8bc8121263240c40e2926901723acc24392b091773ad421386031c8e407c9308eb68c07180c6d98f671a6222ecaef8eb68c07180c9608eb48c07025445d8eb7033a435c660949d0c0634c2a4ec8bb1d6e4764ad350d79176576475b48bba1ae3ad445d901521ae3ad4af2949d0a560ffc75d95d11d81579686b84471d6922ee9e08eb88c77106428788bb0c760ed42a08744abc717ec20f50d7a1ae52768e58cc0a1af14bca4e90d71a6152762978029011a04847cc51058a5e435e09f8f988c07441475c8603217a3aca301ce471b66441475c860321ae3af2882c01f185e30b4250853b293a3acc1fd931f25a601241f9856308e644148e655e1a25e3ada75fc3e323ea30bc616912f1d6e0204090812b1bfe129c26d91670e261c0c760902108764eac29086531d72461475f55d99ece576469855dfa342569aaeec42d2562571c234841921ed57668e48dff2342575e85a8db2ab5f47ac6605419915248da86bc01f02e210c48c391e70136000475990d71bfe129c8c6829d1d7d180e75c86031d6e4f3c7b38e468c0712541fd814528323a0c015872f1b6643142188603082540de1fd9036ab4f47246ff50379d6640dc75c5591ab2e37fa81bd0bd1b6642c4018809f089210a40b595911d6e14442a490371c8d448601e842d2241543e3658f7f0d2618729a9c043014201bc038942901924d4aa7ac42723ce4ac427284388d571aac1e142238446009aa78c4cf08bd1a2634485bf0d51537e3718742a8eb128438694f09ee701ec7b9538b825e4c62995c7d7013e012c240468b8d16475c8df87daa58f4b1c8b187090afa1892963c61f0c4215f42bb94dea2eb3a2482acedf047a331a757c3dd080d2d365a6833916dd390e33e867709652f2e18a86d08fd31fa47218e7e8acf00940f0867d0cee159c7574af78b762bda57cd0551f012bd60b8816d1c592bce5798bcb15ea16d457c4bcb8b8616f45e546618cc21aa2579c5c50b7216fc5794ef78f9e1aa2721c56d0ae2390a6f5cdeb1b293bce2e98fd287df22dc01383ef01aa1202776cec1064238d259bc29d166d3b6e11e942a9d9f05fc0c294629d27190c31f82310b55395e963950e9c1f0ea41e94a4583ae443a4ffca4313fe17145224dc38832454a668c27921a92c0e0b8932a820b2c0c6688105216a370a1f4c69d1f3504165818cd101c23b3c72b83e91dca505470791751a824cbc7ef90011dda0024016816b093e3e04749810505363b04ab090d31ded3b3e0ce94f507d23b94a3a91c32342054cad5802d25ea3e0474994611ded2c0e76783e91dca4e2c7078b03282a370a581c3e91dca407c6a08ef31db64e2c707842707d23b940418439010214440a18b032a163b029c5c3e91dca407c9088d409de70fa477292471d9f0fa47728e5729ea4764a3a43e987d2576477643e9abae0fa4ad795a72bb90fa672b95df07d23b6c9c5852f1b8640c48e08e0e87d3577c72b813b22224b941398ecf2bc20ffc779904720b2037c295800500021034208849107d216f42da85b91eca183c749828d1ded5786aef917922224d3c72b813b096a111422f851101be47245ad84c3017e383c1a881511d81577e72b91cb19a15776aee93312bbd57768b68dc32bae5774aefcedb22da4ed46e155dd80520fec7f095dca41f02ac9079030abbb))))) (q (q (q (ReplayFast.packedGroup 6 0x17b44af86130dea0412078c2e305ae0974a37409983e2308c01680790bfe015c17182e105ae0b94628809908260ab475d80551f62221c32581052032304c07880e31081104e0f885fd1845026662881f1184600b403c83dd267a3ec45ff8ebb00620262142c3ff266107c6503828526b6078c33f867105c60b5c0f88c3727ba312412c85ab0b162b4a0f8c28503e209cc0f180e91532407c2ff85ed0ae630fc14986130de6055c3778d4102090a160f8827303c60a1461b80e9153217fc01a857317fe109c2f684390876184c2098769096e04141499293187d0a161428c4916522f6c564939318892b265ed803920f22f24609495f8a9a422c60945878cf619c417082d70d0211742a385490a76133c082874707b227b22b7c2d705ca556457c42858ae22f6c0f8827323ed07c60f1867f0ce20b8c16b895f189209640f88c4b0b0e15bc142956304f22b22142c95f189207c4625856f03c619c433f858705c62cb48888b0917d216ac14283fb163d2cb64af8c4903e2312c2b781e30ce219fc2c38c370cae09e45964b098ce20b5c4af81e305c6096433f81f10b0e3124569c6d115e507c60f181f12ab62fa2565c571159107c64af8c492222558c0eb82d703c60b8c12c867f0ce20b8415a85710b162b4c0f8861f04c217cc1538aca92bf078c58485ff153230dc0eb895f23de09d45f4826322222f6c78f953318093c7e055910f16534f7c618495f92be281e8958be892bf2c2450386ef0bfe2a6461b807901223dec090801112be17cc224841f09a6124c2608c3e92bf3dec00482e305c20a9c7c08ebb12bd281e584911117b60b8c17082d705ca48e41538f7b1e3e03bc75d80e1140d2c2662581e30cfe19c48138be90b1a09e415985731612078c2f690fb253a1bbc1318b2902ba5072813d0ad18952ca6338868108ba2ca2808c04f280d3ff629f81831ff93f0e2b695c09f6f0a9c0514f1f85c60b8478f4f4187fe111257cc0ef0d5d17f6625807b0cfe19ec17182e1005a416c15385fd011a30b40518af90242124c08592f718093c7e00495649dcb15b46244ebb98a20a745ff4e25805a0a24a204df3805639e26f7c339032d350615a82b3079a0e324ccc0350bfe2a6461b49459532020c5f748bb93120ce44cc481f81062fa2275c501210108ee4e989d50e9e275a045ccc7028a31ea034d3071d7601a411d837706f2022c26f86a308c6128c26d408b88be0acc186823b06c20ddc8f881bb078a01a47d181fd041e022c75d83cd06ea4d2440f8d4106f2041445d8d3709d6251455144eb82563814929811b210213aa6a0c6b726c23f6401388b724a655aa40fc45f103d16f62de89e28a33393c28c8e4c9a0b0f8420b8b5495730f7c26d8464928b251455c8769156d30363769020970754540794b5787fe03ca4aec74f12b92d56310858c95a30e9c1ec4ac59a6e2af613b8e8893bf0eac3a3499387561dfc1ec42d59bde0b5468781231a4125a63728f7080d301a498340f99a821bcc69e406984760dd40348b830d4a03e418682b30f7203b41e294db1ead1ee601587b880d30c3403480ec85ab04ec7db406984760ddc1bc81c7117601a2158c12f1a0d01a611d82d5056203e40348d371e1a250a034c23b00d20dd44b342d581f20b5411d91f1038e0ddc1bc88bb1dc1250e13c8e888f6753946f942b19d760ac237ec3a9074e29c2158c23b06ea25a411d837706f222ec045806901f20b5411d837706f226b449589b7056206ec37e860b137d1bf607c82d5026e39ca158c37706c20cdc158860b0dfa494c7968137088a39cc78f83cd0a423b9237ec07f13bd0ac64ee899312861d9434386d905621ecc37e49df9a0a389a275c4eb1db9022e34c823b061a277c1bf406980d208ec1ba896880d34c1c75d8abd01f20b5411d837506ee01a40458ee104fe34da55ec23b06ee0de445d49df879a03b24e7c41d264526f620d8415004d263e01492a481f33aec983823b06ee0de426f8b8306ea00ac07c87b98492389207cc23b06ee0de41b082b313be47c40dd83c51eae0f349898fc30d621adc2758c0d18e603e43dc494798f634ec11e8d289177273c49647ed825e04ac6b540f98fda22ec07c892f128b1d9449b48bb93321d944c847ed92821d944a347b9926a265c07c89448973504428542d584760de41ba862484770c3411d82d5265a092407742d59f8a0c348b882d485630e7415842d5a216271c186823b05ce0f440e3910b137a409c186823b05ce0f4c3a683d1037622ec88584b905aa2b145ab839d01f20d2c36c90110f721fb416586850df90b5681384b9061a08ec17383d30e9a0f440dd88bb22161a1c55e898f0b860b541a5826285ab442c18682d516a9263e3a684b90d0e4df43ed87c5131e1bf61a586fc957b2af4568839d01f20d2c36c8f410df9409e11d830d05ce0f440e0910b12593a0e254850a985f24dc49c874f126919a62eb9368847708ec885866907ae07044964abb8eca1d4c55d4669861a0acc33482eb1f8203b228cc5190a2a392a5c6c5b10b562e3211dc30d1d0608ea4a4c1391cdd08ee09086690752277c45d910b061a0b2c7e2823b0cde273c4a4811724a600340468f4b09d63ae40a18d629293048411d8948939f30bc4e3494984c604b4702493f8286098a275c4eb139e2524271893e9fdb420c75c49cf89ca) (ReplayFast.packedGroup 6 0x435a5adc6ef168e359479584230102050c77f84390e1e148479b4b47a25e35b428a8c4a963733a48978c8295af1ad43588adc903f002c30a92d32516207a518c2670c2a3d4431f481f80161854a4192d30dbe4c32355c78515910e66503820f0afe185430d845f15ae543c9b9870f0732110c75a8b1b168e0d345ad43998c2a099c503845f15ae4dcc34d857f0da20bd4a87874d103e1c3c1cc8a07005a117c107861b16362d1c5ad8a31069a02d40408d4487332dec5bc8b7f16b61944297851507321aaa56bca07040e2b5a7a8c6b50022002c30a8c77883e493c254930c98cf2fa41f94b7d89564c3256bc45f15ae2dec2e28b7c964f253c63b89b2940f081c5938a0718ce3d4456e4c6798ce3d4635a8011001615ec30a869b083e31e6032909e98cf31e459387030e1a099c008800b0afe185420f84430c7e128c0328c67261931e6008800b0c2a4e9a63bc5c51369319e6338c79281e31da593c69b0c2a15fc005802b00ca00242bd94ef17d2427c35a93fc940f1c342bf86152a1d099e03286db0d66083c0168011001615ec30a861b0d364c34a3a841f09262fa4257845104ce281c84f886f0e3e0e2409080110016185430d808122be13960168d3684cf1bbc387870d0ef6059c7a88a6f1d722bdc0408d451a12422475d90c1218643d413384e5164d527617385ab1151520e005800907e611548c654758d6625a420f4be98d6e1b7c5f4547187b6447410b537f8e82190a415c82b117a16fc45f536b8196180a4eccffb26d51f1618b89d88e3b1b6c34987770e390ac686b82b11a6d0bee17d86888ccb07a4305868d0b864dfc3f087db0f8e1f142ba86651731396672c9407028e3482a37ce4d0a4e392aa24c13b1a6d5076127802b00ea2f5c1868210a80f501c09b813b1a89501e72c8d1c808b01f40229470a7cb12b4abf53c78d4213145c747a787520e9c05142af855e1e9c7a6539f8ed60efa062c0d32a11018618b80c500c203ba98ac1ff26294df618883d2a6e3070480e536d86120dd41e853618942136a996d18907ed288e34b8ac88d2304ac68742438d2207ac1214a2194461214510532386120dd41e953118d6a08c417953079ff65122982c63f0462190a981c5650b560f8401352e98be618fa96bc137160525b67e1896ca54b126c703529d84fa098a949c5f32512408484f8f72a51f420c7b949d9844a2762936c28b0c49482e5e08bc30ece2daa8fec54b26d947c68f89166a3eb1d2c3c751f1a522482a8bec653020945c64808082a27f15247a043f18d6e1ad41f8412b9bfe04ac701910fa1ae04dc09592471bd137fe86b8137025637a40a1910f1bfe385458690a91c624fc471b4dff828604ac09b8de91bfe1094586843b1c0e19349f88e0aa21f020c095814304e6443c2f993651bfd443e13f8e0aa1af04ac0a28e0483330b7416c8198a15b185420f50838946106caa0507986120c4410b504d80223dea81bc7050e2a4082813c4950de645f27f5c0ab093649b278fd24f1fd53b9617382d904b93aee31086ef097d39e689d93649c4b140c9744e11892a12ea6e1c335071935062f9950e98a312849b84c4ba73e12ea624c495296d3116256811880b700e402d85bb278d30fe6e18c12965317ac5944c3780920ff40394c3188164c12616c4550a0212ca611c311044a095a132c0ab000e09948604c13812e14449d54c0b88e60fda602c4a9083d2ffe2be8af90c412fa622a930c97cb14f4a3a4bdb80ae0384075846314612e9e03c802907dd2e96a1481948b4b014c2d283f4974700ac129934c971f11442304b41818a03b2596c64d26852ca632491fc963f14b45a04b0988164b3257cc7050d052b963bb923695a706ec3dd4ac9862a1b32503c3ab210127661d9904c93331a3c1a882ae861f0c3c708495f870a3ed2482c3752659221e34c913e90831a6418782cc81ab0354947481f9f0a162434987908f4f1f1c3d34681a9be3f24310464b851e057438c958e849b057497a4047849a011c0228ae4849b01bc038824d1ead17f621384251a05161e267845c8adf0b8c17082d705ca2f940948bf0896f04fc0928c0a882716fc4da42b7828e12f20f8c14521c503c65f7935b18ad036e15a82b9095a4b5a061c4950a2a12fa04cd3cb0185019604c806517fd026604c899880cb019485a8bda80cb026461b8a9903e2308c06d8c490cae00ac2ff867f0ce215b42c2946f11ce20ac5c780651f61036e0f88c230056026461b8a9901d20adc15982531be608442b58273103e407c7868c3f01b630b204cc4470ce20b5c04c8bdb07fe1b4433f81f1184600ac0788c13003e243c17185ab1892104c5f4808f1896161477289d888272414078c09917b64f64923867b0ce20b8416b868105ca30c4224854d0a8604143a3837f188a120c22e846d17462e9c3ab8ba4813303c4609924703e2308c04c8c4b011e555a078c1f118460264625808f1ece2fa204cc09917d2241404c8be901e230fcaa1955e81e302648978be8813317fc02b81f118460b8c170802d013203c420983f90b3a439498882a50c8a4c0cacf4413888e30c40f88c2300ae17fc01680f10cf619c416b868105ca402420985db0bba38942b78c2d12be03bc2c381050e3a1bd40708a46882707c461180570bfe00b407882b70566084473c8273051215ac2eb8c2d0ade)) (q (ReplayFast.packedGroup 6 0x34c241465f80ae101a305c68f0d0e225a303c5b50f3d1616008808d1e3a4dc22bac0250022006401183688ab73dec23fc90110110da6245935e860b0f7c1ee847e85fb23ac45588e90f3e2242169c4d10e9a20ec4178837105a206440486870602182c2ad86a9258a15d2168c41707c223ec34a82030c42161215fc2bf110221f443f42bf85a2182430388ea848b16c441980b50e9a0f841ee882d0bbe18142d786270cbd0906302882c843f0f749bc85c50fb2401410f824500ae34942238241080d087e05a874d07c20f74169821d043e264c406882f107e2bf431382be84834de43f18fb30fc21f442e28687060a02d43a684350892111c33086630a82189c302882d0b9a42243c0911f103223fc40a41e98b622014008801900ae01c42eb85d1105a20bc3468605048207a40f5880910220bf40f182c885fb0dd41b48819102a0bf41ca87be84831e6c120499387c20f7410e821f101a2f44417496987c21a1434686870b1a23a2122c3050489222e1a8833f111509161228fb926f123fe17e8395067e4e7a47dc3e1275123ce20c922890f70b9443d48d991b24bca433c3ab10cd23b60ad91fc8adf0f7c60244b7896e15ba471c53d18a12376359896891b34e1c22248cf86aa2ce22bcc579228d232618d8f9c918b0c4c5694235854208d2460c05326811aae34986aa9143115471240b58dde02d244cd4912a7d223e21695c680c7018ca46487b85ba52ba43bc253185117962f2909690eb14f47f4487382763e32431c4192879216e1f083dd1de5215605a883a9097218c41f40b5820a233c05a43d58912212a05ac83709a20c5435880b510c60f841ee885b11fe0f5417082e707560e94a709021228a226445085af0d0a1a541a288c10fee215242dc4d1062a02d44318337103a223c3fb85d10bae45141bf86851326215647d887511e623b444c860505f207ac157484582e637a205ac4d111ba21540e28845038e451405a885a90ab2374431841507be0f7442a82e905c20eac1d483a510ce0f1447188a110e6142c34c8483113223641a295c890ab237443b904d020a21ec20b862110aa240243dc87b0ed221fa43bc8dd062a0f4c1bd8ab9020a23143b488c890ab45149a843498692213c1a5887686930d7c1a4885489a3134440c48dd906e0414467c763106522e686b81c50ff9218e431883b27fa0412433c417082a0bac1d28c0c90c7041442288cf0ea22322268c3bb020a22e426888cf108b0f7ca7244d1820a2374422948309a204143b588c889a30f7c34b84d110c61172268c3df09a2219a47cc36f1e0523861db9394911f31b47574845824204141dd884511c222e2422c1050ed6117c46440b5911e02d442248e1882a0f7ca7284dc91bb237447c877511c123763b5876d11b921064209335110d53be1ef845ca6a3009400893510431520ea418104a8eb0f7c1ee9474a9cf1a8c2c648678d2e1172431c105082a0f7c43384dd0ece218ca72c69708c52ae620a86971571538620b94d9874e536243ec60510f9536e3fe8811016a1fe2168c8e70c1623e2123c1c100d9090612382d10481161e34e858685570edc15554cf882e176430e54838ece20da7c8c2db1f2151d627d847a91cb23c42df88e4a80f105c1f083dd2939266635986db20410bde17b8998a7fb1d3c41b53a98d2a162a9a8cfcd04214b2616b86710d99457e2eb881c91ff105c20a83152ace0f5245cc8b911f223dc3b388b0917323fc45c8763116923fe3b8876b11fd443e7e9882e89170f7c1ee8837091612143fc92c91049435e01280110032008c9af50c1845216ba844c82f0c5a20fa7fac57f05213d4635282ce9d633f0c758489d911a0d1444e48a786723b02421c8b5108612244534f1d80223dec1bd808c9d6315c47584e59825602026bbc5b108022072692c3dd08062072641c5eb1f86183a63bc157011931b6008801926a1319e22f8820841301ec25595e283f307e4104802698970b747fa4bf780925382546cd0d025e356250fca1f06720d445464bf585ca0b5c0774be980fa129c8c64bdb8cde54725bfc45f08b52d6e14e94ce968f05340bd9252963714b4a734a078afe34ea272c2b901624c32225c2db05964c3a133c17528a5081e103844904cd10de21184368733196c0824207840e00ac2bf840b0c2a01941cc86b50a220044005841f249e124c98684af0896443c50386ef09761392225ca070022002c30d8615083e124c28880811d7613921ccc2070056004400580090afe185420f8be927f9099e103802b0afe102a103c20708960e641338783164d207e72c8139280d169e537826284cf112c13382070afe18540328b1b0b4e207c51845a78af615fc5ad85a69637543c56e4a31a60a3eb431f444b87321444503802d0afe1bbc2258a31168e4ea47954a318bfe112c54c8a07005a00342bf8a3088970e640168011001615fc30a86ef08962c6c5bf8bf517ee31da5bfc511028a130a58dc44b0732281c0158011001615fc30a869b1e3a33a4602854317b5112e1cc8a07005600b42bf86ef1636112c6368f2b16b64e4c7854b5b8016002430a8c6725a5112e288912f1aca38446b64399940e00b42bf839916b62dfc2258d5c96ff112ca7e4b5b8732281c016800d0afe17fc54c8b5b146328c46258b7f281a35da625cd6516ff02040908d2522b6) (q (ReplayFast.packedGroup 6 0xabe20b83e1057e08143518b5481eb105c17e861d0c4203d4157830b23c50abe20b82fd107602d4169861d05a21e3407a8f030602098c07ac221107602d4169841705fa1874168878d076a1e5431082ff055e091411280191f7e4104182873101ea0e541c682b505f6536a1cac3e107be0acca9b40f589fe0a3c13983df11f203d412c89451f9d03d61c0860b03720cdc05a874d05ba0c5c0ca80f5108620541ca95d485fb0b4c157883b016a0884112801100320bf41d082dd05b20c64185878d0f2a3efc27f855b1ef611fc1c9455b86c60a541c6815102ae065223fc121077f020469e43a1855e00442ad8221044a0abc12b825905fa091463482d30022006414a808d02ba055c1d085dd00de240c17482fa874320ec05a82ff048a088411280190f1a1e541da82a51f7e46a42a8436380220dbc1a4c08d05290bf6157829305f90c06445889c85fb00447bd929b10110b4e1108225055e0c4412c85b1184620ec05a874d082e004400c82d30c3a1884a6785db106e01bc482881105fa0cdc1b1868b0db2205217ec3a700220064037858505210b4e112831104b2308c1d3801100320b4c0468f1d0b0a04841e8806f1172177424542d3852a11fa157c83b016a1d341f083dd03c60abc1688203040a20cc41b880910220d6c0cb85b10b72443a157c245107602d4110841707c20f7430e8c69055e0b4c17e885b17a21e3217fc6b10d661e3217ec1e3016a1d341f083df10661fe440c882d105e0bfc3468f4d0f921ebc3e387970fb61fac17b8689102220dc34c81ff0d621a0c40486d517310b4e20b861d048a088411282d3006a4f52169c221048a20ec11283e107ba0bf416985aa855f091420b861d18d2088415783a705f50bf605a8417004a004400c80230c7e1dfc3c0836885f7089420b80191f7e410494487c4855f091415782d384a63492157c019048a105c30e8c6904420abc35887c5013e0894152940705510abe12284170c3a31a441d80b50442089400c878d0d660ed41574245907602d4110822500320f7422484470a9a0c041a484070bba1e3435983b5048a24ec157c7c51f7d0916419883b04420894223824506020f741a484070b62176c2ee83a1077e078c16981ff05fa1a3405a874d055e22b445a888d1e9a4b1417d42af8d1a28742ba88f1112e0d4415745758d1a02d43a686a90f3e1f8444987c71e990efe0f182bf03fe0efc30282fc874320cc22383dd0692101c2ee8837044208941a4825705ea20ec22380b507ba101c2ee84170bb618744b483010f1a0ed42d890a50892150421a874d0d521f843e883a11f161d2c31382410cb90e8611082250692095c18582d71076111c05a83dd080e17742ed83010f1a0ed435983e107be1a9c3418731054d0d2618083dd07be112441d80b50a8211ec1108225088e091421a874d07fe01ac1a4825905b20bd418c830b0f1a182c1d08b5727fe17fc3a5862707aa20dc2ba8ef70cb915d62dc88d5091221221eac8f707aa235a1d0c221044a111c1ff834904b20c641228449107602d42a084170c3a17641d0857511ed17662ec8735905a1814419460791d2211c24488d28bb30f741ef847b1e2e555479d4575874223bc2da88e68693111c1ff830104420894122883b016a429422485410a9a105c00c8575251222a431f87311f7e1df40b5834920b6176430382052a25181e1f0802500220f7c10c944125f117660f183dd03fe080c14583bf07420bf43028f171e66574c79d4575a76e0aa21a4c24f03c6111c1ff830104420894122883b016a4294224854d082e00643c686b3076a41041528fbf069207fc101861d077e0e8417e860518ea3ccc73f909324ee38ca1a4cf03107602d485284490a9a105c20a801100463dec3108169023a0d24356885e869310540118349023a3af43568609109d0efe47788b111ee239c3038894874323942d985b911d10c06224883b016a08841128447048a105c1d387810c7e0a9a122c3e107ba1f8a110c417048a190c1df883b107e2034419882f016a1d441d087f50f9a1f74110882d05a21e343c588370d0e16e435491d7060e20443fc82b3040a1a8c0e38d0510ce4db2168c5d905a1091618083ab09a21cec2ba877d1076091440c45758d660c0417083e107be0eac26887350d0621f441d4301907602d418087810efe15d2399c29d1b6d0f0e62a8e02877f0f841ee90c0860320ec05a8417004a004400c80231032203441983c30e66091442d877d0c8220bc224935f0c5e3b642918eea848b20344198397016a1d3420b83e107ba20dc3438301077e190411485ab0b6217542e786a90f9e09121dfc3010d0e02d43a6911f102a0cfc3df83bf105a1ef49e687dd105e16e435447339032019405a86b307c20f7c399868310fa13fc40081a10ffa534c41043c380ca20ec05a83c30fb2207243ec0b50f2a1a5c41043c3901a20644198397016a00647c08417082a0094008802310fa40641e1879526be216c320882f223e18bc40a8ed91dd60cfc28a826311da3b8a1e1c0b50e9a0f743be88370d0e0c041e187bd0fba35dc354487d87ba364c7248e4f10fa1124a3a955490fb393c9338e4a8fb34054359801900460f7420084030fb2095403584ff09f6035a3f1c5d50b551f661ee84490f2a1774200479ba0b6058a331c2dd05da0972330c3df07ba) (ReplayFast.packedGroup 6 0x98a1efc0111ee6420c1ef45a99eca16ec93a44d98d5a42720f7c1ef26c503a672485a90b9e1364074917902ba098c01e812123b237a497b912d0926304c72740e981d2364a26cc5a90b9e45e409091d91bd203a426c85d91ca6004403c955d01563fdc72745d9802201e46d0955d161a367226cc5cf00523dec0748d9309b24dd472a45cf81d2525c6578c8923aa32ec61f94f5196916a67248421086a51bc21c45798be6223a2bac52d2405138e0b991e681d3138c07484350aea15e401a8587802247648ef804300523f8c0508079011e55740ca82dd05e203241ca95528af315d401484350af24ef401a457989c615d421a80350af216160088fe31ee6042c8bc457982c645e22bad49719551466375833289c710d4ade949709c632ac8bc815d222209cc8ec8de91caa13649f0826289c7392421a8e4d1ca6138c28c93aa8abf11649864395802217cc7b980792aba0e5484185990c3a44942add41925d1138e72a84e3277a3dec046826304e6048427395851bd1139e2f7849b06424172271c009013e505ca3c44d99ca6023c71c44d18806206a25bc27521a9122e13a936288ff0eac3bd9236882f10e428881a0882b1cdc51843e1894248721eec27307b90f7e148922287bb55b408243d59a360e868978e4c873743d46f44395802217cc03d928f22690e0633784b286eb1bfc89342298af20a420d2c2290b9e3eb20d0c70d227653ca0cfc19f035206940d089f886d301f4258903c86cf115422b918d0b510d8e350906686c300d46dd4359a4360db42af43498cb610ea1a1c46929f50ca61ae835912e50c3e1a28343126d0c164ca89330686261a119c011238e5574437422d802208b411980268603004484092a90e8d0bf64ed85c313c50bee5c88fad15b90be6095808685ef11b427642d385a6049439642d3904637a2168cee7047a3a2a110c35104410a0e1418262857f0894320429985ba4122122c2df05d60f4a121d4d11a55088634782f70fca1bea0f4cded1d6902d60a8954480330be4121401190420afc0f4881918ce02d400884d51041004663380b5082a1ff426c869d003204143888701044220441a780650021088605a8c670e021c2c38883e107be0acc34182df281103d636d8693223500960bd8af680470c847014019905207a440c8775106500460128023002200649af80b5082a0f841ef89990d0620fc7e580f51d7107a605a8fc5044202d4410869d03d21ff400880250032008c40894ef099e4d7c1228299074a20541a182628533088405a88210d3a04141e982d7062a266441b8759107d088611080b510421a7400881e9011a009400c802306f20f341be880905324d7ca77871912024d442454221816a208434e81e90ffa004404683e107be08841be880905a2091416983d905d61a0c3838f8a85a70df41bc82df062240dca018900848b02d400880250032008c12242d183d2008c20a80b506ce0474008808d05ae0b841ec87870e22112425b8c1a84430f841ef83d705a20b4c34182d704410b4e16f82eb07a10b4620a80230dc21c0408e86ac857f02d414cc3df0b0d07a605a83df10421a7426a846481eb07a407a42458f0e1e141b4424184f6098a110c2e107a1087e2b885731ddd07a627084e30cc2209205ac29904824da410f80b5107620cc0f48d24843f090410f82450bfe088410582d2848b090412284d1089215041ee83df08f6105c15f86a30d4a1874765839b1dd10afe12284d107be429422e8820843f091426890a50892150480c844705fe090415980b5082e10541f0801107be3dec310821f0f1a1a643348683061e0afc376832905a1087e12284d1089202d43be821e85a3394c69e8ee91dc21ecc8d14245882e090412283750c420d84011841506ee047478e82d110760bf43fe8e531a7a049470542d1879a2152122c2410612091417d901905a10bee3cc884a848b090418482b3016a0f841ee83d105d20b9c43394e100d21a8c34c85af0bc20912168c0b504823494008801900da039403442af838e3d7a120c241053302d410fc805107620cc10f883684af193469f4245816a004400c806d1d5e111ca1a4241816a0904122869500220064038806d0bae1622122c241048a111c2eb8eae848b457ca1a4241816a00940088217082e187412082211d1d090605a8805102207ac41642218e6a20ea07ac4e7100102d641d80f5016a088407a82fd107508861018734816b02d407a85ff1076088414c82fc844302d407a85ff00220a4c7bd40b581ea17fc41d83e1016a19c42c68734816b02d41108c23044a0c4412c83a70022006412085db05f601ba120c83b0e6a03d205ac0f5107602d41688734816b0abc07a85ff048a20ec05a8221044a0f841ee878d0f2a2f441da8241056a0b9416b8671071a096412b858d0bbe01aca3a830101d221dc2b98606860300641824241860220ec05a8795048208843c683b5055e089400c838d060b06e47df424184820b7418082af0716088441d80b50f1a0ed43ca80f50bfe089400c82a5013e13fc2ad4301907603d42ff836305fb0bf44194241844220ec05a878d076a0bfc112825904ae090417942fd8c122022120c83b016a08843c683b5044a0a9441d80f50022006404f905701920c142ed824107a90abe07a82af262a0e042ff81ff00220d22169c3e129cd)))) (q (q (ReplayFast.packedGroup 6 0x4f0c48248eb9012138c0ce82d3010115e62bc89031dde15e44b489031dea1b0432d810511d653d477449698af210d443b8903917220222bcc9030af22086404912f1dc115e640488210af224ee8978ee2904320248978ede8af351f4360865b020a15e4410490387c64afc074890328fa3b8a481ca99086a21dc2f98809120624168978db89207182494493c291ff1c6493648fb8e9a155a44bc28b29b9202695f88088e571cf4395483f85164b72404c4e3101220fc1f180e924ce211c69c4809901217fc2718435006a33da404c83f101210d42718897153218245f58cf70f3e452c25284a31a761b04986865b100a041241fc4e31a6e4ed48f5883e913b1c243ec483f89c620241f180e90c1210849308bf317e233f49e18c7e90132024271883f04ae1b0241fc4e31a79202647d883f09c6340c271889d2b8a20246b848fb907e47542718cf691f333dc47bd1031a7522ae00692ba903b17dc40e483fa3d617fc54c83e301d2182427188f7115623ec8b6804311f243f441f88ff1ae6503c6b848ff89c634fc8be8a10907f152c41f81b51fcd23e62718d3a9157138c21088f911f645b445548fb89c631ea47cd3a509c634da47bc4e311e21b02116c22d26051eb622a847a8d7f1afc35d87ac91e3194469f48ef8a1e106432348ebab323fc2474c3b7162d239e252841e91cb1d5c4dc48d59eae3e82440c65313a11f461a889828c1318243e884e319ee220436084e30842499c69c88d511af1f7c08248d589c615e4a668d3e8fa318241f187d109c623548f58c7a91ab45b4469cb0d1a71220627184351a7a00d43608cf704ae53d461f8d388c13220430484211172498474448b98c16173a304c88109c61824a3e88b5958a020a458d2611b71182630487190bb122b62a5956d03a6056c14848aba4c2358a44ec4e3084249846b44897806a3402447c2bd2a4d2206271917090ff4af40744847894214fc04b48238be6409211fc4a7047d138e41184e323b2138c1f1887f1046138c0a98881111e211c25383e31b821f448b38895a81e0412449c1531c8d223e411888f108e208c27184a711021e643cf8b0d1b75220642384351101024e0a984a72a16136c30c80932305223e8ec84e2908f0f8c3e883e31046138c423889302a6129c8b38105112a223c9f98eea911f054c9f8888e9127208c1f1889307c61f4427188470f3200f444b80771991225e4118153094e459c08288958a424eaa449d01f0fa1211e41184e323b2211a448d4f92305211e01e884700ee3332423c03d00ee211a447d26f0a7e05ec92980cf2b95223601a8dde911702c408f48239046138c1f187d120ca51f46dc487fa0ca1f42411c3e310461f42416c6510d81208e43f84e32aa251f466344e3a3d6138a40cc8190871138e41184e3105a407c64d4867a7363702271d2bf086a138c41183e301d2407c43385ff110347ac41244e389c621fe01e807689c7208c1f180e9203e219c36091d509c619646678cc9020a21d4924487da57236ea433d2bf07c603a4433882302b2407c8bb91eb1999219e1f180e9086a219c131887d2ac221da43ec0ab1046407c43e8ccd148a3a3a43ec03d0156208c9f884e321ba3a2a433c3e310ce03a243bc0351b7d219e096882302b2407c21a83e3080624aa42fc15d22f1216e42d8ee084df0c840eb826f2065216e0478e8890ab195c3288ef4909f055caa2483b805220ea411c3e310461f4241dd3bd02c60232411d47d107617fc21a80351b7247544118ee2907751f4770808f23d620ea425c405129d20ee210883b10964984702484b909645b44248db921423a22425d47d161a3b72424d03118aa4e2c2968263079a041241dcccd198e558441d4847a736333c421d4f5187e332241fc70d179a47c241dc26318aa326a41bc0790be61e7c94484930f9a12a47e791150c3920ce0a5915a905f195c770482d87c61f42414c7cd0fb21c7c2cc91e0904b00d46464823987e2086a7a8edc903b12ac20f48198a2242aa273c13509cd20561eb83bd133920463778c1d020920361de8a928f9b12ac2fd841e8f3745e48e0879a87bf17cc3cf928907be4a443e648098942304a402c5f322490e562f992890729200696080e8877b04141de82628ffb00a403c91dd0086403c153904105b608ac3d9806c8ff30b6c3de47f580f21a3a3f5c75513cd1f9637e90988a4714e42918f3e8fc714e42918eac8fc3011417947dd854a19123edd28b1f951f6634c87ce8fa34afc07447cfa5123dc420f4129828204a464e40e981d239223e6c7190c391f260968de883f31a642594011802207e2022c0110089082600882088f8f00448564061802201823e2c0111e3d1efe00893a681a3004406847bd8022494206ac01101a91ece0088b408f5f00445d342238022088a3cfc0111ee50fbe00883ee8f3300448c24797802255ba3bfc0112ab91d46008954080c7004403147358022465a396c01128891bee008914c8db300449bb46d580224bfa354c0111f611a66008924e8d1f004491a468d8022467a345c011231d1a260088f6c883f004420f466980223d12013c011004d176e39b855081d3176c85480e88cc3128c252930d2821197673e8e748bb7394c2ed80e90742182e38c8609a2764eac28894f28c0f0a2c97345db8b9e03a60748d1a8bb34ab413145cf9742) (ReplayFast.packedGroup 6 0x20de41b89028073299401c4a978f9a3f3c7b74a798ede2a5a53ac2cf0d4a1c4c26e4a6594ea20dc00380651a6a3a1c6db83950b0e299253bc405159d161e014901f00f2010c354858694eb20dc00385f3007a34d403c868f1da629d49c98cc494eb3b4c80f91871c9529b61479364908b05c44224a6b8e261c0ca64918294d342dc6044a07a2960f7a4fcc79f094a201446fc57b0b064a4a423c2912ad920de0038c3b106e019446f912b1d0e4f0c6db8847217a3b4a423c007106e019446f8c3b22563a1c9e18db7108e00e246fc0071ece392a41bc00723d633123e7c66311bd1e6e2e886ae8073001c768912f007116163e687ce8073438400380391da10a862c282a1107500e63cd8a0714d2001c6db8039000e20dcab089f8906f001c4218bdf194232c409780ab27ce20dc66f4a69940e1e6c0038c7d188e3432503c79b14d2001c5038029107645e442781211d6a0a846d5909b1b0d0a86014884f05421e7a503c0070f3633ec6868a0722da565c6ad4a07800e472468f479b800e1e6c4818799140e419464993931bad281e3cc80071c96001c8458a068f37001c3cd839f2aa233ea3cdca6b0f363662535c5851a6929a601c800725fa34d201cc039000e3b42532c0071daa29168c08cc4943b3c0c8f64a07a782337a4fcc3c31d6900e62ff912f0071276e9ff89da93c312cc2b38459004d276e72184b30cde162a01cd0e1007127063cb830093331b6c3bc871e93271de491b496982d2248498a8924873756d4320403980720e6c6df43e3911a42021cdc39b0be601e401c8969083e0f8c4c995611792406404794c711c255441c0c61d0d320e0438f499380720e6c4b489931b72364c8e58c8c932717cc03c841f222245e414784490a22048424983e302c61e64257847b097a117c6ed846d137525a60038db68f374f0493b8dd70f32361a1cdccf7007300e401a8d3d07361e6a4aac23d1d1d1e6e1f194c6873701ec01480430d523f9c0b5911107363f8463b8293181e4f0a1cdd1791fce05ac88883e30f3603cc149815108be0e6c4b48955137e15c481c439b873639ca4b4d1c91c4d255687a8dfc8f3700a48bc911100863f9c03d905b0f36058c0c381070cd20044013806d03f603b418d84e31e6639fc9e08f3a8b7b16f42e289e08c130ef472544f9a6da0f4418a84e3842e1594579403980720f8c27c879f0c12023c27182a1298d238651893ff111a1d1a271c5f300f60a3c7b7888d09c523765358a690b7e29b245cc95712aa16fc4ac46098c121e7c00383e3011e0a84202914310ab215466242a180f6010c8078fe3005245e4150810b02c645b40be8567004e11640594609800e0f8c1479111080a023c12d8ac710aa182227cc03909f2240a3bec7990e8e062458b8015022d13e61f188b909f2531c14888dc89f30f8ca63879f0be63f9c22480a109f21df430e870f1eaa154c31f839f1c8616aa3bec5f327fe28c47d688e10efa34ec22f89c1138616e44e248b987c622e414583e3298e1cb407b893f82d2207c9d648b98be601ec7b792390b06281c5188699117203d438f901902d2207c53c8a770b72171453a81a514c9240e0038d3491d71cdc2a0850a90ab3b5411e8e8690170b5c171825d29a9202628894768d834e4c69c403990aa001c3608809007236947bb8dbc9013015c12d8809101603cc7478eef047a087c4aa480b84e60f8c7b785f32472223434d858b0ac2190415088eb1ef6202c0048fbe91d734a48c08d3a9013015c00383e3080a015c12d8e871daa08f44a746c1901209cc360480984e60f8c40488eb22223dec004809f10163332475c90104e631ec46ec80b1fcd215613988551f2a33da42ac27310aa3e5469e82731f2a01ec1f18f6f0be648e420f85830dde1a6424988b90e3e406440f84c11a6d22e67b785f3111a01ec271488d85ce3eb44544855800e56ec69a4843a396392a405cf6f0be611245188f552471202613986088d8333dc8888c8c8c1333148888d3489c73dbc2f98449146248e43cb93f48843215477740998a9e073202dc28b1edd001e8f5800700b602643608ccf0c9a333204cc099000e210a04cc00700b610d4412405b901222e444688dd28fa016c30481e3084231047708c3d0131016e40486c100b618242718081127e0204090828b244618947b482372946202a46ed47d000e331a458c8dd0a192236475888d127e2022446c88d0bfe108421a803511612236475812115322024304843507c651f4446828b12061b0402d862524461c3c49d8db9188604dc09580e929464c5ca168325043524ee082865b1dbd016e304857f00b63b7a481c00709c6022a305c0351b79001e00390a91011001e3058007086a561c43b48218c162082416c14904c5182e416800711d60f8c404813701d2048409584a722ce050c3059510905b23ac00388090286051441680070c123b7c2bf826305164b7444a48eb8102202233ac145294d15e65ba8f8081ef4f0c33993c30f3e45b433a839f0965001e00380f71dea499c61f8ee881ef10d443b80079206208440486090af2094c015857f11d600f40408083024209cc8a0821503aa001c7ad91e724ea0a6c0b580f70b22488c08c93bb1c1923ae404893b0af22a64475826317422022475c60904a615fc90a880907c60a2c515860724460e14a5188eb01d2)) (q (ReplayFast.packedGroup 6 0x7364e8876313a5049669b93a508e204940e6927d1a7107360278d391a36505c43e4125a76a33da07fc515240502a607f81cd05420494743827705a603fc0548b55024a380c84a82a1824a34d2054c0a9024a211c74340a9824a17fc01c82a105a634ac9258d5d1ab204ec8d180a885a704941cf8e4b054203fc5aa812500720b4c07891ef14d10e7e09280ff1c9634d4768839f24be380a150cc69024b03fc0e6812501fe00e415042d380f62d54a18804309310a862ff8a9900f63a1469482a105a61dfc74585870d774ae471c4587984e010c03d8499a49a3f9c24c916a85a737d43e18e8885430e7c5aa8e39220a3a22092c0ff024a07362c382a0824b03fc0e686bb115a01ec0ce808125720b4c092877f1c0d22b607f807b115a45b43bf83d4927b2e9404f48ad8d7603fc23881cd09de50c42ff8a99008601ec9268fe722d6126460287c3158912668c684a511420cd424c47c3893604ccae646bb839a03fc03d86bb0f861dfc69b887da4ee341a3e1d08d0d7703fc35d916d1a351aee23881cd01fe1aec68d9431249617fc54c8fe722d602840be80e70bfe2a6469d8d391a6e10dc0828fc111591aee7f3816b0d751bee87a8d128d7743d46834499a31a128c2f9928d0df6423c30e92390d460a441e494b288e300e466f840f810600e469941cd81fe2d540e6840f220a22d2207cb5510e634da140d3a51a9907a67628e6324c1073607f8b55073e0f5207fccf901fe07a45f48281039a380c014958d00f21dfc75a81011da507361408cf903d203fc0e6840f08e2007c3bf447197d2064c5f48471024a380a238cbe919f634346ad816d0ffe463428f8941098a24f2207c28119f207a45f480ff0102103a0f4c0ff1da211c401480ff039a126435d81212a8a07a235dccf90be611c403c92d3092641641404499850203fc23880b51d6a050467c85f300f24b4c249905888e303fc2388ea122563562238c28101fe33e49258471235a3572238c28101fe04ec2388497810234aa238c47109c20a0401c85ff0153416424b84990a56130c06f952d015111c6140813b01020a0407f887c815314ac8238e1b2b9e02a423886bd0d7646fc3e1487da346356a140c0ff039a392a07fc1cd050201e407f8c0d0efe21f46c94c0d839a03fc6c98c0d1b7256046c04c0d8f3221f207fcc0d19f234945f4828100f21dfc014958d0be64b4c249842704c64ae4703816d024e03fa606c1cd1a4a0a0403c877f09dd0a0667c81cd19ea2fa41408c0d1b264b3c6c04c0d99ee0a0667c8cf5249617cc6c28281181a39e474a8082981b2f941a442819b0a33e467a8be91b0e0a0492592b91dcd0a062f98e79050236640928c0d0fc6480a6ccd2b91bf5361e6c28cf919ea2fa492581cd1bd239442f98e790502404c71d4281ab7e0a026c2c1cd2582346a67acd2519ea36148828db89b0b33d4692887319f933d669281cd1b2244ac67a4d25a58234926bbd1b907ed159e00e85669a4b07349da8e4c99f331a40e6803919f234946bb80e900f217cc3bf86891b9656046c24d77807234945868dcc9ae70af409c8a7e9a4b07344004d05961a3b1a67cc0391d0a00e40e68cdf100233e2681c2db07a1340695c8ec699bf09dc6994cbb8106354205ac029016932be0418d32974f0af4131480d87ae155c4064b1b8106350a0e6c1cd005245e4090884f203e554403c85f3174e492c9698493195e2c6c75a83c31da12c6e58d8e8d073257347f28ea89637098c0828b1b21363812657c5f325a6492c0248c5109521514411873716e63d8497481b526d61432628c5f325a6276c30e86ff13c3278425984551d6d2e9e0e69179024200a4427955100722e9c74c8eb52136385a5d3c1cd203e554401c8ec5120b4cdc70047df820a3b44a768ed2839b073448287df1a6a17cc73c4905839a34d41218847a2a23b423efcc512496073475a93ed1a56122c6ae41cd98a2492c02489050fbe211c9f881cd1b7a0e645088dba908f211c3ef8c51120a2fa45d3484799ee1f7e62889052496012442381cd195e1f7c0e6c71902b64fc45f488050a960f3451b87910f2a162c2c48739251a066c0e6484798a22414423924b0fbe32be1a48ca1a2563a323efc42706921f7c6bc42818502020a64ec6950da131d62a7845f2af1030e37b80c2920b31b463a890486930e6491d4281884e0a041a44c75a76a2af655e808298db33dc9da8d3686930d247604c6980723b0a633c2771d09314601c8d33007244ac7424c4385221892620cdcf276a3c2a61fcb0d1a9d308e6118d4c987b3eb43224c2985ba11f23fdc16715ee1fea611d3371a15307621184271b99306e7438f651da92fce11e8bf29827139411f4c0f8a2e44225b9c54516e530369e4956c96e717cc812873725d208c45b94c059a0e09dc6ff808684d334d41348e0297e709d4a154bf1a42e34425efcfd9015e009a0f7c1d704ea0af40f74ba78256462c5d08da6847f053c11f448b8ae2122a5ccce87017a380a111c22304b12de6145940096eb1a647da4a6b912e29aa5aac4a70f3d2b165628d370562021a5a0cd811b7231541314a6b829e129c535861c9673004c00e90fd10d6085a137ce0504de216a58bd38b20620f34296810495a7051c80d4ab98aa2117c7c38b78906f057c3fd40398072023c41b4a65826a3432481c7310f15) (q (ReplayFast.packedGroup 6 0x4940f48799045e003c07f422f80a63a2402982a1024a07a42ff8a99045e125c6d242a180a607a4092927d0bfe2a6427a8079231a1e6428c82a08a5b14b42978e4485430f5c1318e391bea0ef483b41df801e077c07f400f80f24634027800f10f907a60298e89024a014c03c918d09263a2c28a82b704c5014e09280a90072014cabe81e90f320a842ba8cd719b652b464f45758542049402980391d8a472c2ba42a1854202a466380a9024a17fc54c8053051e07a445a82a12afa22b4665839908761104213852d193122b6054812500a607a42ff8a99051e22d42f98079083e12a43e688ac854317fc54c805303d2049414782a1116b17cc03c841f09524a2454b42a1824a014cabe89411276252c45a92f1054211024a5c93b1fca3cda4a0c12503d21e64029957d12820e647ff4941820a52b470448b58152049402981e90be601e420f84a90f9a0a3c2ff8a99115b50c480885a30d061c54310482988461f0e29084388aeb558407441e98f86049402981e92ac23b7495c8e4c83d304940299561024a014cabe8079231a07a42b4c5f30b3a56c20f4d57d1cfa01e48c68493051e17cc08284410cb63aec09d8e5080a715d402980a9007207a466b803901524ed464841e980a600e476281250bfe2a640f485f300f2107c25487cd0aea014c01c856925123f3c30e88290e12125c6da4569824a00e4054805303d21e6403c87cd04c60ccc2b447c380723b1401c93a51d8d1df677c93a51d7115a670083210ad115d601c805303d2098c3cf879909263b1470081352b9915a612d8ec9047a252a0f4c03900a607a20f5c4032a99014e05481eb00a6331c281d3b51919125e2ba810483d702a409281eb00f246343cc804f10fa102c96685030fad03fe03c918d0be603fa21bc7c3198d077e03c918d095e12c42f9859d251256c47e781df0c3907ae02980a903d6331a1c0cf0311360cba0efc70903be44da1a7c5f320f64112007c079231a12bc25894310be645242ce8fcf0546488c30e92e9065e10dc3be8079231a10dc2f9861b0e12003a0f5d3a5199102263b6833f1d81014e1a7808900a6049403c918d0bfe2a6405485f30a3208bc07f825b081607aca878ae115be2b3c1cc893b1dda14b43ab8ad90f2e2b8a117c5f3251201e48c684a90f9a208c39b863f260a168c1528683074e1c243c686950c3907ae8ba823d020a15d46de41039b7a38248b78ee680a702241a7812500f246342f980ff0be602241a7812500f2463405489db0c3a1a64259845500a60024169405380f246342f9805301ff45242ce887d045e0e6a029c079231a17cc12d89db0c3a1a644f0805307360fb44a79175047a0b4407f8dbc811302a40928079231a0d3c027887d04b617fc54c85f3011249f4a2d820909ea163c0818568811301e48c6804f10fa17cc4ed83810c3a488c0448699096619bc22882cf03d6125c4a841eb924a24c40f5892090fb167497483f70dca30b22b4c61f1f7650ca081c25b04e615a48ba823d1c12040c131456984e60f5c2b4856b23d115a630e871f0d26255c4a6894b117225643b88eec89eb049403c918d015217cc39b92e90b461614384861d0d2a1e2c27a8b088703013c03c918d0be6276c6288380892f08f443e434f824a17fc54c85f3251201e48c684af096212b4054834f0ad63f3c24b869b0c4209cc2b44497892e049403c918d0be64a242ff8a99069e44dc2b08079231a12b42f984af07361a7e176847d1d6d125e0928079231a12c42f992890bfe2a64257834f1f9e15ac2569065092e1a6c31082730485125e09280a900f2463425885f3251217fc54c84af069e3f3c6189136869f04942ff8a99092e17cc9448079231a12b4054861d244609cc1a781df226e1c24ad985690ae221f21a7c5f3024a18740908079231a12b42ff8a990152419400787090d3e22b42aa83d704b621f411e839915aa2bc4566834f1cb521f676f87c3828e098a24bc5f32512049403c918d095e12c424985ff153202a424b861f28663f3c34d91370ac2190414d8c31222a4a5c6dc4497824a01e48c684ad0bfe2a640548273092e15ac3e18569a3d208f48f4856922e9125e24b81250be64a2403c918d095a17fc54c80a90c3a077c89b87090d3e56cc139825b10fa052c12185710ad241548bd8ddc90fb2acc49d83990ad34e9477341df8b4615a40ef839a892f049403c918d095a124c2ff8a99015217cc8328437092e186c00787090d3e21f4456d1490b3a0a8c84092e890fb096c559893b1cfa12f2007d289226e168c2b4800f0119125e0928079231a419413985f3095a17fc54c861d0ad61f0c121443782161f5a121d1e9047a0b4495c8e50824b049421b8d2b00723a641218be90256049421b8496908f0edc91b4243886e049412147c38be64a242be85770dab44dc8c6458792c2258c19c896489a3168c31f44998816253a21bc12507bb44ac69a412580720f7474283dd1a5204945f48e5887bb02a48958c7b024a02a489583dd007230fc1efc4d10efd0f7689581250bfe2a641ee914907be0a6c94b8cf687bb126489581250152251c69d84370ae20f748f44499a2560494054825b128e200c3bf8d3888e317cc944841f0daa4a44402439f8efe102c40d42d388160fca092c12505a622d469642d3824a44bc69442a18a663782092d12b0249) (ReplayFast.packedGroup 6 0x21ac3848a6890d748243ca8791110e1ce439888ab2a19040e00785750f9e17c42f988dd0e121bfc43588ab0702040c0e783b3132e2a1453e92990ff616124cbc5f30dfe003c2ba83810f9e17c453f8aa4820706f43bc85450f061f5c08b864305360bf408148dd8bfe15d43e785f3251248248638997151623742058015116e0fca545c795290e2a2c4648eb691bb06f408c8aa48f9f207c0b489310f9e24cc49085c1199639448e58ede8aeb17cc944800f244e1c2437f8aa700560124036806f049e092422f88dd119e0e6c1f58ab30aea2a747ed877b23d92ace1279409009200ac2f992890be2059c03e8a77121e488c10c86830042116a54ec7090be615d40e98fdb0ef247b246ec5f3244e1bfc0078aa700560124036824f28120e04384806f24ae207c0b488dd0ef62a741e848dd8e9a078c4988933125224d449289270b7e37ba2c3c8dd0b0d104e4d98413135d2a9e22f840b13552a9657b80a8953b0e9c32142b98f2a1e2c0db8f03023e514c15c8fc0932f506c4cb4a978fc6098a33ac67519812a2e3c887950e7240fa53bc07d0be629dc334447180fa2dd40078a850be64a242f88213115609cca3f811f0f321a4cad882d307d62e44238488b8be217cc6f991370d060e044454a858bfe2a645f7912f18c519d633a81471ac9026677287d31f2650b40bb84ad01311f7e3ef8d3495072a545458339150511c64f0808508e12a0603e890f14f929fe53e81770572045a53ec5f325121c2437f91370702532a53bc10f25a529a689b92d294cf55ac01349dd88be25045528aa70b86299a1a5c9dd16a62cec1a58b4894cb432c08f8f030702190c19582a4943b046408e90cb1fb6287244dcf031136163a50fcd79225e3cda3b4d20b0ed22f1c3b88b6e8ed31dac3b4876316d927860418d7893bb2a8454483451501265e54c8c091d6a3154631495d943e29f4542833f14fd256e4cb89e9067e26920e5c1cb1c1e074a4acc95b12ba25624e0c3b70601266613d8d3492af3e1c45d47cb89561f2a4a6c9b7136a1d3c4dc43bb926e2aec497430f9d820eec187494b8d6e509a421c8431d6925060418d3a9277020c6a348dd91ba0d0495948dd92fe0d344c548cfa67a4f0a45dc8bb169a2d6245dc8bb06a20d145a748bb967a0cfc5a148b9934626943ab89a8916b0ecc944947f06560e0217ec8b905fa17142e089dc83374fe40cd8505260922b6050911690fb4c14426c2a50c85210e75c8ec10a4226b23f1d54911760cfc1a8897e8f871e54398912682673acc6988e1302663bfa2bac1cb03921e1c4cc85748ea30fb4495452d8a5a3ad235dd0070c850afe33182bf04b90c3e492830f124d19761e380b7075647b22bac0b70c850ece1db83b30c850afe7a982be877715d41dd8d6a8aeb05240988e2a8ad335848978f228a5b52ec5328d5889eb44dc08c44eb909a217224bc7370a8a1e4a238cd6d181e3592230ca9d151e1dc454f43bb826a3462172c8dd05ca171488642e5956e170455a42438286051c6b541df83be2c444678b4506822d42117c0811ad5077e1dd8b3f1621049640f81690153102c49540539e361972007c00f00723b0c09280790be64634029877f094602a42ce92e9115208bc23840a9824a014c03c918d094a17cc9f180a9051e057438c94dd03be0cd40ef82d9074a3e8c1c941df87220e3c1848fa28153003c054812500a617cc9f18079231a146475a885504b6102c27a8e0281ff04b47014053824a01e48c680a90be6014c2ce92e9115203fc147957d1ede15a427589c10afa22d425490e508c22fd42eb86ae81ff04940298079231a077c43e804f01fd077e2f9859d115201e48c684ad095e077c117c2e505c62c02029c0530152003c6624053824a003c029956110863b42029c00f1d0e003c75a80a910aa075c13a8c1a801f02a40298039001e049411780790efe2c3466c422f801e049411780530072090c2ff8a99072a01e43bf8ec71c024abc6da42438072014c0078125045e17fc54c839500f21dfc60e8ec702a617fc54c8c33257203a48f887c3020908be02980391d0a0494007824300a602a401c8cc30072014c1178ec9047a45ec6da422f892e08f411744f586422b3a117c79f001e2d5428c80a904b6014c01c8263045e380224bc03900a63b22117c32114ed014e0928079001e1dfc2ff8a990be6463425180530ad24a243a8880480a7049400780790efe014c746822f2afa55841cc8a111c7e1f8c220422f80a6049403c918d0be6003c9f185190efe098c7458df5064208bc35d4053824a003c02982438be629b2029c125001e02a40298079231a17cc9f1877f0a32090c245c48b04c50a8695c8caa848733546758ca70642040465b822f82b204b44934053824a003c126805317e6098a029c125001e014c2f993e300f21dfc6de8e09255e3b9a029c0a904b6014c11e849880a7014c0928079001e1dfc08288291dcd014e092800f100a55b42b5827323ee55b413988050ad617cc9f180790efe090c8f4900105a2098c704816b2a2d003e2ff8a99024a00e4029800f051e0a8474d84971d1a22d41174497aafa2c7c74f42a1824a003cabe828f0bfe2a6403c918d054222d42b442a180a63a240928053001e5584746957d073214b4220400f8072014c0078e84845f4e9474e41e98dd60cba007c5ff1532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x940618061127d08de2c4804915da01b2030c00f0056160c2f8847108ca0394007802b00920b2c0fb806b00ca083c1f9806108ae08dc05942cb88ca003c2c1804903620b2c4a585f10be61364987806506763d5c45a889b0b4d136601585830be217cc30d810d132d119600780490056252c2c185f10be601b40fb806508ca11c6086816688cb00ac0e4820f07660344a31423783ee01244a585830be217cc89b823686a707ec30d890305710cf622f8858857301244a5802b121e009c2af918c841f117c03e8af710b106ee01583d1203a504a0dbc95704c5044e3ca85db0f190436024894b00fa243c232410993922f3a061c00f004a160c2f885f32512044c19e80c329b22a140b481670f4a0d5c0db833b0fae0d34a3f40c3822617cc944800f004a160c2f88a850186059c89b87c704c6042444381bb021a1394376873112b6041410787630ee2269a107c9a3132a0cfc4f241bb804a0424007820f0be217cc9448a850b06044c0b3913702d2030c39a804f037605ec53241bb801e009408480c30e6a013c2c182cb05b20b6c44382630be217cc9448a850226059c89b87c702d20d342f99289023e06e415c8f870375042613180250186003c2f885f325122a142c1811302ce44dc3e3833d03be042408687d7116a0d36781887c867b044c2f99289001e00942c185f10bfe09cc4a2846502cd0ca6409880f068a20e2169c9a30fd62792089c5f32512003c01285830daa2a1406181130f4a0d5c19482070f8e1a64108930d002e11541694329801e1b54012858302261e94131833d065226241af8960867b2494491835b126d0cee006945c8227030c0078a850daa17cc94480250b0617c419e82cb29620b6408987c70fb2119434c87d309b24c340e4845508164b343f94113804a0cf4a58800f041e030c54286d528660cec1318471103e072457b87510226287219dc6d50676098a19ec0c3001e2a1436a85f3251200942c185f1067a0d343e384650a310d361a68262867b1b542d3433b86760cf41a9834713150cf64b1833d12c90cee493833b1245136635684d904c6249c19dc33b12510d5e7728311057d0d361ab857512520d34492475180f617cc94485830be244dc0bb942d0f8e4c5c08c8f03065600340108765110e1e943a8476584220c64188875193da1e3408246d58be64a2400780250b0617c42ff827303f6082c106861b128a119444d8af70186463446e86d52196009c027875107351b562f9928908b255ac059930d1d6e0b7417482990dca570c42644fb8d5a2372233c74f1789119603e86d48487047c133817928c508de127802b008a518c19583b30235032e57b892c804b0094024800f0056032c2f98237110e097ca0482cb0c4a19ac0ff8243070201b417e81690386070450f876904c6256c3b7876513c9097e015824f061a01b2121c88704e607fc17e867513b908de2f9861f001e009402480cb04be093c121823714ee059a121c3d70cba4df211bc5f3046e2bdc44d89331252090c3b8876b2a0624d407a8936846f003c0fa824f046e00ac024894b0be601f4022890f28c60cac1d992532702207c4b48929124e0ce413142439d82090caa3425f84e6003c012802b0092032c0368f8501330bf44a04025804a17cc5428ee5057e0b6c23280cb013205a40b3825f0fae13ec23346e791721b9c3b8875f13d513ee15291ed13261b6c27b84fb2a1a102c5f14099804a3b9423287d301311d6e8368eb48dcf278c3ad89e6813300942f98a851dca0afc18580cb1f1e3e4c04c8af7126624a449a8925124e1dc44534099804a17cc5428ee5057e0c5c16d84650196030c34c868922020c044968643103e0264152457592ca52144b94471925224dc1aa892288cb17cc0128a851dca0afc185831905b6032c7c982630fc63c0c197864313da19e433582a504861194027809f065a042449642b593ca278c3b389a2837726444d0833f13a9040e4f68104818701f43fd40258196040c01280c320a206ec0e383130cba41aa061c0cb0be64a240078a850be20ad4090816700fa489c344918d226e1a4c17e80c286570e04373832b260a3e9215ac02501963e1417e8675125224cc49a80a98ee20412012c0cb0206003c01280a90242059c0db92271f8a4b0c8f984708153009406587a305fa19d405440258196040c2f9802502ce489c12f81d10d12153a12fc5f3076605ec0bb923703a74c147ed86428187098c0828edf1daa030c77340258196040c0e481d30a9e0094054410387ae207c0b48921126224cc49485c1077a3942065c00f0be64a242ba8103005601244358317049201ac98e83f301964e0c44581c103760f1c7e0825f056a243c08b87fa9117040c2ba886b062e01ac02483f32706032c98e85f3244e1c2437f8589092e0e0445b847d2b3e11547a983b3172e003c01585f115022bdc495486b8206003c01585750be64a246f9893f01ca21ac7e0806921b521ae2ba800f020624fc2f9928914fa059c0e181b510d61c2437f888a94fb003c0818575127e039c6f985f1244e1c24a048a7d0b12084c57b827314d30b944a0499795ee226c46ec95d04c51f3e14c9504820715d42f981031f2e0c5c77282e3057d040e2ba87cf0be6040c0dd83c70fae489c3bd887c8207003c2ba87cf0be64a242f8810302ce070c0da807d150a) (ReplayFast.packedGroup 6 0x225c38c858301ce1ac43599431129627b40188c1f18e6461c60140a9804a003c2f9810d112e201405481a905ae0b841e941a98152003c08680250be6014c40285f103521c0c84789df00f60976a6c887c8353043491340a9821a0094029880503520b8412e8713015109760d482d9004a043440286d3001e0b842f98897033a2fa42ff825d0cd60ccc20582c084bb014c05441a9801e04347b7828d004a20142f98897033a2fa42ff81a905660b5c1718a9917de4b2412e861d18ca04ac16184cd05c906a6007810d1ede00945f485f3112e014c402819d0be206a40ff86631f1e0b0c20d84a3213e4204847847d0d4e0d4c20584c5259a566a161cbe90b1e17fc8c688351026205c40783c1067220e476092370dcd06a6007810d004a2fa42f988970b1e014c402819d0bfe02a4389840b03521b4c160c98d133a26dc1e089b4835319bc16e82c308fa4b0c1f940a9801e00942f8909f0d9602a48c6405385d6014a0c2c89b213e46340bfc32904c504360078583004a17c408682eb05c2039e84f80e6821b003c2c180250be2014c63c80e78816206c8c640538be60bbca1882a51711009600785f3004a2a9c029883f01ce0b04086876f03510436007883f0ab200ac14594410092252c2f8810d0e820c9c0bf868308e64cfa0bfc28b058a1c541c583af09710436007883f0ab20434127802b051651043dc8049129617c417986250e2a1c1434184a910d50436007802b0516510402485f116f2084c162806d01da1eec23c88b11099039e0078aa700560094145805328821ee441f8049129617c4160845f0eda039c08681851eae0bcc0bf9107015e1fb20c2c741030a0c9c341847329c50c9e2f98705064e1f2a160c00f00a6009441f8c74821b0b1438a86a681e326844e9877113a101ce2f992230766066c22d4053954e01244a5800f0056009414585f10b06514408680f100a63dfc2ac8073049e0b041ec82e107560ea43d2850a8583003c14594510b0617c42f980650fd501ce14585f329aa1e94969801d00f2084416a890306ee0cf2029c0f1001e2a9c012828b28a217cc0298073049e06a6a6c83d880e7003c012828b28a203c42c1805315922a9c01585f303520ba416c83ab074e191c024845f01da01cc1f5875080c301842ba86d50a6239a20d4c00f004a0a2c553802b29aa51442c18053159203c42aa80491296312c1ec934b062600748c681a9261a0ae622a84510d5d06a633c8f8b2545014e0078025051651440788555154e012401582c1040a07dc7e6836709fe0ae400d90b926be1ffc40b883503521dcc0298e6c89ff1c14193838a86cf003c0fb85f306ce1c149fa86bb05710d9e007828b28a23f340fb8205071621bc48788b88583003c012828b28a203c42aa85f1154e160c015810d0092252c2f994d51efe0b0427f82e911161c1498688a9020a1eac8c6836708a2190a445c00f124600923a8c5550c8703b435744ff801e17c42c1802b021a0b0414594d50092252c2f984ff0e0a4fd498693050c860bcc05783352222401c39a93fa89ff248c00742c180560a2c16c82c1116a1c1419a8389011e0582078c00f0be22a9c2c1802b021a00941459451007217fc44586cd0ea213fc1e288a7119e2a640788c63181231ac46ac5292431233e024894b0be603943d2946325a605fc00d9106914f0f1446e44ff801e00ac024894b114e24840328249005601244a588cf0be61e94969801b12461c1498684730fb2235427f887c92470a2c91c4921851651442f994d50f4a4b4c00d845f23324c34382873d121f20f408248a7801e00ac024894b0be2160c086828b2692240c0fb94510be6188438288a692070a2ca2885f329aa1e94969801d0422117c31087ab070a0b2c42c4751804a2a9c3a8800f005601244a588cf078a1a4246ec02b0092252c14594d501ca01b2348c28b0be61a443104751801e009414594510a9e1d4245cd18d0dd60ae245ac28b04220e2c00e83350dd64632453c2b90f5604123a8c0250be6003c14586210e0a51445538f870b06222c3669349020a1eacab9918d057221bc24981fd071204843a8488b9efe039e12782c10792039c18e486b88f202bc5bf484d88f24b52072c0e500d24c3c7ab47fb879a1fea233cbc108ce2f0a3fdc10508be2eac5d645c58ed204120cbc5c5032d1fb62f992890c4a1c5457c47eb8b0a02a64188817015220d23ecc3b30e82143a15ac2b50fb21dac3b889e88fb326943b189a68f4b12a45be476f86222de23b6cfaf1f1e084a3b2c7750ede26923a9c2d5125d1d4604084bd1a6d1bb683894bf2ae61dcc4f546d58a4a145c7334691a7ea21f22edc9b7135a1db44ce45758a7239f42908e6e8abf157c2ba8ab70ee62a522bac77514f1157e5578aad0ee22a4a26ccfaf1ff2084a238d573020911960958a8c86a73b94331825d1ea6089432342cb8fda1a448978d1881870b2c061433b934227443af89d68597083c4f3875313c9083e3b7875d13d507364e889d30b8a254a061c1cd13a90096007808f0049018e5898b0506722c3a030c0531e4e39b2012c025001e160c0618049129617cc03087a529b206ec0d883d30596070407281c700c60194a3140638056160c11b804900e2083c024894b00c60d4c98742cb801e0124015894b00da07dc0329463008a059c57b93ac80c3)) (q (ReplayFast.packedGroup 6 0x48e4145828d0072082c1318405136e260c1ae8246867310144d7894f1366170476443339e061f8a194c02b049e07dc5ef9462864f00ac038941d1fb10a060408d4f0502352a178cec31a02392205bc0b70be6003c08683270c390326021809f285201ec01582dd05e2032406881f521b10c9e3cf84a511bd0c8e76185211d8d0c2e7d784011f1e3e148c840b7801e023c05b8273004a103a05bc0b70c490bfe0958d4d025e342a123c0811a6508ee1238262816f003c05b802b004a043411d86b308024d4a11dc0b7021a003c012803901ee3dfc2aa80610476039a086c039004a0432162c4011299091e13d8d32846f009420041bb88b21a0a086cec31d920d246da40e79e1e355c8d68e6481ab115c06a40b78be6187400785830af6009405b840503c617cc2ff881b01ce1acc84f841e81cf06ec7d78ac9044102de0128409016e003c2f980e72742009401c810d046e0eac4ef86770c4a0a2c9be8f91171a0b7c78c4237816e06ee4a68104821b02dc2ff81bb001e02dc2f980e72742009401c810d04e60a2c4a68236821b00e401280e7021a02dc2f982c5048e003a162c2c5136e26d44a6899d12ce199442542df9aa23c2c78894ed1df50b16185835285833c3c8978d56846f3c3c6ab904f1d8102de01284091f5e003c2f980e72742009401c80b710de08dc139828b26ba09b63f18b1a843b371475a93b51df102de00780e7004a078c2ff862704da0c5456486850cda1db41458f931f2202dc2d589af109625dc10e8597136109b60078faf048f078c2ff8221936e260c4dc899d0dae1d5411042379f5e1364109866b1dca1d1a086cb9316be04343aa8b94837721bc160819d157106a662c8c5b274a31720cbcf051e164e9478840e7804a1014073817f936e26d44d987630209039e007858315923ebc01284050072039c14589b7133a1f4404440e7801e160c5648faf004a00e42f98a3110de039a086cf091e1e4e9478a40e781ce0e2c04440d581aa120a073cfaf1592077a044c77d1d6900960078025011201942ce92e90db617cc45492890afe17c4073887b0e6e086c2f091450d264b0c605868281cf17cc2ce88a925d24a242bf91490be248dc4c98ae50ef618ac3e18251043611dc9964089804a014e2f9800f0afe1872012c065004a04343bf8053001e022438688890e322fa45ea87030e26006c03d84a10092252c2f8868308e64664267850901ce3fec4ec826c81cf17cc08680530092252c01280890e061c4c00785f10d0611cc250877f0036466426787d90a123adc0158f571d9e01b2044c065004a04343bf807b17d202240738ff107c21fbc41140e7804a04343bf800f011220e40738889102e20d43b3810481130094007810d0efe01ec029804917d21b3c0d8808916e606d47f8408995864fc41e98088821b01940298049001e0094086817f0e1a1c640d483d682ff04340298049004a003c2f9817f01ce55b4a6c828b0375039e02980491296003c01285f10be60f5c44b858301cd05fe08680530092252c007802b004a17c40bf88052ada160c101909f048e459a0bfc00f00a601244a58025021a17cc0bf918d0036065c0d4c1b10cba0f4a0cbc02b0516225c0ad83c509ba136c07281bf00da54d406b946282ff014c024894b001e00942f98131894a065a086c02517d204340d4807b02fe1c345ea8237217204c211bc0530092252c012817f0e26003c2f887030d0604340d48be917aa1c3420d8079003a006c01585f30362222411b861f04e609b4267845b281211dc10b946311520fac415954f127509b63d594092a9e3b0211bc0250e1a003c029888917d22f5400e80490c360acc10281050f56134c2d3417f835204340078053005600945f485f302fe2014ab6889b0b06080c105826d21721ffc11b8831102e1f8c41a8803101e204c1ce8fbc84db00940bf800f100a55b410585f3021a2fa40d4889b0836152c8b38121263209b445d80790046020428d8d3882ff06a4086800f0be60b1431182df03fe05fc760881710720d44407417f801e222441e8f0302fd0b7e007802500a604340d4841b058a0074024802b042e01b491e910b09b90b16007858303521b2c161c78902090ace0d8802b22ad06a600780530092252c01285f30be2423c96984a50092252c0cbc4a3261a18720c2c51d0a663b4a086c00f004a17cc0c240a9a0f20f5c56183d280a700941cf805281131dfc9f8853f1586209c2c78813102e20e4863808880a7009400785f30152014c08682d705c20f440c2c28b26c9043600780250152014c5f485f103c617cc086874d13f22014ab6870d251253641ab86910b06082c84f858f07a2463418a8831106a200c1948197101d043600780250152014c2f9810d05be2b445c4410d8be60f5c44b85830e3217c4073d09f06464632029c065004a2fa400785f10be6014c402956d0e1a0bfc2c1828b04160612029c0a9004a2fa400785f10be6039c029810d211e01ec85c8bd502631ffc40b8813077a35f46f48deb02e637c2086c00f004a2fa40738053015217c42f9810d274204c484f85190aae102c42187e30d4a44a2098cbe9231a1e7c85c88170ffe0ef46f48fd71bd604c441b410d801e2fa402985f10b06427c8c6879f21721ffc41c8817077a37ac1a88355101e082c40340e78152009400785f10be6) (q (ReplayFast.packedGroup 6 0x39c10486ab0be6187c1398401082632ea104c5ff00720094086807501ae1c0c07389df0e320ccc7c8840e83cb0bec16d81e481af039c2ff8039004a043400780d700f60864104833d001e17fc01c8025021a01d406b807b0432082410a4219801e17fc01c8025021a039c06b83e3043208de2f994d925124f0c11b4219804a17fc01c810d00ea035c1f1821581ce1aac2f98197880a3b241ab8b9081af039c2ff8039004a043403a800f032e085401580d70432035c01585f329b23dbc9918353003a085a06bc02b0be615ec2c1861b066628c410492890e7a00747dd83792696084406b83d8842b00e401281970bfe043403a80e70d56003c2f98405136a206c10489af048e0d5c4a742098be615ec2c18584832f17fc01c8025021a01d400780e7032e00ac1048215043309241888219051656749be83ab0a62191210cc5f304320de4a6c83d2842b08240078039004a17fc086807501ce065c082802b0d563dbc1458f9105be2bcc27185ab0cee3ed2104c039004a17fc086807501ce0ccc1e041978d5617fc0868405136a04944d7819710960c443318ee51ea626c42da8ec8832f170c6208f04824b10140cb8125034a2c9a0f2c1db22ad039e007808f073a009400780e70efe04144448401114622fc3b888bc81cf0e7407385ff007200940868075001e13e4015839f00f645b4021820928aa3b2410a818d28c607945f691ad1831085657984e30aca08541458b748a633f4c27fc66d0cee1c7a1cfc0250802039c00780250bfe00e4086807509fe0e7a1a9c28b0be62dd41a944ff8be623d47d482d916f203d443e44f981ce17fc01c8025021a13e403a439f873e2672104c8f51f521a4c5bc82090e3d13e6202899d06723ea41cfc9b51366104c1cf439d801e023c01c8025073a17fc08680750e32139611d8cae873b0e7401c80250bfe043403a854f1f520b04266cf8701e108662f982190aca0e6a254d237076e10261da80a2873b17cc00780e72b6e17fc01c8025021a01d419c8f6f04e60a0417e8cba850300ac7d788f525860c6c03640e78bfe00e4012810d001e17cc2bd858301ce161403d8281034a1904112839a850317cc2ff8039004a043403a800f0af6160c0738585003a081c30d82111f5e1faa073c5ff007200940868075001e186c2048fa9040a039c23a886f0971039e1408025081217fc01c810d00ea3ea41ce87190aaa01844fa80f101cd0a060128409034a003c10285ff0072043403a861b05020f0425484b98b0e098a254c86f075a1912031c23b00c6098a241c9b9090655ca140c039004a17fc0868075001e023c38c8705078212a49df8280895306a42728280878317cc1e0447786524c3223ac6e70209102601284010811103e7d687dc85030bfc1404409881e17cc00780250bfe00e408680750c3610241ce85831d92112c17d440f807200942ff810d00ea17cc204840e873b00942ff8039021a01d41f1839d1dca069491b88b30c890e7601284050bfe00e408680750be6102423a8b27073911d62f980250bfe00e4086807508120f8c23a847687c717cc3cf83e3146111de202847710de1b6c91b83b71f760b9c98982fb1e22373c77d8abf1c3111de202847689072dc43b08b6088ef2c9c3738f1888eb17cc01285ff0072043403a8409080a103e38c8b27032d102647a82d9078348dc518439f8ee23c621cecf051e224ae47304125936626d42dc89b0821b2a6462b4075804a003c01c85f300ea0494086873729b228c4982863f27422014904883f0c4a15942d582730cee21f4197903521324db410b8169005610241a58b1a86ef4b0c0d8410d8be6043430e40d7849206947e8872b0c8e1d0406b433d808645b4a2a823787ae1dbc1ec412580ea009400785f3046e1cdc86387910f1a28c4982863f0a7a4da49d0883f0b5619b420085891f12464409240d781ae1a0a11bc23706790d9e2f980790b09035e127824928c63b3c7ec8f5708ea02bc06b435d81d2397a1aac167016e2bdc5448aa1067e2a3a1a8d2c32419043600785830af601d4086807b0be6161219ec0750be626744db881b020a107c2ed875509ee26e2123c5c31d9102de6a1912f1df101d6012800f007217cc05b923904e60a341458247005601d4402835129b20cf407b909909f232ea19ec02508020cf21a9d2c31156085c11681db07350cf61a880b70be6003c91c807529b20a2c1a6828d04c64a24402824700560cf40fa81ff28c601140b3834a867b003c145833d26da40748c84351804a1004007824706a217cc944802b26a50d4601280b70be60d4c200835086a70b6439c949d0f1a19b43684351807200940079239051a09cc14580b70be601d41319289100a091c015834d06a207d40ff9463008a059c57b895c86a30d4444387e286a32e4465d433385ce0eac1d38c3c80eb003c01292390516091c105820304c60ccc1a8840100ea26dc4c1901d068a0e944c64351816e003c91c824704060ccc0128401067b009401c833d15ae317a19ec3cf078e003c01580251fb25092199c0252472003c14582630416078c2ff87e31e06100411042bf937a116a123c00f24720a2c05b85f3048e3b940ff8357057e098c18c83330f19091e0079239051a09cc123833c8693536494483cf11590cf601284050072253c4d989af0b8232ea123c00f004a) (ReplayFast.packedGroup 6 0x434944820125fa09cc801820f9f0e153c5ae405580aa083c4f1875913cd01564eb89d30eae274200ec00b0be6087400e94d9001e00942bf825d0e6e016c9ae83d306220c241898afb2586015210ec01d00a617cc10e877b04b90876029801d0be6087412e4233936623944da421d875648da10cc40315f50856a45889a84134ec42104201872a281a0f2c15506b1076e2918e8081ab003406a41d39efe1db202dc57f00b5065e35b836281e31cb49e140e78f5208ca05bc57717fd02262938f9880e7277c12e4055a1fa100a00ec039004a003c00592fd003a17cc2bf889709c9007601c80250016003c2bf92fd003a20fc272401d80720094007800b25fa15fc02a8253005617cc0448073047602dc80180e701e21b6c7da8217003a1e643cb816715ee157a078c8af00720094007800b25fa08ec2f9887d05d240243ec84ad0106308c6a540e780720094007800b25fa0224039823b056a400a05bcf870a9e03c480140738016003c2bf805504a602242f0859f0072009497e9215005617fc086828b0c0e28ac3828b7925f60e14911914108be528c03982ff016e039c17990290a220bfc0408d4d2062342a05bcf870a9e2a8a044c00b001e15fc02a8253005617cc8a292c3042e076c1cd85d11eb101d62bf828b01ae181a02ac02500aa0f7c0058089001e0094201857f0bce094403a803925fa17cc11d819703ca2c6a044c0550be6002c0448737260a208c9448075001e00e401290230bfe043436486c3032e3f6c05b86ff0f063a0c34140b78016003c97e8025007202da044c07500aa002c01c8025001e4bf4044810504021cf40e982b51f6a08ec78181eb1635080697485d30dcd022603a800f001600942bf808929d6074e005800f25fa00e4012812501ea09cc781914504d902de44387e3016d022623a800b0be6003c2bf887d05b24dea02ac00f00164bf401c80250afe17cc0e98089100a3dbc30e827320061b9c91b82e905ce0154007800b204617fc01c8025021a15fc2f9861d0e261c0c35986831ede082410081f5100a48dc1748481227a006c3d584cf057d022603a8039004a0874044821503cb003c01281e503fe07aa0f2c00f0016092c01c802500ea4bf411d85f3073617544b3408983ca022403a86ff0be60e0210ac1d30413003c005857f004a53aa044c1e50072009403a821d03a60224373886f0db63ed495087650a9e03c20f2c039004a003c0058075043a074c2bf92e7056a02243c68f030fc607fca7541d3801e002c2f981d30496174c1cd41d3801e00e4012800b00ea1ac4811857f0bfe0434029869303ca2014381909f22e6451434182dd05b222ac24092370fa6116c26781d303d63b020f2c039004a014c03a80f503ca1bfc10e85f30702221c0f541e59f0e02242a7833a80a7014c00541d386460cea0c8c88711564a840d2811d023e06e40c881cb8eea1d744d441a595ee059ca814197869a226c174832a824b003c005857f1edd01d6007800b00720094811857f0bfe04342f9828b0c0e225c41f922325121fb403a80d700160094201800f15f64bf42ff8039021a117c073821b0e821b9c16040e7815e466a06bd14510e209441094075801e002c2bf883f0be6225c01c802500ea02242a784cc81133c2478793b51ba501d6005800f0c0e15fc41f80890ba601d2044c5f30ab501d6005800f0afe0a2c911883f0be6225c30392fd042645041c2836d023a01d4031855500c21d4a03ac84703a5018e0e48631039d002e01c8025001617fc08680750e1a018c35587870802022420989ad1e0a149c78540898072009400585ff021a01d40738063801e035c2ff8039004a0434092800b0be64a249e180750e1e018c04486ff070256dc11d81a50e1a100465d929f03fe02dc0b4881f032d035e01c80250be6002c2ff810d00ea1c2438680d70e6e21f4a4e867d08ba10044d540d7807200942ff810d00ea002c38785f3001e018cadb81a50e1a1bbc13180d70802104a0d2c0890bfe00e4012810d00ea002c3848f88832f2a6c54185bf153d04962ff8039004a043403a800b01120494031840508263b22092cee50cc61ddc18c886d1ea608943224089824a17fc01c8025021a01d4007800b00c602242f995b70e1e1c343cc84970d5a05941728ec8824b17fc01c8025021a01d4007800b00c617ccadb80890e1e1c34377826301ae10045c8408980c617fc01c8025021a01d4005870f001e17cc3bb8089005618fc2b28887042d022601c80250672018e007808f0be6009400585ff0072043403a861b001e1bfc3878089040a049403d907b25121f4c23b840500c504960128089034a003c2f9800b082a17fc01c810d00ea1c345768125049217cc1cd4089804a100401c80250bfe043403a86ef00161c3400785f3082a1c3c04480d7040e186c0f28039004a17fc08680750dde002c38685f3082a1c3c04480d70c36065c1738fad04762c8c56385bb1641065e30d88870fa6018a073c77b0be628c206bcf051e22354478584950a2a052425f400b801e023c00540a987ae0c4403581ca801700942ff8039021a01d400580d700f61dfc1f1800f01ce1aac2f98237032d002e2ff8039004a043403a80d70e32039c00782090efe002c00e80a90efe17fc01c8025021a01d438c861b080208ec43c42098bfe00e4012810d00ea)))) (q (q (ReplayFast.packedGroup 6 0x18941398caf04c6001c3ef40af932a27941a2898680d7153c02a401d808a003c00e803900d602ba064c64f1db1030e1cc86531de102be7d7800b03c617fc54b91c701530c2c202822080d73ebc30b85830d9a0b640528a96808b023c0078045015e012403581b11f0e153c1e9826305d20e9405481ff130902a6015806d00d22612035c0af00560124005800f008a1e8c31294331296562c0d8854f00d64f3405483d307ee0e9445b824302cd01ae31285830af600ac0058059001e0acc036802103fa070496580e509ea0e94035830e815f002c00780450f463e4c06180af05f9030e02c810500b619d461740af808a003c7c98f9100160aa43d18059223a02bc2058add12ee26cc4d8862f1e8502be4ac805b185e16f433a406b877614b47f681330a42196c2334045801e011435886b313da2fe4638904b1d810116007801d008a012401580c303ea07fc12782490a9e06dc05783af039e07440358167263a0fcc03e83ee8187002c03a8057055206747c3854f0ed225ec4d08953039a1e72057c7e10b1d02960f4858f00fa107a03acf7f1f1e3ebc0158049042e0f6c36586d307ee19bc61440458072078c00585ff008a014e3a4874305b219ac36640459f5e00962058220803b18942c181050d960ad2007c28b001e009400e936502b648fca74401d851617fc00e81a9104230ea012c00f051618942c1800b004a4d940ad94e90d0210748b1939d080201141e2801d06520c9a022c28b0c4a1004005931b072627b41028add1e7a3ca49338de4804b041401283c505162f84007801d00a6518c015862503ee01142c18ac9001601642ff805b185e0bfc410846480b707140614053804a0f24145800f003a0f147ec94bc804b0a2c3128583004a0b643668039856a0412012c28b17c2003c00e800b0bfe1d2401289ed058220842b44025851618942c186ca803b18942c18405136e26cc00e899d159205fa00ec76b0209003e00783f112960124205400f851618942c194330016003c9b2815b29d21a0420e91630bee136c229939d02060f241e281bf2a1a462419a87350721003e14586250b06003c5648f870a9e1fea007c28b0c4a160c3658f870a9e1712005c5ff0be6003c012800b0072408c086801d00f6004402d889d00a5016e008800b003a00942ff8039021a17cc9448201001e01ec81192fd00b602941ae83d7077a156403a868902ca1ab40578a930a6a3c22057c5f302ca1ab42af86930b0901d602d800b001e00942ff8039021a007405283d70be6004403a9289040208d497e818d05e602bc021927f04be163c0b284fa815f0d742018814814b002c00780250bfe00e4086801d25fa016c11d85f3002201d4811807b251208048b680a50f321614349840315f64df417f816708c2400a052c0a5003a00448b6805b0be6002c03a800f004a17fc01c810d2512080497e8403015e4df4064821b015a0872057c025001e002c00e801122da15fc2018afb228a0d42052c01d002245b4005800f004a00e497e805b047617cc03a857f25ce035c2018afb164a2c8c12883d316261dc4801407585464dfa008c00b003a00942ff8039021a17cc944800f204615fc00894d900ea20fc05787090dfe1e1c3c28683014a407415c879e815f002c00780250bfe00e4086801d0afe01d441f85f300225364944820125ce02941e8909926da0c54961855102260d3a052c5f300ea00942ff8039021a00741a4801080eb002c2f9801d0022536400780250bfe00e4086857f046e016c1e98311062a086202dc00b00b6003a008c00b003a00942ff8039021a17cc9448201001e15fc0578075107e00440218253014a03d408940a58016007401285ff007204342f992890402003c008807501e2154401592e90f2617449a94011804a17fc01c810d015e01d4384800b0be60074944800f20461bfc341857f107e41ec100801101ea02943cf845901ed029617880f5046a408c0928251043623f402580a508062f442ef412581ea418c089c62b1f01004603a80250bfe00e408680af0e12002c2f9801d2512003c81186ff0d0615fc41f838120f64bf497491ed024a1e7c22c801101ef0864064c07b0436012c3344011847601ec3648b1b2622012c00881ea80eb02bc005801d004a17fc01c810d0be64a24100800f25fa0324078806106ba1554254807502d2207c406407580ea11c2064c0c9015e007400585f3004a17fc01c810d2512080425484030a9e120c08240c9815e007400585f3004a17fc01c810d00f64a24100869301921a6438f40c9801602bc007857f0516035a057c00f001600742f980250bfe00e40869289040208d4973820f20f602bc07b81130d92032417940af8016083c0078025015e1e542018afb04a2091a057c00b003a17cc107907b001e4b9c1398607204600942ff8039021a01ec944823525fa1b24361840316360bcc02582470f2250ec3988683015e0044aa64247803a00942ff8039021a002c2f992890402570c2a8421d8b1e0d52107c00f003a002c303821d0be600942ff8039021a4a24100820f008603dc030835d0aaa0ef447487471f162d8a107c00f003a002c2f992e704e600942ff8039021a4a2410092fd2006100c107421d801e002c9738273004a00e497e821d13da400a10ec01d00164ba42e885f3001e4b9c01285ff0072) (ReplayFast.packedGroup 6 0x1c69941cd998a00d485a8db6839701a458690a91a69071e76f924b1dc5070669d924b04ad06960a984a725b2069426d41b7991205bc6434199a68e407c0a9945701da0b640cc86c90626513c88f87d30f1906a61298c36834b1c2c44841919baa42d466e418587fa2fdc98e91b90f5d06063ca83ab0f1505fe22a8457023905e607080df19710596027927301f6079c8654133a36e4caa054c179064a02a2098c51f170d049637e93708227107c086d59307ed0426071851f091d03fe09c89f281ef177c86085e681ab181448d402180420352034ced300d23ba477380f1a9860d82034ced31dd201a46dd80f127363baa078c0071d8e492c85a8cc881cb0a7457f40c980520ff4397406ba4963baa034c09506c1018e09b813b1ad101660958d69025e345a00ec0591da60184007874d00d214e4031801d0ca60322031c06900b2003c3a6800b0aaa03c4775406180b23b4c007874d00d614e400e865300c2155c031406181ca03dc030401d80b2007207bc00f01ed03c629c888080d30164007800b00d1039602c800f001601a46378d71259e38c2034d40f1cf501860058059001e01ac03486530e9a155403089d080d7003c02c800b1cf6503c73440699ae244147974059801e1d3441480e500b201a40358eb507ae0ef407884a702a645dc53a8d731d0d03c614f8e0280d71d34035406980b20394414800f0e9a01a439480f101ee3ad41eb83bd01fe44ec69a40ff8e9a002c3408999163103de47d950a81e320a40728069085e1ca429294891c05016641480e500b203c207aced1225e34d2078c00b27823c82072c829001e392a064c5570c96018a057d4df0e861b9420f406b8aae192a031c3d7077a2daa02acf671ca9003e0078ed30016003c031401d80163baa007c01d001e015469a956120ca039475a4055803a003c02a80c900d603c49f68ec30e521d34005871902b603d4249849f09ba380c9c491a7238e02ba07acec3085e1ca40c282f681e34fb4027800b0e32056c8da8e03094e469c89c931728be54ec11883f681af387c24f8e1c81930074007806b01923ad4078801d01ae01aa078cd3520ca03963d08e0281af4fb4064c74d0016558438c8d3500a6181c8958e8680d7007402a8059a3663b4200ec055001e1d340058653003a1d2402c8fc91e4a01ac0c08f1324b2100c5cd8b9d0ece2d8200ec01d00a902be2368bbe80d71d24792818114e1015600588291db1003e03580af00aa1d34032800f1d0e36dcab080c3896e098a057c0550e9a0194007807587ba3a1a035c05500d3002c76c40558e9a002c2ff8a99001e015441495611d723bac74584b71b75018ea078eea80ab002c3a685ff1532003ca078e91225634fa022d3b51dc5009674b8082803b194c9f5400f811e0414007801d00d200ac0058fc9004a1c64389804500aa094c2f09215269a018c30c806b0f7e44d437681dd0f6d01ae129802b167101560078025003a01a40058fc900160154267805313850116007802500160aa42bf861b008a014c03a4025801e0074034800b004901a6034806b04a621c48a2837680d73ea41404069805615fc30d8fcd11ea3ebc07840638896187c2fa85ae80a7030c0648ed4803b0414007801d0e32002c7e480531f8a47cc9b9805509a606fc034931304c603fc1828653025634fa029c0af00d6003c00e871900163f2437388870016003c7e486e70d621864139857f003a1c641318053045229ac5ea92a103960cec26988710fe6018a057c06b0afe003c00e871900163f2407b8fc523e6035c02a84d304c601a46d983050eae25d41a3899a80d7003c00e800b1f9201ac30c810500163f2407280ae80d70414389871900d613643738fc51f26084a035c719008a01ac072c6ab081608ca035c6e71f5e12e200ec00f01ea0a2c035857f001604147e480e500aa1b9c0e28fc523e601a43ad8263060a194c00e40e585523f24349871f0dc21b7c9b986b1034a099c1dc821b01c903d603580f5001d03de06b86e681eb15fc0058fc90a9e035c07a40afaa1e1b9a035c00b001e02bc145861b1f92041403586e70d263ea438f86e10dbe03960c88262815f002c0078fc9015e1aac07b40af820a3f240e986e68153053408d40458e321c0c5ea80450fa501d64be896f04c22652035c54f0d560152034c93512661d5c49c40259f9201aa007c1050016003c2bf861d29be17dc973828d04e6181c0124053995e001c034402580a62e04131802500ea194c034407593ca279c057874f228a278a029c2d300a601a60418d3480a7194c012c0831a7d007669f8ee329da3baa007c01d001e05648bb400f804a0074007824500b601d4511800b00a6041402c82c480b710640984053801e00940058059003a1e8c02d827300d202a402940699f22012401581b107a60ba4072806d0382071c03484df28e22f4c1fb40e5840607d430e89cf2a72079a054c40b1299016e7c8800b0c4a50cc310857b223a17dc0728075032e0fdc024805b020901d626b81c509b9016e02d810908163ad478089b2804b00940824053a0d2278404192331af5009615a81e3001617fc7d78053004a3dfc05440258016014c03a8faf03c617fc01240e58bee0cbca45804585d6304a00ec08f0016007402c8045001e039407bc54f01eb015408240f1a0c206c2072cac90b06)) (q (ReplayFast.packedGroup 6 0x98c5d08d36808b011421a874d0075011621a80350a8a01141e6814d02924ebc12381ce829336e467b925f1b01011621a803503964e6c02290c91682059c124408982920222133cb0d1a45090e0ac86cf249214fc25080791f961f14121887484c311cc341903b09a1097e07080be84a30c84713424b809e1f5c49e80d31aee0342124c4271031091e0b59074848b03ac486424380f21a3c2fc8159249214fc36791cd0f8a11cc1f042378c6e0fda11ac2ed28d508ce0bd931284530eb40524227809e1f5c92292732852061c08387f8811731ec04580808443139c703421b896a0ac210cc0e31ca504d60a081351bd1085e07d83f683d712d421a81ea841f3904027943100f60a9c16d823107ee22dc3de42098a8a08820ffc8b708fa12bc08c41f7886a196401d41eb8a5e51ba029c42700a507860c587d6838312dc75c41b7908a06da0d4c6e90351029619786e9014906a6375841e824b010c3f2812500d903d68e0883a81cb001c76240bb8dea1bdc77040b99f863d7203ad4c31b7101a691d843b00a710946e04025859e0b2416383090cd647d200cc0270cfa0782008ceb7116e432a007c0690032002c008874d001e45b403a901f27e214fc13180b9004a00ac05d805317ee06a423480d90a66123a05dc2a9174234fc67b8533166d00963a68291004a014c32983fd1a7e3a5c2998b1c804b0a441548263004a34a469f8cf704ea0392012d40f004902e61318ba11a6901d600c8011001e45b400580750052554404793bd04c6117c05c89c30ca607dc77140b99db236dc25b8e8680eb03d400c8011001e45b4005807500220064007916d01ea3ffc9ed8db880eb194c022406980320044007806900ea023c0038d33225e3b149f885ce80eb0064008800f1d8600648b6800b1db21ccc7ad8db680d30064005801100ea01a400386531d9901d600c8011001e45b40348007247636d2034c075003200a4aa893bd1732098a023cf85228a3e3c7bf92b680330064008804727b621da023c01918a6004200cc0111dae07fc80f8ed10de6006478693491d0e09cc2f690fa803307fc80f8ed700221d3475a8721203e3b44a32821b1c05004608281c1203e00a4008916d003255444278b41038200a400c8f7b04e6213c0479551001617fc80f820f04c609bc62a822921aa37d200cc0110a8a070401480b900324d6c02483fd269a0fd44a58046803300440e0854500d2006480f820f22da36e46c08b17168102e600c81c1203e00448b680b91b7100660088545038200a400c935b0092252c10c80ba808f085c02340bb8382407c107842701723b7c417843a8173070480f801108be083c4e18209219202e432b93371c1502e699b8e088033083c0e0901f0022117c2a2805700d207ac11385b1084e151493a92b12bba08cc7708ee31c0a19342ca80ab16f62ea42428487176a02ec05c85dd0bae04b45758019175d08ce11493430c9a18a48618e0a83d7109c0f5422990923832113cec51c0231549c58205879a098a0f5c0071d964f2c76441c1820a083c0e085ff1532002c008916d03d6081411385fd1a7623c421d422797ca0114212923324c23b7a0f5c0071b6a34cc2138be503d50816024894b0a8a08120e0c20f002204140e080071d9645b46df84271a7a31342a28065010644bc21d80811dc2050c09584a11d7a4324154890126b2088410488c11ead0706107801122da001c8548cf71a66070491d422182f647ea107c011041e04142a2901f1da208840ab83cd029a073c8e98e0284433ad480f8ed12aa20f0a10ec3f32642299a10dc14b08be089a10cc3fd269a011c98e82178e760f1c2e9879280d3052c256817b00d23112107c01122da07fc082854501ea4fc438693d71d6a002c76c873304d108161fe8bf7263a11e4239859b0b423f041ba889883ff34d48548ed6829b05ec0a681ce81af1514250817b24de01a60678508804740ec43e4011804600ec03480291ef609cc8bc81570242407caa8801104c6035c76e919d1c0907de99b8e0c81af098c06b84e72456381a06bd22b1dd5008e034917902ae048480f95511d6a3b4c701802301ae410a034c03b002201a40fb810500ca34fc69c8beb03fa34dc8f8812102b6053c131919d1a0d07f68d98d3883ef01a401d80111a6a34ec69c88f1142107ae003949480d300ec03481050343152c0d0406980d200ec0f4c011161a3baca068edc80d300ec0088069020a3b6476991b31da2152c38693d71c06127c2a5870d27ae380c0218ff302d6027a0ecc12b097901a601d810500223b6476991b31da2152c38693d71c0601a424f8ed10a961c349eb8ff31c0501160228dc0839b1bec6b24173871a0e3c14582cc80cf060403340699b6e05cc701403b807601a45868ed683973b848978d3c83670544131419988da380201dc069039607340f48105161a07ac7258ed1006a36dc8bf8cc5006a36dc218803b21e6380a01dc0490052392c01a8db7268a09cc01d8ed524963b640cc90d51d0d06669258029033206a201dc0df02e210c428f8c35187215b470d846908d611bc9f183f7230e026c0d984910bd2164401d8397296e076424e86be83d72c34a3d8e4a83d300d403493a51b6e10c44e641e78f0209720e6c06903962c340e6901f1da2125401a8db7086243c20eed2b91a35070632b81c083a3) (q (ReplayFast.packedGroup 6 0x17a436380231002492c9608e50835b01e434785e9035a10d401a80070046098c6da924b04fa1b1c30541ad80f21a3c2f482632582008c074924b04fa2d2a0d0c02303424c940e841a182b2346a0cdc159273610d401a8e5500a64af20bdd1c91be905ce0a984da82b3008c21a800e81af035c937817b0466471c067850c829b010c04f818f1f024104a8f82a6826b194472841299b7633447454127ab26107a08dc2db02e503ee2ce90e51f0611f2045c2bd027202fa02ac1b7196a32940b68c96804b00946698cb3024e328a012c135025232b2011c023004a01540458c9b02a603ec9a38cbd03ae046c66682792386003490d831f24c9046e0128055049a03ee01280550046022c64d8153202e098c011802500aa022c64d815322ee32f407d82bd094e29d41228caa81f7009402a80230116326c8e1800d047d022e045802301f6332415080231992108c08d82051999046eab0802481f7008c04580ab00aa1284011802527e223b49978ccd020a526c646408b8046022c055d1c91955022e011843504c6009402a90eb02b2391c65e808b006a3234666812d015609cc0328c07199e090c7fb8cc88117008c21a800b2a56333a030c079103a062c8428a2d235e028a02ac023198e10d402a80350046140a02ac023198e008c21a800b281a333a012c023004a32ac7b38c7a808b472464d4025804631ec012802321523332012c025004631ec01184350016333c0d08894804b022c011c025004604146298435216a21da011c025008a073c0118060808b011421a8025006a008c02a807900ca128429e811b01f63fc41f087370d1e3f2c069844f1fde17e42c0878f239a0ea483940fb886a009401a80e1216603ea08dc02300d303848e84055886a00943a6803b004a011402a8ff102d610d401a8069215210d483a887680d341d467b4055804610d4012803500a601a4040843900aa06b472a939b1ca5015621a80fa80471d3421a8025008a008c01d815900f20194250924911c61b3c121870b0e02107c903846280471d3421a8025007610d40128035008a019402a811b07c2113c250854b1f961cdc7f88ac3029a1c2c011414d889e432439b90c70f160f3c34b903b0335046e21a803500d20204090824901f7219c43b4055808a10d4012854b006a019407d870b0e0201547f883e10e6e1f6c0b58261000e41d46da4055808a009494a806904c6046c02a81431265015603482630286015208dc435006a014c0908055087503ee250854b09ad01a669f939b1a79015602a80691a7e09fc77a4069a7360efa02ac0550106095a02ac0831a7900960128055086a002c5868eeb261236ea012c02500aa10d400e8104804b0154012843500160524030c4390a364af47274025808a1c3403084350016015403281591fbe4194ab0808f0a96459c00482631f0250a428c82a7004a0bbc1a591f10815018621a800b00aa0524022806901f6053420b806081f710d407d806180c2041207dc435001605242a5870d27ae105c69c8cf7255e341a034c05500d2001c682406980aa01a407d8435001601540a48045082e234a07dc43500160524082940f03b610e2049ce41127901a621a800b00aa01a45868eea80d301540228895286201ec2a5870d27ae10d4005814900ca01a404484170bd234e4a0f8d068113107c25184630cda1a8489a4069a52a098c5d088d280ab01540228069086a02240058053257a42d46c94089808a015403484a1086a002c3fa80891caa14d48e48e1b239e383423481210126062c08d853d01ce143a044c04500aa01a421280fb10fd01a6250843500160564997916700a6235a02ac435001601a404480551a7d0226034804503ba08248bf8cf717ca0222104cd1b17ca22520eec069000e03ec6998f6701d103ee21a842500161f5c02780fb24e60fdc8aa80e10a0a245c48e862d08750226637810480d3011421a800b27e2098c0348ba11a7d01a60228089216a10d40058cf717ca041432980688113109402284a1000e10d40328fa71ffa50dc0448d33032f2f948be843a8113128403d841f0bea2074005924508e60ed48b1874520820a9c96d82310d2e065c2f09010808b011421a8089006a0774726917f1b71077621a8035276a0772044c435001602247718425008a0822044c045011107764398d92811310d4005940d10e63952022c08903ba3b7421180451dc208160fb843a808b02240ee8edd008a10d40058ee3040a4c246dc4205a0ca558470281e98f42098a0eec089000e3b1493e90b51b7102260ee8089039e4982044c08903bb07740f49261086a103421388770a4e3ffc25d86590dde1be40828205218d07a621a803503d1077602284350016001c0ee81e980a649820eed06524fa24120a6c1dd1a71011621a804503d234dc0a6803518d9053621a800b029907a621a81e9048e002c134d0a91dc1091e771842504134af472641e9a20a0f520e7c435084e108c1b04089886a002c0a49260808b01140828435011234dc9da922f19ee34fc0e5c00b006902260228105086a44bc04480351dc2526c6dc4089808a041421a800b281e3b8a022c045011210d40f44149884a108c7754089886a01140058089029a34da044c04501121c3c1e6854501020ac4857820911921e52044c263086a0114005814901120536a068d3e8293) (ReplayFast.packedGroup 6 0x56341a0418599a207da061c0c3043236f410c833d268e098c64681851b7e45dc0a991c91b0106162b68f79030a52a219ed111011e09cc7bc8dbe84330cf49a38627068e054c154819d01d6098c06f8218868f472485a8c9a867b44448ec808f04e6519c8e48f791c15086609c829d13e1030e0618dbd1b4a067410c825b191a038c11e857101d6280404580f3059f09341314219a2f2057419e8da48187030c10c917f1995086610c82cf22fe10cc19e958d02ba00348e48c9b237a1c9219ec08b04c5086616780f304b6086419e8345a2fe333210cc571033a03ac13c8ccd043208f450042cfa2fe32f20bdc25b059e1262061c02928e656348ec80c302f50d0625b8ebe8117037c045433d8c92320a19dc0df12290ca61948d36867355dc6b1433384f251a2195c5470e2d0c8e4418322865300cc1948cf722fe31ea194c199006633dc19483ff25da10cc69c81710a3e0caca7d823908d2041439484f286574bb416f432999ee23dc69980df29f611a4247851124d10c9e29d9360864b56847a74323a9f64c7c1fd932125da0fba187c0df0272411c05f800504d60d041384033838e393401981c704fa36e4185cbc927be3b7485e8ec4838f00cc0e38d1b061e0c2a189c53b210e1f149b0430f835a0fe411c93dd00f2189c97680af01d632ac08280e11472393a185cd1b061606b46cb830f25da36742368313191203ac0708a33271253da189c1ad1b2e0c3c9768d9d23b237a48bc815d0f423652187c3ff23d63222078d08726c21a747cd80f0861706b49dc83099c9242f472742f185e231ea182ce8b217a3a1217dccc3217a332217bd0b5034103c6078850885e31b0469942df9a7242f469942d3a7ae4884389846308a608fa003c0070eb50b3e0038854859b001c30442c9800e1cca163c00729490b160038d5e8583001c73542bf800e31f215cc0071a3d0ace0038d0c8563001c6b042ab800e3382150c0071dad0a060038ed884fb001c7684275800e30ea137c0071ab509b60038ce284cf001c7904261800e3b4a12bc0071cd909260038e20848f001c6fc4245800e380a121c0071da908ce0038ec2843b001c7844209800e3392102c007196107de0038e8683d7001c71e41dd800e3a820edc0071a55065e0038ea28323001c6ec4135800e324a074c0071b6d014e2368b848067014c726805301d204d40198ddd00bb42d467440339b72331c0198cc708be0384489805d22aa3e5c42d905512a104d667e90b518fd03a60298edf032204d48888627032e014c0748ec483a30aa44bc40e984e6014c0748f791dc104d60298191026a073e1fd9594826b04d4029c191038e014c6c980c9a16a32aa029cd1b25ca032497280531c91071e9238190836f42d463d419ba206354a0c8c00703360644003819b001e399a0cdc19b035b001c725419b8332001c3998db708663d1c0cd41a1800e33120cdc007203e33120ccc0071a6901767bc82731f2a45d402e419780f200a402483fb2aa208720c2c35b06be097a078c2ab0a0d03a60648db922063b7a064c007019203c476180e91c9103c669980c9800e23e406480f11da90326047818501d203220c2c0071c96003c5228e8682b31ca40824149a206459467f413599fa06846b2405380a603c672880e98a92407c83e405380a603268818d9280a7407c87582731ef242fc6664023800e003c725400780a6032409a80f1086a002c0118dc102b214d400391931d9903269d980c9004603a421a800f074103a69d98b0d086a008c00780c9084a014c0cb8e4e819305240c2819b00a6008c09a80c9086a003c07a855101d23eac9ab4185886a008c0a4800f026a014c0058185033603248ec87fd0a6a472470d81991c0d066e0118149030a14d409a919303a106160a48023086a003c09a80e90192346a0a4d3b301e2008c21a800f1b2504d60a48135086a014c0058ef0829304d40c28149086a014c0058159235a3b8a0a4c13502b2066c21a80530016052495e419b826a014c0c2815917ca14d41cc8440830b04d40c2819b086a008c00780530016056469f8ee301ea4f04775419b8046061409a843500a6002c69f80292b7656342458e90830b04d421a8053001603c46e04135a76610d4011800f026a4c020acc43500a6002c0ac40f1a58210d4029800b01e20566011800f1ca903c69608159004603c40748ba3026a48ea078d2c101e205640b9d12b1c7103c6011819b02e60564074818501e1066e0b9815904cd05ce0ac8053086a002c72a923b02b203a401180f117ee11cc02480530bfe2a644a586531c72041414e8be7258d03c691d8159026a10d4029800b1ca901ae05e8d1680a7014c0358435006a4b046df4075a17a354a035c053004610d40078e5280a742a4078800700a607dc0118075273610fc0358ec681e3014c21a8023001e13ba05dc26301760412072c4a702e501d602981f714223b9c21a80f080a7014c21a819b00ea00d443985b1004603940e38db900920ff432681ad07e9014e21a819b00ea00d40118435001e03a49258e4d1caa014c5964075886a00d40cd81b710e6066c21a803500ea3b7a0dbc4350046003c72681eb1b263944213843c835b164414e86008343440c6a6419b82b2066c0d08007035a4d1c0db8435006a008c6da8da5249647fc30541b780f21a3c011898f04e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc2958199278251dc24784bd1a7203e42348493034507462f6856d04f2075c2d4860e836f405408241a38a8243da0acc15504c5030696782488093037c44740458182011404a81a3006601fc0ac90b50092189c0d68cab1c9a00ac0db8e51220639241fd82a9053a0c8a0dbc57f11fe173a060c049008a02540d181c7006501160d18045216a02547b38329047617fc6638029018104fe25a813f2891068e25a845f053a189c04a81d0830b40c412240c19ef64dd442d407581d64ad2022d0b500ea011466680c123b23182060c075008a42d466682a122f20124770852b24ee382c0a892e5278251dc0d18ee901760ffc971404580ea025406080c3036e4f7403a80c1036e12d403f8095030a007c85a81fd19920114156c53b268e054c144c1a5062507f625a807f012a06149a3826302722c0a0dbc4b500fe02540c2934704c617ac164830e818301d485a804903fa030466392e5222245e476281b704e641bc1ff91c91dba38149718151020a02ec30840c1827614aca2c807503fa117c85a804921c6030412f9111051209a6a91826284bf14ac6648c9b01d62a1c06f8263147a1be42a08721148d03062f5852b28b242d402481e922f20304131815119a237d20f4c45f193603ac65e80df0ae627dc0a881e883fb117c313809504fa14aca2c813b048a0304131815105520b2453d4075812a01d425a8329026e01d404a84b501020ca203ac049012a117c12f832901be01d4313829b03f9097e8d6826884830d0c699423b811e06120fec4b508be25e40fe8912844304ec58141fda8da0ab4174900a83d3098c1418f6a838f42a472941c188be4ad20cdc4af09624c349114149857a097a095c45f1225030629595228093012489780c080eb0a744bc4049a16a01d40cd808f033604ac11d8095029231ec0608513096a025422f812b0476189c02482a9053a2214599854d015e071c3948b348293189c640804927ba353c0a48d6c8337030425a8075033a025431381592ac2066c15481c103d2052c14e845f086e29ea0f4c19b0382025403a819d02b255840f48c9a838302540ce815922f2048487180c0833701d40ce809502b2558411d819b038232fa0cdc09500ea06740ac956104763ae406091112aa209cc110412ba16a04a600781a0818342d409480c1198d04a60948549033a025401980750102020c095950b048104a617b80c18c4e067404a803300fe030400793dd047601240db800f0a92189c03a819d012a00cc03f80c1025208ec024819b03fa542c8ac8e00833742f4094c00f033a0254019807f01824f74313823b00920d2203ac23b033a025403a807f006604a40cd8e470242438c774419b812a067403a807f006646cc0948325012a067403a807f006608ec6768eab188e38bc0a59375012104a604a819d00ea01fc01985eb270a02540ce807500fe00cc11d8129005a391c82d8fe10242066a094c095047604a2192c095033a01d403f8033047600a48bc955118ee0484192835f9d7a0d5e8718c551c5d0c968bc812121c6066e75c92a524d501d61928075216a333203ac35f225e01d2024c02b1746012203ac325033a0254060823b1ade066c5d1807483370c9411d819d012a030401583570c4e01240cd435f86ae0c941af83619dc24f3c85e8eca86bf08ec7744325a1520c942f5823b270a34e2192c19d012a42a4019406f87fe4f42024c3fb009253ec98f9327064a01ba1abc357054202540ce807f006608ec60b826086af0d5c0cc435d892612ea11dcbc904750d6e0a39204847708ec17b4359a0963afa1abd0a90541092e03d824a824b0dec09240478056011a1aac42923c90a1633c828486a7138400e4351883256c2010c01b00410d3e221800a869b1124005434b888e002a19ec07d02563f5c03c81231a2201ec0b88cf2816f02dc30f42858ce60da211dcbc9001d07f6131823b20a506de76f91031d89068e76591031ddd066e0cd8d7482e7433c7654159818205648a78e3882b3346c060c173034606dc14285b1086607f40ac912b197a309461080c083fb07f4194428582b20a14895911919790ace19e8e88850b096c1948d39128e34ec69485130ae20a142a685c902090a16577950115cd05660ac8285229e0aca1a4cee722063b1a159c1f11d150a168a78e8882b310cc1948d39092a144c85e8d3329f60fec234944d02b213b2137cfcf0c3d06de13781a302e60a140db912f157909c61fd89aa84df068c0b9826f04e2453c159433d9dbe4bc466342b3a25e3a22138cd3b1a524bc463d426f84e2453c746910304de3a12138cd3b220634cc137c3fb2661071e85e8d568347068c0f5914f0571068e0b981a3225644bc0ee41a38652076c219829d0bde12dc8d981d704e2430c75f826f063e2d1c1594173a16a12d40e38173225632f20b9c4b5038e068c011913f02e5068e25a81c7194210cc7be84b5038e068c19e8349197a32ac2a485d927e2542c0958cc91476326a1a4c4331efa32f45948ccc867b10cc0d082c91e8d068e0d184b5229e071a0d1ce8d034638e410cd3cf001d068e8818e84830b00cc1948185067a42d410c819d01d6054c31380df053a0aa44f88b5b02e2068c664853b142d0d061d38d02867b06141a34219833a189c07580df05520b2448540ff81be03fa0c2c0c327ba00a40c281f70542) (ReplayFast.packedGroup 6 0x1874058c5cd0695022600285f3003e01e420f803b0166117c0588163051e55f47b791112472154c6a0835101f603ac04440b18166117c04a803b032600142f9801f00f2107c8bb917913b603ac12d8f6f0c3a0a3c34c84b3115e02c4012d17f004902c60b8878326e602c2059c0050be6007c03c841f0442001400f823701d617cc03c813f1a8208ec3df80b3080e0d3a11dc5f314da04fc1de809500f2107c252807322ee0d4430e85610b161a844cf42378be601e420f9179044313241a6419f8a021aba058c19f13de02c452f41ff85aa4eb20fcc95d1d8107be2f992891f76186c7e7825d2941007e01d801f02c30b540b041ed8be618fc30e87910f16173418a8c9c82f707e420f417194c20b9457a416d812a00ec0c9845f14c205b40b890591c4503ee518888d246d007e002800b2772007a031c3f92971007e002803b00c6007c0af813f012a064c2f983d7077a0d34468841f098a267a059c5f3083e1efc1a884cb0113524c1a7401f801617cc38c93650c3a0a2c1a5834d214a00bc04485cd0c7e19041a8801f0db1022685280950326531c9ff80730112132400f841e811323449ff841f09460d442d183ed2372162c01386a301660ba46258dc280c7001400593b9000a17cc005803b012a064c031815f011204fc1eb83bd01f6107c0bd8f410f7e48e40e0cff50c3905ee25285f301161874263834c8117022c518413f80162014386854701b102260af8095032617cc005928929f60fec98f92692b3e08e42d183d7077a03ec20f87bf011244d4251805b22ba3d2c51440fb90ae0cf44344063800a002c04a806327ba17cc9b2828b00161c6430e93ff14622234852874681b3136c26f8a3708a2118a045c74706a20b9c7d640638be64d94145800b0e32187492594fb07f64c7c2d292690472168c2c5866f248211f4ad291ec8077022c01d8062816b01146674063808a45fc667403b800a00ec0458045016a018c06c911125ca0a3407d93dd202a0f5c1de845f04c63bc474881ef16c903ee0228ecd217a3baa06cc0450501018e8ec803b811600ec7b3813e8077022c01d804500c60204045809b808a34fa01dc03b011604e402280811a7d00ee0458005008a026c01d853b2a163d9c6a4403b9ece022c04d8045012a352406c81550075026e022817a8117070407d80050be601f420f84a709261e640f680050116026c6738949239d026e28f81710135022e0029179222204841468b0301163a920e0c0050be601f420f849301f607040f6c14120b1070600287990be601f420f84a70381026e218809b09e20a6c39391ec838307b40e090b519cd07068dd92d718fd03ee00285f300fa107c07d80eb038107f689d94508383129c0e040fb800a17cc005807d083e129c249879903fa4b9405a8eb9044203ea0fec3cb03db07b47b38d6283db117c002800b160604dc1388338827f011409f41af81be06ba0f4c3fb21f1079609d81231c5106be22f89f682c305849d6411d832606ac48340d9808a04746b840b181b206bc05840f18a7603c20d9c045245906ae0b681711c61068e09b81231a2d05ee7b382c482330f5c14c93070e6e1504971850d0a16115430190d081f742f477c40b193fa2b040d58a62815b421c1f4832680eb117c03a405187fe26aa01dc3fb29f6014445b91c503fd001600281a30076011404b90b5199d025e02291d92392383201dc097007600140d180df01d602b417b853b2b5a0d1c250853b1f96007c34785f900ca054c1569087064e473434e887508a62c2c5ed858d020a07941b88537143628345258a4d03da3a3a056c0970076068c00f8005068e1a3c0a980ad016214ec14440b19c8e05ea056c15301d612849a3817b0a76421c193925b0e221a743658f9b146a141c11b8406812f00ec1a3803b0346025c002809502a602b405883f901f64394028817f29ae07fa058d28700ee0bea056c0ad04c604e458191cf199102b61a281a3000a4d1c07993471f8603ac19d4097a2fe068201dc005034600ec9ee9179222247640ae9467012e14ec80a8105269e0ef414985370d7a011c5b64097800a068c01d92e523b2472470390bd1c0100ee0d18005054200ec00f868f0bf217a425082750052019406f91c9048a054c9a282730366090c925823323ce025c7ad9275256205ac288829b0b2211a4a278119092223bc1d880ad01621ae478182550d161c1ca4785e0836715b4a7f88110c2500ee13080df217a08cc925824329fe00ea0d1c0051ece06640d18c7b23764ee469c41a39ece00140d181990a76011469f81991e8234ec06f94ff020a57749348d3283473d9c69c851f033242f41208e1a830b4724124413fa2fe321208ed0bd1aa903e685a82aa814f022c12340059ece01140028ef51dc634fc022917f199e45e4295927728ee383437c81b2800b3d9c07c8005216a331c13e93dd1dbe4b9406f8ec5217a3b74a7f81b6800b04fc2958f6701f2117c93b80051c160a848bc93c128ee054477490150175001629581a3030a037c09d93c128ee411c25e80bf04c21bbc37c80a7000a124c15d8ebf02a2311408e89f7118a0c7c9fb827324c9068e93b852b27ba4b940d1905b04d1068e8bc812124f6098c0a88e091c0207446fa413f9ece03e48bf813b08be33340d0852b24ee4f0425e825f082207a207ccd3701be)) (q (ReplayFast.packedGroup 6 0x2ed2008c089001617cc07880130022018c9ee9153216a335a008c01101e20acc00980110112002c2f993d911c23dbc1488089001617cc008801327b2238430e8d4101e2006c91b82e705b2096417e8ede803702242f980110016004c9ec88e11ede18741be8d4101e2006a009c00501f20222008c0f10112002c2f9800501f2004c0088063198e4a1c03b401ba2421b9c787401181120d2c0788095000a022407c80130022350402e801b115e117c2f984070d3e05b47b7839b07da032c0b3807d083e043c33482fc8197032c03e841f0d3201cc17e807d1f2e19a408a81c882db17cc04a8fbb0b0619ec34c82850db6059c57b825d1f8e08ba00dc08901e2117c04a800501f2004c00887050be60a2c7b780fb040e4a2438a857b10161a0c08c8185069605b41f5801b0836116a0c2c5f30c7e22a49fa416d81120a2c7b785f3012a107c1a8845907da1cd4039816d071204840408d3682db21bc44f91ec8023078c2f992390c3a0a2c2bf85830af6083410581fb04063dfc023834b0022101a023c07d02ce085457b886510ba214c430885109d61d8cac44011883e004425886eb0dca059c57b825d13da07e2009c089001617cc9ee93d9002603ec7b7828b09fe3a4ca4e923680270224002800b0be64f649ee8047247218741458a31111a0c04009807d0362059c57b816d07a63f1a07cd01900150046944841f00220e6c1f680270d5206ea078c0050112491c0054089811200145e4808900a2001480c80b901f203c475e8185216a068a078c0f101f20224028800502ae45e480c80b9216a33c465488c319d9068e6788ad319d903c607c800500a23f840d180090112001480c80b9020a03c407087e728163bba0d1c00500a2554405c8ccc830b45e409080052aa20d5a07cc0b91dc2032606480898172022407c416d9e6242f478740b9812e001480c80b9096a117c0b687212b52271a0b6c051012e00140ab809104e602e40b69019020a1bcc29481a3088e0fe45e483050ae606120d1cfc3030b527c30940bb805245e40f481c324d102e60b6809700a2001480c80b92502117c3908943052602ec59540b9800a40640ab809104e6041405c9247061502e60648edf0caa02e20b9c0ef039105b6002805102da025a0b8d48b0a32107a0b6c02d0606117c80c905b0e4202ec4e3413f98aa091a028d0b500a104a633790e6823b0fe42d2859d0bc63d8c2ef40b78de640ba028c0b7199a42a402840b7816e0142078cecb217a3ba205bc097215203240e78005016e150c7658ee1085a00f41f3808308d242bc1328e0a816f02dc77490bd02e503269238004816f00141b08ee880a334f463d80970192117c0288d3b1a6e17b42b68c49016e06dc69c40c9800a491c04bd0b502520012044c00f000b00140228e550112025c078800527ba3942044c089012f00140644089811201e404b800522f2048408e85f3069a107c2888493097a393208ec089023a025c07893d9222209cc8bc8121000a394c724856d0bda07448718e391c9e416c80a80bb0c2503063f489be8113022404b800501820d342888e4d243237a43cc8e4f0aa6438c0fe882c81130224060411d812e0014726411980fa066c3e340b78de619543064097a16a025c9dc8118812f42d404b8119000a02dc9728caa823300140118204812f011400280971ca903c600281ac81b301f4253841e812f025c72c80c1800a346a05bc0050611025e00284a700fa107c2f98d1b011300140e3403b8be601e420f8e4313b6154c74987790c3900962f98f6f070e187200fc5f301f6248c4704005808a00ec00f8005199e497470640058112009401d8005012e27d40b140978112007c04b408980760094090801f010206ca012c01f00760114012917901d602240f281ae8113011400f8005004a00ec05b917901be03ac04a8089023902de0228184804b001400f803b004a02dc0ff80898942022407840b78076007c04a8193008a06ac0d1891e81131c342a384db01b24822012c04501820b1200fc0050be6007c03c841f251200ec04a8025094215bc22f808902c60a3cabe8f6f222248e434d80eb023202dc16b82e105c60dfc0b882a523d9046691c91111ede17cc03c841f251235040b8863f033e00b440587a4811300142f9801f00f2107c01284a108be15bc3e69289007602548bc80eb0112046409f816d10e21a4c16b871f051e09ba0b6c5f300f215bc3e6841f094202540b881ef1ede0a3c12e83bd133d04fe005813f0233002c2f9957d25c6150439b91e1023217443c94089a2f203ac8bb85f300f2107c250845f0f9a02246a0816d02e218fc0cf8f6f051e09741de8fb51451067e34d85610b1505c627b819e82db002c09fd17922ee03ac2f992390c3a0a3c8ae8119077a28a2044c00b22f217ccabe92e30a821cdc08c84070c7e07b43c985a30e121b4416b8366804b00142f9801f00f2107c01d8089004a02cc0b1828f2afa3dbc2a983510b9a0d3a059c5f300f2088420f4025803e0014005808927ba03ac2f98079083e02cc22f80250aa60d44031834f0ba21eb43574025800a007c044800b27ba03ac059957d027e0014005808927ba00ec012413f800a007c044800b27ba03ac05985f300f2107c249816c816717cc0058079083e128c09f835100c611ec05987bf09961e6c1a740b38be6) (q (ReplayFast.packedGroup 6 0x4f746de409b8c9e08e40824099a5da026408280050a8e36eca2681311b2502660028dbb0e5210bc28e8099263e53ec10c859108d2026c9f185e90c65026e0028d931b7646c46c04099800a36ec28e8729085e36d4236809b0132360424f84ec813700146dd8db508da1ca43a68627254e46dc5c24099800a476467b84a71b761474394874d0c4e0264131814301361d2488f82e905b2047c98980ed21d1026e04d8549029e2ac204dc0051b7636d42368d9307ae037c1de8a2f2a362da204cc005094e36d423687290e9a189c0aa944b0e4a471c0678bb91556152409b8d92812f11142a393dd26aa236401580290c4e4bb45c58105205a403c04b8e511dce41bc14f8ec91c124c7cac993e2812f1af45cf87291c9e34e474591c9026e4ab47038159153d0256663827d088e09f41fd80951c9a3b1404b84490a8241bc76e4097800a09f41fd8ec5085636e49ee86270b26403c76f829b020a193c9944095800a36e413e93dd0c4e164c80785ad1d8a3f9c80c916d020a4a9c76e8133177502261fc8f06810b12ac371841e80fb04bc2604077829649c4419407384fe0a82035c0051bc5001e074800704f90176075812a800f001c01a805d00e627d40354073835a0174075806b01be04ec22f89f723920544122406b835a46b40cc405d806a017403d828100ca066413a806b005203d48bc883b044e09843e08495226101ae75f81a100ee00041ad405d9ece06b2003c27d006a001c89795610331001e01a805d011e01ac003800f27220afa035c35904f9017675f800f00ba09b4133819725560b148328c470491017675f805d00d63afc0cc90652a560912035c1dd03b6419409f4063809e49f492287d71c862284143405d9d7e0174955827c80bb09ec82781dc80a3048c0b789ee808f05448bc403ba7ba023c01d834c808b4c34adb4013801617cc009403d833e48e2009c0790026406420f804706960d442e88d4080730a340cd40258ad604747e1401f81764b92008c1390f91001685a801f00ba44bc00280970022011401e803922f20484012800513ea5544008804500c601ca01ec0bb1a7d00e625a809700220014022803c803f007c01c8011008a333c0288e59000a025c9e780510a92550c0a7921f27ae48fc34e84630cfa114c27a816b0106479c6334051800a407c00880451a5e01446a4806b000a407c0088097279e152406b82de80a3001480f8097279e014201cc011008a3b8c01c8005004a025c03e854905a6396203ec5490e320a2caa5815b214e52ac91f866080730094047803880a3009400293f105bd00960288011000a011406480b91e720094014955118ee38dc62a8ebc80e700440228efd2bb63852031cc551c19017600880b4807b355485e8d710a8600440228d69007a10b400292b108d242bc68b8059241d00e6008809a804b42d4677401f808a3b8c008c0890be6001404a801100f2107c1a680130c3a00e40234013801655849239019179201e42f98699115e0e040bd8fe102965544006801f022e00941d98012808f002c2f98079083e2f2480c83512ac2491c1a6834b011e4a2491c861d22ba15842e6858b27fe23844ed866f0ce201cc1c080bb0d3e3f840a59091001a045c1d981bd02ea0c741794039801617cc2a1854d2a1e172c1a8401f88fe097200dc69d171d004e3f891ec8023022400580051792022400d8011069617cc2e885d725d222a4572861c802302241a58013003e0014044801b0022025401c834d038a025400280890022004c00d801f0072048400593dd0be6018c0238f6f04e6021417840478b9a0d44454841f246e0b0a01cc5f3096a117c01c847f29b20c0403e8859059623344638763119500e6437800b27ba17cc01292390c3a15fc2be85cd0c8222a4148811b0549009691b88470195007e04485f3012a0974044800b0be6006c00f80111ede09cc00980630dce44848628d56803f006c04480b125d1006e04485f3002212d40098d410072007c30e801b246e0b641738f6f115216ac27f828b04b200943778273069a1444534835d000a02a410d401b811200440098d41007217cc25a801f0c3a1bbc7b78e9309fe0df48f69305012a0a941458fdd004a09cc002834d0a2229a41ae84b508be107c05482cb114a006a00fc5f311c2007c518888d01f6078c18092390416080c02340398112004c6a0800b0be64f6402e80391ede187413992371dca026201cc05d000a022400593d90026350400884b508be17cc944803924721bbc36d9237108e11fc34d82e905c20b644548ee501de168c0cf8683040e0724090895f021d00e602e808900164f640098d41002212d430d90910072186c2f989df29b24ffc180932303c60a2c023405d811217cc04a825d00260044044800b0be6017498291ed27b2350404a82a51dca0bf4373912f1af1017602e80890be6002c31f930523da00149ec8011096a4a2404a861b033e081c405811901f2059c12e80f081f3017404480130be6001404a8705022a01cc07c4115811217cc005928900ba18fc0cf861b27b2081c4058705261a1bbc98291ed0026350400884b508be02540908385054a0ba416c8ee501de043e1088f7508aa1abc28884c281f317cc00593d9260a47b4078cfdb054a032e17482d902e5017604485f3012a004c6a0825d0205006e5b38bb70ebe) (ReplayFast.packedGroup 6 0x48c4204874a8067004c01985f32ac24bd49de815100123e0401c809280ab0fdc27e8448807300e400993bd00123e0401992f502a2227c00993bd001217cc2bc82ef05c6015400993bd0012027c006828f0892189427e871529e2458202ac0130be64ef4004857905b6027cab0828f011e18547d1901511b60e2a01cc0330be6001a019c09900f200cc2b7803904c50146942861c808b013c10b403b8af2012c0ca8fb68073558414784490c421c3c2a9403380f2107c131801325ea4ef40a8800909662ddc04f4013818617cc01c80330d120364009803b02863ae49e0819e807700ec06185f30066036434481312782071a01dc0c30be600cc344801300f2107c25784b101b24a2401d813f01ae05cc0a3804500f900ce01c80c300f217cc01d8033017e01443478bc900de015409f8c551bd101be0c881432396067a02ac03b0186014403c85f30d1e04e402a81b71fd6065a02ac1bb018600e401980bf00a22f2403c85f30d1e058c8bb8c4f0335014601c803b00de0674059805122ee457405c819d0326026c09c82bd14ba038c968805481c70674075405180de067405981930072030c2f9803b1ede56dc07180eb01ca03fc0c881c31d72037402840b38072030c059816281cb06c4078810102f501be01c80c3002637a40a187a1025500e606185f3051e558453692390dde03a403780e901860a3c7b792390e2a17cc5368079083e00cc05f803901ca16142b0863f09ee1122072c1b324ee03ba01cc0e90072030c1478f6f247217cc5368079083e124c0c289db0b9a0d3c288927901c903a6061828f24721c547b7956100f217cc20f92890d12069c89b8561030900e6061828f1ede48e437785f314da558403c841f09264a2401d9177005a4bf4405803902421e94074806f80de04fa074c4c101cb048c14f81da818700cc0ad403b8066056c01980bf22f20484888828f051a01e42f98237069a107c28884930186004c2a9803b0222038c0f3826301ca25fc4c0833f0982071a072c2bd056e03e2071c5f3051e0a34a90915d0c39030e11b8033017e1e645e4883a807708dc972803a817f002c0ac40b983620a7c078409b9d720a7c0e1407d8292045203bd0310a221122037cde9093601f46f440338066023c0cd403380ee00cc12681c6806701bc0b680332222472c0e2407780de098c0b68139006644448e781c480df558403b4033851e0a34037819b04c600cc0e295512a5606ea019c28d033601bc1478ba704c6067403f803301c2051c05f407784c602f40dd8fe100ee0034098823f2366071a037c06f051e0a340cd8273012e068c0eb8571174e07ca04bd3dd015101be146819b04e607140378edb034501be0e2828f01524f7c08e809700de508204bc1c502da03741de809a80df40542368130803f01bc00f807f0066071c04b81751c8e054c8e481b6812f01fc01981c70186025c037819a81370f5c488409781c64d1c0ce801f012e0fe411c83d7077a03ac5134097a3d60472037c07f0066071c2f58333020a151c04b90fb0dde0394037409785060cac037d1c90375007e888827300ae17ac04b8095003e01bc30986f904c501be8bc804702ae06ec8e4816c803f02a400f83ff0ada068a00fc09701524444139802900f2007c99884450a8215cc2b58057012a02a42b694b5021e01bc08c401f812e026c2b58057012a02a48bc8121003e00a42f580790ada15cc05c8fe1022a01bc08b40b98172438c09a40b98856438c86181aa813715ac02b8097012a02a400f802900f206742b9809b20b601bc295856d2a46052a04bc0a900ae01fc25a803301860ffc04b406f87fe094c0378f5917ae1ecc18692c2813703ec83780f0808314a49f4403f8cde272a000c46d0852144c24a90b107ca0d54276848d091e12ec000803f00820e8c36b8687060e4e5c22687b10aba199a024cf670136012475f80b9000e217c0cc40b5891225c204dc0e9006a012475f8f67057e093404d4087868200da024c04903ee02d40cc813d010e032e13d8198809302ec0ce81a10152032c02491d922f200a426a8f7b024a0cdc0f180cb1ea202a43f1832d26ce29c2024c1e5066e078c148833703c601220f2c2770331077601a80a8819702a40e580ca800b00146c741db800a36220e8c0051ba1073e0028dbe839300146d041c7800a36e20e2c0051919070e0028d82837700146c041b7800a321a0d9c00517f506c60028d7e835f00146c641ab800a362a0d1c0051b79067e0028dc6833700146d24197800a32520c8c005191d05ee0028da682eb00146454173800a32220b7c0051b4505b60028d9282cf001467b415b800a37020acc0050321052e0028dc8828700146ca413f800a366a09ac0051b9904c60028dba825700146ce4123800a376a08ec0051b69046e0028dd2823300146f24117800a367a08ac0051b21043e0028db081f700146d440f9800a36b207ac0051bcd03c60028dae81df001460040e9800a04d206bc00517f9032e06581990046035c9f78ebe81af001c05480350196066401193d3259e0912065c0a9006a27d475f80b90052003c05d91c30ffa032612287a104c102ee00380b9839602a205ad5bb0151001e00280068033033c00c9008816326ec4e28489122502a600280e8813700144128099800a002c0034097812a025c04c80050136)))) (q (q (ReplayFast.packedGroup 6 0x4c2c0024123808e1a6208fc047226902860508004809b0134002411d808e107a08dc0470cd1010e0218004804f011c013409f813e001208ccf810009045e0be8004809f013c00241158caa34ea089c01101d6036a088c9551ddd02e605c800481e3001402682251f01028e0238005138201bc051409981320012054c0a914ae296c2da8a50815302a4078408f800a17e4047410f9ede17cc1be861c8203512468d40db81c2036a07ec005008e4b3485d92450fae228409340fb9d7a051c0968e26803f001402787d7248a24f400f80d31e91007e0238f9f2a72007c07cc005287e158c047ce43011d03d624f948081db0b748ca40e7808e1d2c37188e681cb1f5c00240e397420ae206dc0e301b6280c2e08a4e81c7295c50285b714a1036e2d985bb1401033e00290650183154c224404b800a012c0c3809e8167510c00240b1800a0364a639539285d02ae00284b1015502a62d985bf14b1029e7f78794813b3f0ca8c8ea680ff3ac45d94019800a001c004807f00ba20ec8bc802902c6117c46c905b07fe2d5c0608047000a0174021807f000e4b94014818d001245e40b1905b029a028400c9015107644441c38125000a23645ab83ff08be010c04e806d0fee02c204ec0ed06360c5c15a82fd1e6e49dc71a405d8022038402e4085808e21041c6869901ad0176003805c80ff001c004816080eb029c0024035800a12b4047818b2a5e143c0428541238e50e2004c009002f56140024009800a001c01a927f0166005c03a8008808355c494e8d3c802f07840024009808e0014071818b095a010404e80cf023e54a4054807f006a02cc93f87991faa036c00380eb08be05a419b836506de0dac06e8b070db20394203818d282e46ac8048009002e0bd499d812901ce284c5048a15141e490a073d5a302f10396075801101c2282a04ec047000a038c256818b01390106002804701c612b40c58041013b1b642874041800a00d4059927f002202740038469019e54a407281511a4e010469040e5800a038c0c584ad023e0a8c05240e3800a062c05140dd9ca609fc68d40b3808e001425680db031614ec99c868f2a5e40a436c85f9273202cc0714035800a1e6401a40a986e644ca04bd417000901ee376810480d7057c843404780f6001200fc7bf0c39004e1fd8010800b03e4073800702da472c00880a901ce44bc0b38013202a039c003801f000a037487f816f0a56130a002c0dd012e472403586f32b52001402380e480d701ac06f80f4812f0724379816e803f025c00f845f0022039c00380eb143203ec073c0e701fa059c07c801f08be04c48718513092a004c09d80dd002203849c984bb092204040b680a920324f7c08d410181521bcc3b192df03a1039e07c80e721c604c2073c0a90276037400880e101ce40640b640e781ce068a07ed12f01f3007c0e340e7a816041206ec121028a45e40b3401f803e02a4923816c803f12d405480dd02b63d9c0b38013003e073a06ec1010022037407c8f6702ce03f405481310a3e41bc70d811d08d2124407381050d7a068c1fc90e481cf02a42a380e681fb03f414f81ba820303e40548f6702ce47649ee90a501fa0a7c0d780df000903f68e481aa81bf037ca7f40fb800e05b207cd3b9015103c652785b914a503be4f6878906010046008808300c209fc66640e985b60c442f240bd83520cd2055c5f7011d00de1d387b5006d00460088c7a811f01ec20f4061838a018404787992b09023e0478cc7199202f40478cc700c207145ec8bdd02ee1f5c0008cc2813702940c483ad0145023e03081c5034242945aa94151956023c1eb83bd0156026c51640ab838a50546558ccf020a01ec66480af0e5203ac06f8a2e811f004463d81a1038a5054655813716aa333c082950b02aa03ac29d8b8b01be27ec664406180c2331c0d08c9b248e02aa030c1a100c232ac80c8105000e332428b8c9b093600440ec8c7a80c300448d68c7a802307140088ccd0066023c6638c551936419403080bd99564f04664408f802233340e2808f197a00cc19b91a1017a326a008c1a1038a03a4077809f038a098c0b585ff002210dc66380fd193641940538cab0faa3322008c1c504c640ac8d08c9b002203f2077c1c5009e330c01880e904c6112428890b12a4a332429d8cc681d3416c65e81c501d20024a308f8081d3023463b815d02a232ac66392771935039e19581a481cb02040b340079792001c05440e389423f2c843844f2399026e07380a5075e4ce2003cbc924fa038c00380e91f4e0394071818d219a026a074c0e31ffa001a072c0e524fa06348069359280a060c55480e3054d039690685450306143439d80e326665012071cbc90395035e349871a80e701cc0cc40c9898a469408940c3805a01ec0b2400f841201240078256810b01ec20c863b010a143a04cc09924023dba05fcf8b214502e6176804b0af102ce0aa80a4814f062c51690850452028a04ec4ad031623aa04dc745031e102204cd2090f3d01f6047807d001600cc04d8099058237a4a9581ea813300cc03e801301324cbc064409ba39200cc03e80a68127015c075407d8132004c0198337234101e6720809d127a15e4083822b004d01be1da8300806700cc13187050bee0a3c3104033859e00ca028c5f30f3e02841a887bf00a100ce01982628073) (ReplayFast.packedGroup 6 0x5040198d3a804b006c0118021009e00340a6812701ca015c0038159248e00bc9ef9019088e112407c825b00c601a4288802502621bbc30a8af31dce384476f402f8042013c0ac8007003600bc01e8ef11dde3b9c31a8e08807b0224006402f804616c401e80a1005d00f62d88021009e0564003801b0046044411e82d11d2218d46fa402f804616c4079805704b60034923802101ca045c0278159000e006c0938adb005e00f435c85c70b220fdc23e866f0cf21b2c36892310a9a0f3c3c8403d801a03e4579402f801a491c2d8801b00ae008c12d80f30042013c0ac8063024e04c42d895930dba1124579878301ad006e01081270536008c027800d0fce006c07283f71142055c01e805700aa034c23e812904b600bc579403d9d1a434c777402f801a0084027801b07ee015c3f3805501ca034c23e866f0b12008c45081570252096c06d401b80ae008c010804f001a1f9c12d8055024e039409f80650b4618e401e801b052a0a441a6802f244e047c04c810f070635042a98175037a0c72017c03d0046008400d8295069a003402785a300ae1f9c02a814d01ca162c30d8695004a014c0178be902f500960069019037e04f200dc021024e18e42d18023027e0034032844902621444249802500360174913811f0dde00fa02ec01b004a00cc01081270c720034098849308921444011805d056e3a2200dc025006600840938639001a04c422485a300ae008c02787e704b60154072801b0b164f1c351869500ba276c0ac810b01c203ac4ff80ff1ca101760118021009e00343f385a30b161a5401e80250c360a3c093863900aa0534072924727c642940828a9101dd006e02e8021009e003401281270c7204c401185a300ae1f9c12d813f00ca489c08f86ef003602148ba8ae8810b00840938639001a04c424992e1089101760128021024e18e400681310926112428885a3009e1f9c011813f00ca15ac913811f0dde00fc2b884bb1dbd00fe25d8e88804b0084027800d0fce008c02b805d004a00fa02ec023001a008401e8293009e1f9c07981270c7204c424980a907d618f402b8055029a039404280e101d60172042c00d0892013c0ac85490a9a04940df80bd017e04140428bb1175d0176079805704b629545008a4905a2044427490f0807b00840938639001a015c02787e700aa008c072803d01e602ac22480910262048408581b90992017405f8e5701c2027451f403d807a187a055c0210046013c00687e701e624044b680f300ae096c7778e8f02222b2a054c447001902867e1803f843e3a3a011c02308920032011c00d004600849ef80fd009e053409380e5014200fc29d9247019202a400f80ab27a6051c197804502fe031200fd3df01ca08d400f40a9801a008c01093df007e491c2f98be902f10286006802300424f7c0348547007d01a63698d4105b604ea01fc14900d2014a011c021009e003401187e70111008e0118021009e003409380e500aa063c31c844907ee034c23e803f001a015c010805500d203ac05040698042013c034800c81430084072800d009e0fdc069805508fa19bc889814d014201949fc80ed01c2064444990a50d9602a47288f671a7506465218a41147e16cc76f8e5127823b9a0c7c00d0042008c02a804f0892063c034c1590a9204947238068831f008c010813102f2129c0294179801a00842248055009e053407280ed00a642940ad810507b2063a02ac055029f03945bb813080ab049c072804f0c7201520a4c00700a5051e006854709a604141eb80ee827b03bc082406980d234dc9088e0480d3086c02ed0e3188e381a029c05708be01a2011c021001a039402288a1026254f40628448804347ac0118021001a3b1c9dc8ec4804700849c98ec5001a008c9238e4880474e4c0108ec5053e3d9c7008d33112643b4ad58e85049a0464a308eca804300840118021096a015c029805d1d8d014e25a800d211600647274021800e00848f58ec68043014c095800d000e0084607812fa0320412029d393225e34ca011d3c11c92305460880008043086c09781471c02381c0198429092a43c4705400d8042003405d402180ae0124011400d83ba01f40cc800d24220912006c1dd00160084093801703ba01f40cc800b00ca3d9c0d68149027a0eb400681788043129c00881dd00160a04119908b035a001c0a4813d029e098488f802122ce041439480110466422c0d6800704c2100c029418f8da603ba0c6c419252211240ad861c8317055c0c341898a8e47e43869506808f011c4e040059716001201dc03b000901e6002804700f100e601c8004808b011400240bd808e02f204dc09b00090226044800480df011c03741878af20012064c0470191030e0618004830b011c40e4051800a011c028413382660012031c063000905c602381708307011c347417daa6200120bdc24b000905e6107800482ef011c11140af808e02ba0bad5c3000905ce49e800482df0804002416d93f200120b4d3e50009059e02387c682cb011c11641618f4e00120adc0470f7d034602380d082b343bc00241578f3e00120a9d52f00090536a1480048297011c3bf4149a34e00120a1cf07000904fea188004827b1bc4002413ba4e6001209ccf13000904d602386d88263011c969412da01e0012095d0650009049e9228004824b)) (q (ReplayFast.packedGroup 6 0x457430b803f02c2015a00bc0450e1a01f400580070a7a4d8400b815e808b3afc03e800b001e0114003818307ae0b342fa80cb0286259430b80f6808b3afc03e801d002b2e84158400f801a4294032804507f2491c00784490a7604cc023871309a6131c267815b02ce18642f080f1031600548c1916105d600ea023c065008a14ec92383d7000a040a022c157251605ba007c6b5001e011403283f902de011a022c00f0016012c1f580448097002c023cafd0b5e013408c4041a1be0ac2007c5cd0d6a164433f85f50b3616640c1912500821f04023800f25de0872023c5f503061ad433f801d0083063408e4027a772009c72740298232027c014808d1ef601e40318157021605ca018c0090046011c7d786cb0da60c6418a939d0d2a4dbc16c80ed278a0a5c05281df04263af47608fc316622c543aa8b2e805b05841ec4027a48e000e00380032032028c00d8043004a027c0ac803302d600c40208027005a0734025810511aa38b2025c5132ba6486470c402d812a3cd2013c0030036001c0218159004a406405180330062010404f816b004e02547978e2922d235a2013c0030036001c0218159004a406405180330062010404f816b020a14a4013802d00b20bfc8b290f51a2100b68718bf0804f14a490c814521c6381a001c003005a001c0138d67003635bc021851302b240c468a40418086027c0a6806d005201c404640318be6023c749402d805a006c018801b0086027c0b58159000e43d47034031805a0104021809f02b205ac02595d3204e00c2025d0e3005901062ff800280630bfc1658013289900b600d85ff00860564016800905f100b62ff80231a6d009e00480828047000c0ee40218126417a001c0030036004603084468007000c008801b008600a404f8f7b23860212008c003002200c400c801b0045004600180110082013c00c84470cbe02cc08c809f1c8e3e5482d802d02c6012c0858107023a009cac985fb03f6008423e866f0e46024c070891501aa2462027c04100060064061845f0126197ca7b40419c8e00b4001804300da027c020801900f101067ca802d0086027c031806d029a00cc723905b000600440209015089206540858107026a009c08d816503f600bc3e787bb06361e3457986ef009e397473892631ced013e4048f0b20de3caa020d05b1c8e013c0b14031852601aa011c0430052027c0a6808d1ef6018ca23400380064f7c00d8032800700440208003000e3b74011849b016e04ba011c12b000e381a001c0110012008c214846d07ce000c01891db05360462011c053004501c682081b5005d014e00d8e47008601d404f40238022010409580231bee01dc74d404180820c0a008c07100a643b48158073005a3e5400d80430022027c042c14d00c64ee40ca407380e2014c81582931ef600a400480932b71014e03880530256006475e80731c4e3cb412880f480e701c4029812b01f600641af405380a601ca034c069005d01ce021809f005201c4046807300eb06e4224407380da0a6c021809f0012058c0858107023a009c2f481d504d501c682d801b008600a404f808d18ee05740a88019046a05cc2b380d0801309cc004806b9ef6010600d80288013002413f8073120201048528105003600449238eef01be0372020c0091dc201047748007235a0372020c1f10013002402080dd000e006c69b8d390086056410d90e2808300240ce8d370036010c93b8d07012e34e408090e280130024039924701b900260208d39001201aa020cd3d00e60104480827300e20414195829f1a0d01c6270801b0e9a00440198d3b03a6045409992830d7a2ef2035d1c91a0d018e16e80cd018e034401781f502ed015e1e8832f03bd015629d800700ae1c3404380a68093002400680190092003429d8055000e024c0af80e126c202b40918063244a0cc45108a2480ab0034035805480c7128429d850700ea1c7202ac06300e2015403ac183094214ec28386e302ae1c344794071800e01c2035c063000e01ac038c15f064d01ae031806b09aa02b2035c00700d5012600393b90091018e003806300e2347493b8d0880e30c84683404980920ae2031cd0f06423512008c02b00c60184008406d80860462019c01301f900460198010805f00bc0084069849e0042031c253002101861ff8010805300a4008402b80560042021c04300210146028834c80bb1d340774057a032062202ad3b903b9013e03a80ce807f0c54074403d813605c2019c04300e100be021806c804b4f740304023a1a6006c008829b0259008602783f6803f04dca24401b805e0524017801f004a006c0118021001a049c072805700660224069847d025219f4234816b04b649540898e511de23b9c76f842f271d00ce010801b008900be00f802500360084027800d029a049c0728057277242949ef8449020a00bc1fb82312b264954058815b0cda05cc3658c4b01dd00be06988a108fa54f4098401f804a006c010804f001a053409380e527be111c2248033003e00bc85280c9094e01a49e98045028e22dc346403388924f7c09380e5009e13f4086814e805f0094011802f007a00cc74592eb1c9d00f6017802500463a249758e4c8067003422480250042006c28880e502d60114234938d021210bc72a402f801a00849ef80251ca23b9c76f90e3235a) (q (ReplayFast.packedGroup 5 0x67402180090006002c0114003800a111c22f8009002604cc000801f137602049414001800a001c0018005003600346088c151c9a041480a84471c9e004c0008e48801700940144009800a0062001c005001a000c002800d00320014006874d0181001e001800c800b006c01c800503ba00440038043029a01b49dc8449214a01bc7c282af08e9001e021814d013e01b40028023089214ec2a380330266001c820802f001600ac14a4007889201b429d854700de00cc021809f000a0024011800701b228c431f817301da159462586d301a21b9c015807f1855001e22480330a7604cc2a38043013e0014011800b052a001c015806302e5002e0028009121225ac01880b4800f1064224806d0a76151c037800500460a5c14a8155000e53140168474800f00ac0344005801a4294082801b0e9a003492380050e32009403693b9088e004c01e8051006d0016006800b033a001c00e80050a76052c0c292ed064e0054007815f016600d40be816900aa55d2002c449004e002c010819d07ae005c00386d3000a0412013c00b033a005c16e82db088e02cc0b984a70315008600e8065000e151c010878b0302039c91c816d052100860038017003a009c2a38bcd00ca05b402d811d004217dc01d402798860a4434a8b8280432f3402d958309ad0076005819d277242941eb83bd003a0084012401d888e0674059801b0051002e006800b004d005629d805f064e3fbc0a9815e8017005400b801d002a491c005854707ae1384003803c800b01744f683b7076a001439f81390be6055c0459226807b111c05180b313da04646a0907f0da5007600580150a8e041200ac00b09c201f475f801d007a152c00a403d9d7e01f4071400b8016003400bc01b0049002e224835309c201f40058007002e00f401f866b0b06019ca1186c52b0500fe005803f00822f2c03340418cf21294ab4403f979a002c3ca87910da20b5c16c805b0e96526426b403d80fa002c62193ff00ce1a54368803b85b20c548914007800e003200bc0411d7d001e224870d098e134c003803b1d8200f4923811d02ce0f5c30c8017298221c49098a6e807b01f400a403b800e131c0ab84d30e261c3401e9247023a059c1eb8619002e1ac443882db05b20294431803a807b0074003c4d30e1a001c29d818307ae0b3403e8ebf0c32032c02482c714e5005e00b8039a48e003200bc70d1ede02bc03d800f0e1a3dbc30f87130aae134c223803d017202cc0b9818705de218a007c00f088e002c022870d002e00e42a5818101ce1e2a01cc017008a1c3475f807d0016003c01c81c10c4100e62fb85f5028600e407b878d0afe) (ReplayFast.packedGroup 0 0xa02ec00280010006117c9d140038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34508 : (runProg 6 (evenMask 217) (s34508,get4 s34508 0) p34508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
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
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h72 h74 h85 h88 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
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
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s34508 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3984 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,Z4946,Z921,Z921⟩,⟨(R (R Z1865 u98 98) u108 108),Z6146,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2755,(R (R Z7334 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),Z4364,(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨Z1112,(R Z5117 u36 36),Z1112,Z1112⟩,⟨(R Z2221 u108 108),Z6726,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2944 121),Z7488,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4726,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R u27 Z1401 27),Z5431,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2420,Z6898,Z2420,Z2420⟩,⟨Z3187,Z7728,Z3187,Z3187⟩⟩,⟨⟨Z758,(R (R Z4827 u8 8) u72 72),Z758,Z758⟩,⟨Z1543,(R Z5761 u36 36),Z1543,Z1543⟩,⟨Z2582,(R (R Z7056 u24 24) u88 88),Z2582,Z2582⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4016 u8 8) u42 42) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z4994,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1959 37),(R (R Z6353 u24 24) u88 88),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7375,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4512,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1193,(R Z5155 u36 36),Z1193,Z1193⟩,⟨(R u101 Z2304 101),Z6771,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2980 121),Z7540,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z671,(R (R Z4752 u8 8) u72 72),Z671,Z671⟩,⟨(R u21 Z1455 21),(R Z5468 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2443,Z6940,Z2443,Z2443⟩,⟨Z3208,Z7806,Z3208,Z3208⟩⟩,⟨⟨Z780,(R (R Z4852 u8 8) u72 72),Z780,Z780⟩,⟨(R u27 Z1571 27),(R Z5789 u42 42),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2630,Z7079,Z2630,Z2630⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4068,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1012 u24 24),(R Z5024 u42 42),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R Z6471 u24 24) u88 88),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7407,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4588 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1344,Z5261,Z1344,Z1344⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R Z6818 u24 24) u88 88),(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨Z3074,(R (R Z7642 u24 24) u88 88),Z3074,Z3074⟩⟩,⟨⟨Z687,(R (R Z4777 u8 8) u72 72),Z687,Z687⟩,⟨Z1505,(R Z5599 u42 42),Z1505,Z1505⟩,⟨Z2469,(R (R Z6981 u24 24) u88 88),Z2469,Z2469⟩,⟨Z3257,Z7850,Z3257,Z3257⟩⟩,⟨⟨Z815,(R (R (R Z4871 u8 8) u42 42) u72 72),Z815,Z815⟩,⟨Z1629,(R Z5847 u120 120),Z1629,Z1629⟩,⟨Z2660,(R (R Z7116 u24 24) u88 88),Z2660,Z2660⟩,Z3620⟩⟩,⟨⟨⟨Z175,Z4178,Z175,Z175⟩,⟨(R u21 Z1044 21),(R Z5064 u42 42),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6590,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2884 u24 24),Z7457,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4668,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1383 91),(R Z5379 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,Z6860,Z2382,Z2382⟩,⟨(R u121 Z3138 121),(R (R Z7675 u24 24) u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4800 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1527,(R (R Z5713 u36 36) u120 120),Z1527,Z1527⟩,⟨(R u121 Z2516 121),Z7015,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3274⟩,⟨⟨(R Z878 u85 85),(R (R Z4895 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6014,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2695 u120 120),Z7162,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3992 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z4955,Z926,Z926⟩,⟨(R Z1869 u108 108),Z6262,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2768,(R (R Z7339 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z290,Z4422,Z290,Z290⟩,⟨Z1138,(R Z5128 u36 36),Z1138,Z1138⟩,⟨(R u44 Z2233 44),Z6733,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2948 57),(R (R Z7506 u24 24) u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z647,(R (R Z4736 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1421 91),Z5437,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2430 u103 103),Z6921,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3195,Z7775,Z3195,Z3195⟩⟩,⟨⟨Z764,(R (R Z4836 u8 8) u72 72),Z764,Z764⟩,⟨Z1547,(R Z5771 u36 36),Z1547,Z1547⟩,⟨(R Z2590 u98 98),Z7062,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4024 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z971 91),(R Z5003 u42 42),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1969 37),Z6370,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2807,Z7386,Z2807,Z2807⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4526,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5163 u42 42),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2313 101),Z6776,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7556,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z675,(R (R Z4757 u8 8) u72 72),Z675,Z675⟩,⟨Z1483,(R Z5475 u42 42),Z1483,Z1483⟩,⟨(R u44 Z2447 44),(R (R Z6947 u24 24) u88 88),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3219,Z7814,Z3219,Z3219⟩⟩,⟨⟨Z787,(R (R Z4858 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1585 91),(R (R Z5798 u42 42) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2642,Z7086,Z2642,Z2642⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z5030,Z1018,Z1018⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R Z6478 u24 24) u88 88),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2860,(R (R Z7425 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4608 u42 42) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1355,Z5321,Z1355,Z1355⟩,⟨Z2359,(R (R Z6824 u24 24) u88 88),Z2359,Z2359⟩,⟨Z3096,(R (R Z7656 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z691,(R (R Z4783 u8 8) u72 72),Z691,Z691⟩,⟨Z1509,(R Z5615 u36 36),Z1509,Z1509⟩,⟨Z2476,Z6990,Z2476,Z2476⟩,Z3262⟩,⟨⟨(R Z824 u72 72),(R (R Z4876 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1644,Z5851,Z1644,Z1644⟩,⟨(R (R Z2673 u36 36) u180 180),Z7124,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,Z3783⟩⟩,⟨⟨⟨Z182,Z4210,Z182,Z182⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),Z5082,(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨Z2170,Z6618,Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z7463,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4684,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1388 91),(R Z5384 u42 42),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2399,Z6870,Z2399,Z2399⟩,⟨(R u121 Z3149 121),(R (R Z7679 u24 24) u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z723 u74 74),(R (R (R Z4804 u8 8) u42 42) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1531,Z5731,Z1531,Z1531⟩,⟨Z2537,Z7025,Z2537,Z2537⟩,Z3278⟩,⟨⟨Z896,(R (R Z4901 u8 8) u72 72),Z896,Z896⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R Z6054 u24 24) u88 88),(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2700,(R (R Z7295 u24 24) u88 88),Z2700,Z2700⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4000 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,(R Z4962 u120 120),Z930,Z930⟩,⟨(R u37 Z1885 37),(R (R Z6301 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2777 u38 38) u182 182),Z7347,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4448,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5139 u42 42),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z6739,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u57 Z2955 57),(R (R Z7510 u24 24) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z654,(R (R Z4740 u8 8) u72 72),Z654,Z654⟩,⟨(R u91 Z1425 91),Z5452,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2435,Z6927,Z2435,Z2435⟩,⟨Z3200,Z7787,Z3200,Z3200⟩⟩,⟨⟨Z771,(R (R Z4842 u8 8) u72 72),Z771,Z771⟩,⟨Z1551,(R Z5776 u36 36),Z1551,Z1551⟩,⟨Z2594,Z7068,Z2594,Z2594⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4034 u8 8) u72 72) u120 120),Z88,Z88⟩,⟨(R u91 Z980 91),(R (R Z5012 u36 36) u42 42),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1973 37),(R (R Z6458 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2815,Z7390,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z450 65),(R Z4540 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5177,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),Z6785,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7565,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z679,(R (R Z4762 u8 8) u72 72),Z679,Z679⟩,⟨Z1496,Z5498,Z1496,Z1496⟩,⟨Z2451,(R (R Z6971 u24 24) u88 88),Z2451,Z2451⟩,⟨Z3239,Z7836,Z3239,Z3239⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u91 Z1592 91),(R Z5804 u42 42),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2647,Z7094,Z2647,Z2647⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1030,(R Z5043 u120 120),Z1030,Z1030⟩,⟨(R u121 Z2096 121),(R (R Z6486 u24 24) u88 88),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2865,(R (R Z7430 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u91 Z555 91),(R Z4618 u42 42),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1364 27),(R Z5354 u42 42),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2368,(R (R Z6828 u24 24) u88 88),Z2368,Z2368⟩,⟨(R Z3102 u108 108),(R (R Z7661 u24 24) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z705,(R (R (R Z4790 u8 8) u42 42) u72 72),Z705,Z705⟩,⟨Z1513,Z5661,Z1513,Z1513⟩,⟨(R Z2483 u108 108),Z7005,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3266⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4885 u8 8) u72 72) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1653 u88 88),(R Z5863 u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2681,Z7142,Z2681,Z2681⟩,Z3829⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4250,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),Z5090,(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨Z2196,Z6672,Z2196,Z2196⟩,⟨(R u121 Z2934 121),Z7475,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4700,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1392 91),(R Z5399 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2406 u175 175),Z6882,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3166,(R (R Z7683 u24 24) u88 88),Z3166,Z3166⟩⟩,⟨⟨Z733,(R (R Z4810 u8 8) u72 72),Z733,Z733⟩,⟨Z1535,Z5737,Z1535,Z1535⟩,⟨(R u34 Z2557 34),Z7029,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3282⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z4907,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R Z1812 u103 103),Z6078,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7302,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4008 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,Z4980,Z934,Z934⟩,⟨(R u101 Z1901 101),Z6316,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2788,Z7366,Z2788,Z2788⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z4468,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R Z1147 u88 88),Z5146,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z2284 37),Z6747,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2976 121),Z7531,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z666,(R (R (R Z4747 u8 8) u72 72) u120 120),Z666,Z666⟩,⟨(R u91 Z1429 91),Z5463,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2439,Z6931,Z2439,Z2439⟩,⟨Z3204,Z7793,Z3204,Z3204⟩⟩,⟨⟨Z775,(R (R Z4847 u8 8) u72 72),Z775,Z775⟩,⟨(R u27 Z1560 27),(R Z5780 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2621,Z7074,Z2621,Z2621⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4042 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,(R Z5020 u36 36),Z992,Z992⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R Z6463 u24 24) u88 88),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2845,(R (R Z7399 u24 24) u88 88),Z2845,Z2845⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z4548,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5190,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2345,Z6790,Z2345,Z2345⟩,⟨Z3052,(R (R Z7638 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4767 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1501,Z5587,Z1501,Z1501⟩,⟨Z2455,(R (R Z6977 u24 24) u88 88),Z2455,Z2455⟩,⟨Z3246,Z7840,Z3246,Z3246⟩⟩,⟨⟨Z807,(R (R (R Z4867 u8 8) u36 36) u72 72),Z807,Z807⟩,⟨Z1603,Z5822,Z1603,Z1603⟩,⟨Z2652,(R (R Z7112 u24 24) u88 88),Z2652,Z2652⟩,Z3596⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R Z4154 u42 42),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R Z1037 u88 88),Z5048,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u121 Z2109 121),Z6572,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2873,Z7438,Z2873,Z2873⟩⟩,⟨⟨Z565,Z4648,Z565,Z565⟩,⟨(R u91 Z1379 91),(R Z5375 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2377 u102 102),Z6851,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z3112 57),(R (R Z7665 u24 24) u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z712,(R (R Z4796 u8 8) u72 72),Z712,Z712⟩,⟨Z1517,Z5691,Z1517,Z1517⟩,⟨(R Z2487 u108 108),Z7010,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3270⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4889 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1657 u88 88),(R (R Z5981 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2688,Z7150,Z2688,Z2688⟩,Z3858⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4330 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1102 21),Z5099,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2214,Z6700,Z2214,Z2214⟩,⟨(R u121 Z2940 121),Z7480,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z621,(R Z4716 u120 120),Z621,Z621⟩,⟨(R u27 Z1396 27),(R Z5408 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2412,Z6892,Z2412,Z2412⟩,⟨Z3178,Z7699,Z3178,Z3178⟩⟩,⟨⟨Z753,(R (R (R Z4817 u8 8) u42 42) u72 72),Z753,Z753⟩,⟨Z1539,(R (R Z5754 u36 36) u42 42),Z1539,Z1539⟩,⟨Z2571,Z7033,Z2571,Z2571⟩,Z3293⟩,⟨⟨Z914,Z4914,Z914,Z914⟩,⟨Z1850,Z6100,Z1850,Z1850⟩,⟨(R u101 Z2738 101),Z7312,(R u101 Z2738 101),(R u101 Z2738 101)⟩,(R (R Z3976 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3986 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z922,Z4947,Z922,Z922⟩,⟨(R (R Z1866 u98 98) u108 108),Z6168,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2762,(R (R Z7335 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R Z4382 u36 36),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨Z1113,(R Z5123 u120 120),Z1113,Z1113⟩,⟨Z2222,Z6727,Z2222,Z2222⟩,⟨(R u121 Z2945 121),(R (R Z7501 u24 24) u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4730,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u27 Z1402 27),Z5432,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2421,Z6899,Z2421,Z2421⟩,⟨Z3192,Z7771,Z3192,Z3192⟩⟩,⟨⟨Z759,(R (R (R Z4828 u8 8) u36 36) u72 72),Z759,Z759⟩,⟨Z1544,(R Z5765 u36 36),Z1544,Z1544⟩,⟨Z2585,Z7057,Z2585,Z2585⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4018 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),Z4995,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1960 37),(R (R Z6354 u24 24) u88 88),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2804 u102 102),Z7383,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4514 u36 36),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1194,(R Z5158 u42 42),Z1194,Z1194⟩,⟨(R u101 Z2307 101),Z6773,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2981 121),Z7544,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4753 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1470,(R (R Z5469 u36 36) u120 120),Z1470,Z1470⟩,⟨Z2444,Z6941,Z2444,Z2444⟩,⟨Z3209,Z7807,Z3209,Z3209⟩⟩,⟨⟨Z781,(R (R (R Z4855 u8 8) u72 72) u120 120),Z781,Z781⟩,⟨(R u27 Z1572 27),(R (R Z5792 u42 42) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2632,Z7081,Z2632,Z2632⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4080,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1013,(R (R Z5025 u42 42) u120 120),Z1013,Z1013⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R Z6472 u24 24) u88 88),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7408,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4592 u42 42),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1348,(R (R Z5268 u36 36) u42 42),Z1348,Z1348⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R Z6820 u24 24) u88 88),(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨Z3089,(R (R Z7652 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4778 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1506,Z5601,Z1506,Z1506⟩,⟨Z2470,Z6983,Z2470,Z2470⟩,⟨Z3258,Z7851,Z3258,Z3258⟩⟩,⟨⟨Z816,(R (R (R (R Z4872 u8 8) u42 42) u72 72) u120 120),Z816,Z816⟩,⟨(R Z1631 u24 24),(R Z5848 u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2662,(R (R Z7117 u24 24) u88 88),Z2662,Z2662⟩,Z3718⟩⟩,⟨⟨⟨Z176,Z4180,Z176,Z176⟩,⟨(R u21 Z1046 21),Z5066,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6606,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R Z2885 u24 24),Z7458,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u44 Z583 44),Z4672,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1384 91),(R Z5381 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2388,Z6861,Z2388,Z2388⟩,⟨(R u121 Z3142 121),(R (R Z7676 u24 24) u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4801 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1528,(R Z5718 u42 42),Z1528,Z1528⟩,⟨(R u121 Z2525 121),Z7022,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3275⟩,⟨⟨Z883,(R (R (R Z4898 u8 8) u72 72) u120 120),Z883,Z883⟩,⟨Z1765,Z6016,Z1765,Z1765⟩,⟨(R Z2696 u120 120),Z7167,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3994 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,(R Z4956 u36 36),Z927,Z927⟩,⟨(R (R Z1870 u98 98) u108 108),Z6270,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2771,(R (R Z7340 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R Z294 u72 72),Z4424,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1139,(R Z5134 u120 120),Z1139,Z1139⟩,⟨(R u44 Z2242 44),Z6734,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2950 57),(R (R Z7507 u24 24) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z648,(R (R Z4737 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1422 91),Z5441,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2432 u103 103),Z6923,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3196,Z7783,Z3196,Z3196⟩⟩,⟨⟨Z765,(R (R Z4838 u8 8) u72 72),Z765,Z765⟩,⟨Z1548,(R Z5772 u36 36),Z1548,Z1548⟩,⟨(R Z2591 u98 98),Z7063,(R Z2591 u98 98),(R Z2591 u98 98)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4026 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z973 91),Z5005,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1970 37),Z6372,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2808,Z7387,Z2808,Z2808⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4532,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5171,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2316 101),(R (R Z6781 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7558,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z676 10),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1489,(R Z5479 u42 42),Z1489,Z1489⟩,⟨(R u44 Z2448 44),Z6951,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3233,Z7833,Z3233,Z3233⟩⟩,⟨⟨Z789,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),Z789,Z789⟩,⟨(R u91 Z1586 91),(R Z5799 u42 42),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2644,Z7087,Z2644,Z2644⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4108 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,Z5036,Z1019,Z1019⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R Z6482 u24 24) u88 88),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨Z2861,(R (R Z7426 u24 24) u88 88),Z2861,Z2861⟩⟩,⟨⟨(R u91 Z548 91),(R Z4610 u42 42),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1356 u74 74),Z5334,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2361,(R (R Z6825 u24 24) u88 88),Z2361,Z2361⟩,⟨(R Z3099 u108 108),(R (R Z7657 u24 24) u88 88),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z699,(R (R Z4787 u8 8) u72 72),Z699,Z699⟩,⟨Z1510,(R Z5618 u42 42),Z1510,Z1510⟩,⟨Z2477,Z7001,Z2477,Z2477⟩,Z3263⟩,⟨⟨(R Z825 u72 72),(R (R Z4877 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1645,(R Z5853 u120 120),Z1645,Z1645⟩,⟨Z2675,Z7139,Z2675,Z2675⟩,Z3786⟩⟩,⟨⟨⟨Z187,Z4226,Z187,Z187⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R Z5084 u120 120),(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R u44 Z2171 44),Z6626,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2931 121),Z7466,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4688,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1389 91),(R (R Z5386 u42 42) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,Z6874,Z2401,Z2401⟩,⟨(R u121 Z3150 121),(R (R Z7680 u24 24) u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,(R (R Z4805 u8 8) u72 72),Z724,Z724⟩,⟨Z1532,(R Z5734 u120 120),Z1532,Z1532⟩,⟨Z2541,Z7026,Z2541,Z2541⟩,Z3279⟩,⟨⟨Z898,(R (R Z4902 u8 8) u72 72),Z898,Z898⟩,⟨Z1799,(R (R Z6056 u24 24) u88 88),Z1799,Z1799⟩,⟨(R u37 Z2703 37),Z7296,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4002 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z931,Z4964,Z931,Z931⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R (R Z6302 u24 24) u88 88),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165)⟩,⟨(R (R Z2778 u38 38) u182 182),Z7349,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩⟩,⟨⟨(R Z298 u102 102),Z4452,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5141,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2276,Z6740,Z2276,Z2276⟩,⟨(R u121 Z2973 121),(R (R Z7511 u24 24) u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z656,(R (R (R Z4742 u8 8) u42 42) u72 72),Z656,Z656⟩,⟨(R u91 Z1426 91),(R Z5454 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2436 44),Z6928,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3201,Z7789,Z3201,Z3201⟩⟩,⟨⟨Z772,(R (R Z4843 u8 8) u72 72),Z772,Z772⟩,⟨Z1552,(R Z5777 u36 36),Z1552,Z1552⟩,⟨Z2600,(R (R Z7070 u24 24) u88 88),Z2600,Z2600⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z982 91),(R Z5013 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1974 37),(R (R Z6460 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2827 u183 183),Z7392,(R Z2827 u183 183),(R Z2827 u183 183)⟩⟩,⟨⟨(R Z455 u74 74),Z4542,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5179 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2325,Z6787,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7634 u24 24) u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z680,(R (R (R Z4764 u8 8) u72 72) u120 120),Z680,Z680⟩,⟨(R Z1498 u85 85),(R Z5552 u42 42),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2452 44),(R (R Z6973 u24 24) u88 88),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3240,Z7837,Z3240,Z3240⟩⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R u91 Z1596 91),(R Z5806 u42 42),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2648,(R (R Z7107 u24 24) u88 88),Z2648,Z2648⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,Z5044,Z1031,Z1031⟩,⟨(R u121 Z2100 121),(R (R Z6487 u24 24) u88 88),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2867,(R (R Z7431 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z557 91),Z4628,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1371 27),Z5357,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2371,Z6833,Z2371,Z2371⟩,⟨(R Z3103 u108 108),(R (R Z7662 u24 24) u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z706,(R (R Z4792 u8 8) u72 72),Z706,Z706⟩,⟨Z1514,(R Z5670 u36 36),Z1514,Z1514⟩,⟨(R Z2484 u108 108),Z7006,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3267⟩,⟨⟨(R Z829 u72 72),(R (R Z4886 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1654 u88 88),(R Z5869 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2682,Z7144,Z2682,Z2682⟩,Z3830⟩⟩,⟨⟨⟨Z191,Z4252,Z191,Z191⟩,⟨Z1095,Z5091,Z1095,Z1095⟩,⟨Z2207,Z6688,Z2207,Z2207⟩,⟨(R u121 Z2935 121),Z7476,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4708,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1393 91),Z5403,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2407 u175 175),Z6885,(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨Z3172,(R (R Z7684 u24 24) u88 88),Z3172,Z3172⟩⟩,⟨⟨Z739,(R (R Z4811 u8 8) u72 72),Z739,Z739⟩,⟨Z1536,(R Z5747 u120 120),Z1536,Z1536⟩,⟨(R u34 Z2560 34),Z7030,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3283⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z4908,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R Z1813 u103 103),Z6080,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u101 Z2729 101),Z7304,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z4984,Z935,Z935⟩,⟨(R u101 Z1902 101),Z6318,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2797,Z7367,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),Z4470,(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨Z1148,(R Z5151 u36 36),Z1148,Z1148⟩,⟨(R u37 Z2285 37),(R (R Z6767 u24 24) u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2977 121),Z7533,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z668,(R (R Z4749 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1430 91),(R (R Z5464 u36 36) u42 42),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2440 44),(R (R Z6934 u24 24) u88 88),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3205,Z7803,Z3205,Z3205⟩⟩,⟨⟨Z776,(R (R Z4848 u8 8) u72 72),Z776,Z776⟩,⟨(R u27 Z1564 27),(R (R Z5783 u36 36) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2623,Z7076,Z2623,Z2623⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4044 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,(R Z5021 u42 42),Z1003,Z1003⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R Z6464 u24 24) u88 88),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2847,Z7400,Z2847,Z2847⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),Z4550,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨Z1307,Z5191,Z1307,Z1307⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6791,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R u44 Z3066 44),(R (R Z7639 u24 24) u88 88),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4772 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1502,(R Z5588 u36 36),Z1502,Z1502⟩,⟨Z2463,(R (R Z6978 u24 24) u88 88),Z2463,Z2463⟩,⟨Z3247,Z7843,Z3247,Z3247⟩⟩,⟨⟨Z809,(R (R (R Z4868 u8 8) u42 42) u72 72),Z809,Z809⟩,⟨Z1606,Z5831,Z1606,Z1606⟩,⟨Z2654,(R (R Z7113 u24 24) u88 88),Z2654,Z2654⟩,Z3614⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R Z4156 u42 42),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R Z1038 u88 88),(R Z5051 u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2112,Z6580,Z2112,Z2112⟩,⟨Z2876,Z7439,Z2876,Z2876⟩⟩,⟨⟨Z570,(R Z4658 u120 120),Z570,Z570⟩,⟨(R u91 Z1380 91),(R Z5376 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2379 u102 102),Z6855,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3132 121),(R (R Z7666 u24 24) u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z713,(R (R Z4797 u8 8) u72 72),Z713,Z713⟩,⟨Z1518,(R (R Z5708 u36 36) u42 42),Z1518,Z1518⟩,⟨(R u57 Z2490 57),Z7011,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3271⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1658 u88 88),(R (R Z5982 u24 24) u88 88),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2689,Z7158,Z2689,Z2689⟩,Z3859⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4344,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1103 21),(R Z5106 u42 42),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2217 u108 108),(R (R Z6719 u24 24) u88 88),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2941 121),Z7481,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z622,(R Z4720 u120 120),Z622,Z622⟩,⟨(R u27 Z1398 27),Z5409,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,Z6893,Z2414,Z2414⟩,⟨Z3180,Z7701,Z3180,Z3180⟩⟩,⟨⟨Z754,(R (R Z4819 u8 8) u72 72),Z754,Z754⟩,⟨Z1540,(R (R (R Z5757 u36 36) u42 42) u120 120),Z1540,Z1540⟩,⟨Z2574,Z7036,Z2574,Z2574⟩,Z3294⟩,⟨⟨Z916,Z4920,Z916,Z916⟩,⟨Z1851,Z6106,Z1851,Z1851⟩,⟨(R u101 Z2740 101),Z7315,(R u101 Z2740 101),(R u101 Z2740 101)⟩,(R (R Z3978 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3988 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,(R Z4948 u120 120),Z924,Z924⟩,⟨(R Z1867 u98 98),(R (R Z6246 u24 24) u88 88),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2764,(R (R Z7337 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R Z4386 u42 42),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨Z1114,Z5125,Z1114,Z1114⟩,⟨(R u44 Z2229 44),Z6729,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2946,(R (R Z7503 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R Z644 u5 5) u141 141),(R (R Z4733 u8 8) u72 72),(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R u27 Z1403 27),(R Z5433 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,Z6917,Z2427,Z2427⟩,⟨Z3193,Z7772,Z3193,Z3193⟩⟩,⟨⟨Z760,(R (R Z4831 u8 8) u72 72),Z760,Z760⟩,⟨Z1545,(R Z5767 u36 36),Z1545,Z1545⟩,⟨(R Z2588 u98 98),Z7059,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4020 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z967 91),Z4999,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1961 37),(R (R Z6355 u24 24) u88 88),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7384,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4518 u42 42),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5159 u42 42),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2310 101),Z6774,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2982 121),Z7552,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z673,(R (R Z4755 u8 8) u72 72),Z673,Z673⟩,⟨Z1476,(R Z5470 u36 36),Z1476,Z1476⟩,⟨Z2445,Z6942,Z2445,Z2445⟩,⟨Z3210,Z7810,Z3210,Z3210⟩⟩,⟨⟨Z783,(R (R Z4856 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1580 91),(R Z5793 u42 42),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2639,(R (R Z7083 u24 24) u88 88),Z2639,Z2639⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4088 u42 42),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1014 u24 24),(R Z5026 u42 42),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z6474 u24 24) u88 88),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7410,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4596 u42 42),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1351,(R Z5282 u42 42),Z1351,Z1351⟩,⟨Z2356,(R (R Z6821 u24 24) u88 88),Z2356,Z2356⟩,⟨Z3091,(R (R Z7654 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4781 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1507,Z5606,Z1507,Z1507⟩,⟨Z2471,Z6986,Z2471,Z2471⟩,Z3259⟩,⟨⟨Z819,(R (R (R Z4873 u8 8) u42 42) u72 72),Z819,Z819⟩,⟨Z1635,(R Z5849 u120 120),Z1635,Z1635⟩,⟨Z2665,Z7119,Z2665,Z2665⟩,Z3776⟩⟩,⟨⟨⟨Z177,Z4182,Z177,Z177⟩,⟨(R u21 Z1047 21),Z5073,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6614,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2923 57),Z7460,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z596,Z4676,Z596,Z596⟩,⟨(R u91 Z1385 91),(R Z5382 u42 42),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2389,Z6862,Z2389,Z2389⟩,⟨(R u121 Z3143 121),(R (R Z7677 u24 24) u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z721,(R (R Z4802 u8 8) u72 72),Z721,Z721⟩,⟨Z1529,(R (R Z5721 u42 42) u120 120),Z1529,Z1529⟩,⟨(R u121 Z2529 121),Z7023,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3276⟩,⟨⟨Z885,(R (R (R Z4899 u8 8) u72 72) u120 120),Z885,Z885⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z6038,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨(R Z2698 u120 120),Z7169,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3996 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z4959,Z928,Z928⟩,⟨(R u37 Z1879 37),Z6276,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2774 u38 38) u182 182),(R (R Z7341 u24 24) u88 88),(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4428,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1140,Z5136,Z1140,Z1140⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R Z6736 u24 24) u88 88),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u57 Z2951 57),(R (R Z7508 u24 24) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z650,(R (R Z4738 u8 8) u72 72),Z650,Z650⟩,⟨(R u91 Z1423 91),Z5443,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2433 u103 103),Z6924,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3198,Z7785,Z3198,Z3198⟩⟩,⟨⟨Z768,(R (R (R Z4839 u8 8) u36 36) u72 72),Z768,Z768⟩,⟨Z1549,(R Z5774 u36 36),Z1549,Z1549⟩,⟨(R Z2592 u98 98),Z7064,(R Z2592 u98 98),(R Z2592 u98 98)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4028 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),Z5010,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1971 37),(R (R Z6450 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2811,Z7388,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z443 65),Z4536,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1199 u88 88),(R Z5174 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2317 101),Z6782,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7560,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z677 10),(R (R (R Z4759 u8 8) u42 42) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1494 u85 85),(R Z5495 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2449,Z6953,Z2449,Z2449⟩,⟨Z3234,Z7834,Z3234,Z3234⟩⟩,⟨⟨Z790,(R (R (R Z4861 u8 8) u36 36) u72 72),Z790,Z790⟩,⟨(R u91 Z1590 91),(R Z5800 u42 42),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2645,Z7089,Z2645,Z2645⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,(R Z5038 u120 120),Z1025,Z1025⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R Z6484 u24 24) u88 88),(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨Z2862,(R (R Z7428 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u91 Z550 91),(R Z4614 u42 42),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1357 u74 74),(R Z5348 u120 120),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2365,(R (R Z6826 u24 24) u88 88),Z2365,Z2365⟩,⟨Z3100,(R (R Z7658 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z700,(R (R Z4788 u8 8) u72 72),Z700,Z700⟩,⟨Z1511,Z5636,Z1511,Z1511⟩,⟨Z2481,Z7003,Z2481,Z2481⟩,Z3264⟩,⟨⟨Z826,(R (R (R Z4879 u8 8) u72 72) u120 120),Z826,Z826⟩,⟨Z1648,Z5854,Z1648,Z1648⟩,⟨Z2676,Z7140,Z2676,Z2676⟩,Z3787⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4242,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),Z5085,(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨(R u44 Z2175 44),Z6658,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2932 121),Z7467,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4692,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1390 91),(R Z5387 u42 42),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2403 u175 175),Z6875,(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨Z3155,(R (R Z7681 u24 24) u88 88),Z3155,Z3155⟩⟩,⟨⟨Z726,(R (R Z4807 u8 8) u72 72),Z726,Z726⟩,⟨Z1533,Z5735,Z1533,Z1533⟩,⟨(R u34 Z2553 34),Z7027,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3280⟩,⟨⟨Z901,(R (R Z4903 u8 8) u72 72),Z901,Z901⟩,⟨Z1801,Z6068,Z1801,Z1801⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7299,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4004 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z4965,Z932,Z932⟩,⟨(R u101 Z1898 101),(R (R Z6303 u24 24) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2784,Z7351,Z2784,Z2784⟩⟩,⟨⟨Z300,(R Z4456 u120 120),Z300,Z300⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5144 u120 120),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z2278 37),Z6742,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2974 121),Z7518,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z657,(R (R Z4745 u8 8) u72 72),Z657,Z657⟩,⟨(R u91 Z1427 91),Z5458,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2437,Z6929,Z2437,Z2437⟩,⟨Z3202,Z7790,Z3202,Z3202⟩⟩,⟨⟨Z773,(R (R (R Z4845 u8 8) u72 72) u120 120),Z773,Z773⟩,⟨(R u27 Z1554 27),(R Z5778 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2613,Z7071,Z2613,Z2613⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4038 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z985,(R Z5014 u36 36),Z985,Z985⟩,⟨Z2011,(R (R Z6461 u24 24) u88 88),Z2011,Z2011⟩,⟨(R Z2829 u183 183),Z7394,(R Z2829 u183 183),(R Z2829 u183 183)⟩⟩,⟨⟨(R u10 Z471 10),Z4544,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5180,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2329,Z6788,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7635 u24 24) u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z681,(R (R Z4765 u8 8) u72 72),Z681,Z681⟩,⟨(R Z1499 u85 85),(R Z5558 u42 42),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2453 44),(R (R Z6974 u24 24) u88 88),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3241,Z7838,Z3241,Z3241⟩⟩,⟨⟨Z804,(R (R (R Z4865 u8 8) u36 36) u72 72),Z804,Z804⟩,⟨(R u91 Z1597 91),(R (R Z5811 u42 42) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,(R (R Z7109 u24 24) u88 88),Z2649,Z2649⟩,Z3591⟩⟩,⟨⟨⟨Z139,Z4144,Z139,Z139⟩,⟨Z1035,Z5046,Z1035,Z1035⟩,⟨(R u121 Z2102 121),(R (R Z6490 u24 24) u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2870,(R (R Z7432 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u91 Z558 91),Z4632,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1377 27),(R Z5369 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2374,Z6835,Z2374,Z2374⟩,⟨Z3105,(R (R Z7663 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z707,(R (R Z4793 u8 8) u72 72),Z707,Z707⟩,⟨Z1515,(R Z5674 u42 42),Z1515,Z1515⟩,⟨Z2485,Z7007,Z2485,Z2485⟩,Z3268⟩,⟨⟨Z830,(R (R Z4887 u8 8) u72 72),Z830,Z830⟩,⟨Z1655,(R Z5870 u120 120),Z1655,Z1655⟩,⟨Z2683,Z7146,Z2683,Z2683⟩,Z3835⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4312,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1100 21),Z5097,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2209,Z6690,Z2209,Z2209⟩,⟨(R u121 Z2937 121),Z7478,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z618,(R Z4710 u120 120),Z618,Z618⟩,⟨Z1394,(R Z5404 u120 120),Z1394,Z1394⟩,⟨Z2409,Z6886,Z2409,Z2409⟩,⟨Z3173,(R (R Z7685 u24 24) u88 88),Z3173,Z3173⟩⟩,⟨⟨Z751,(R (R Z4812 u8 8) u72 72),Z751,Z751⟩,⟨Z1537,Z5750,Z1537,Z1537⟩,⟨Z2563,Z7031,Z2563,Z2563⟩,Z3284⟩,⟨⟨Z910,Z4910,Z910,Z910⟩,⟨(R Z1814 u103 103),Z6086,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u101 Z2732 101),(R (R Z7308 u24 24) u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z941 27),Z4988,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1903 101),Z6338,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7371,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z343,Z4472,Z343,Z343⟩,⟨(R u21 Z1164 21),(R (R Z5153 u36 36) u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2290 37),Z6768,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2978 121),Z7534,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z669,(R (R Z4750 u8 8) u72 72),Z669,Z669⟩,⟨Z1446,(R Z5466 u36 36),Z1446,Z1446⟩,⟨(R u44 Z2441 44),Z6935,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3206,Z7804,Z3206,Z3206⟩⟩,⟨⟨Z777,(R (R (R Z4849 u8 8) u36 36) u72 72),Z777,Z777⟩,⟨(R u27 Z1565 27),(R (R Z5784 u36 36) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2626,Z7077,Z2626,Z2626⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4046 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1005,(R Z5022 u42 42),Z1005,Z1005⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R Z6469 u24 24) u88 88),(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨Z2850,Z7403,Z2850,Z2850⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R Z4574 u36 36) u120 120),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u10 Z1324 10),(R Z5199 u42 42),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R Z6794 u24 24) u88 88),(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u44 Z3069 44),(R (R Z7640 u24 24) u88 88),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z685,(R (R (R Z4775 u8 8) u42 42) u72 72),Z685,Z685⟩,⟨Z1503,Z5591,Z1503,Z1503⟩,⟨Z2464,(R (R Z6979 u24 24) u88 88),Z2464,Z2464⟩,⟨Z3251,Z7845,Z3251,Z3251⟩⟩,⟨⟨Z810,(R (R (R Z4869 u8 8) u42 42) u72 72),Z810,Z810⟩,⟨Z1622,(R Z5832 u120 120),Z1622,Z1622⟩,⟨Z2656,(R (R Z7114 u24 24) u88 88),Z2656,Z2656⟩,Z3616⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R Z4174 u120 120),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R Z1040 u88 88),Z5060,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6584,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2880,Z7440,Z2880,Z2880⟩⟩,⟨⟨(R u10 Z576 10),(R Z4660 u120 120),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1381 91),(R Z5377 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2380 u102 102),Z6857,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3136 121),(R (R Z7673 u24 24) u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z717,(R (R Z4798 u8 8) u72 72),Z717,Z717⟩,⟨Z1519,(R Z5710 u36 36),Z1519,Z1519⟩,⟨(R u57 Z2499 57),Z7012,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3272⟩,⟨⟨(R u65 Z866 65),(R (R Z4891 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5983 u24 24) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2693,Z7159,Z2693,Z2693⟩,Z3860⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4348,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1104 21),Z5115,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2219 u108 108),Z6723,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2942 121),Z7482,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u141 141),Z4722,(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R u27 Z1399 27),(R Z5412 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,Z6895,Z2415,Z2415⟩,⟨Z3181,Z7703,Z3181,Z3181⟩⟩,⟨⟨Z755,(R (R (R Z4822 u8 8) u72 72) u120 120),Z755,Z755⟩,⟨Z1541,(R (R Z5758 u36 36) u42 42),Z1541,Z1541⟩,⟨Z2578,Z7053,Z2578,Z2578⟩,Z3296⟩,⟨⟨Z918,Z4930,Z918,Z918⟩,⟨Z1854,Z6110,Z1854,Z1854⟩,⟨(R Z2748 u85 85),Z7317,(R Z2748 u85 85),(R Z2748 u85 85)⟩,(R (R Z3980 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R Z3990 u8 8) u72 72),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129)⟩,⟨Z925,Z4952,Z925,Z925⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6248 u24 24) u88 88),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2766,(R (R Z7338 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R Z4408 u120 120),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134)⟩,⟨Z1115,Z5127,Z1115,Z1115⟩,⟨(R u44 Z2230 44),Z6732,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2947 57),(R (R Z7504 u24 24) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z645,(R (R Z4734 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1404 27),(R Z5434 u42 42),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2429 u103 103),(R (R Z6920 u24 24) u88 88),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3194,Z7774,Z3194,Z3194⟩⟩,⟨⟨Z761,(R (R (R Z4834 u8 8) u72 72) u120 120),Z761,Z761⟩,⟨Z1546,(R (R Z5770 u36 36) u120 120),Z1546,Z1546⟩,⟨Z2589,Z7060,Z2589,Z2589⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4022 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z970 91),(R Z5002 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1962 37),(R (R Z6356 u24 24) u88 88),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2806,Z7385,Z2806,Z2806⟩⟩,⟨⟨Z406,Z4524,Z406,Z406⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5162 u42 42),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2311 101),Z6775,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2998,Z7554,Z2998,Z2998⟩⟩,⟨⟨Z674,(R (R Z4756 u8 8) u72 72),Z674,Z674⟩,⟨Z1477,(R Z5473 u42 42),Z1477,Z1477⟩,⟨(R u44 Z2446 44),Z6945,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3211,Z7811,Z3211,Z3211⟩⟩,⟨⟨Z784,(R (R Z4857 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1584 91),(R Z5795 u42 42),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2641,Z7084,Z2641,Z2641⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1015 u24 24),(R Z5027 u42 42),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R Z6476 u24 24) u88 88),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R Z2858 u103 103),(R (R Z7423 u24 24) u88 88),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4606 u42 42) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1354 u74 74),(R Z5317 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2358,(R (R Z6823 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3093,(R (R Z7655 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4782 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1508,(R (R Z5608 u36 36) u42 42),Z1508,Z1508⟩,⟨Z2475,Z6988,Z2475,Z2475⟩,Z3260⟩,⟨⟨Z822,(R (R (R Z4874 u8 8) u42 42) u72 72),Z822,Z822⟩,⟨Z1642,Z5850,Z1642,Z1642⟩,⟨(R (R Z2671 u36 36) u180 180),Z7122,(R (R Z2671 u36 36) u180 180),(R (R Z2671 u36 36) u180 180)⟩,Z3780⟩⟩,⟨⟨⟨Z181,Z4184,Z181,Z181⟩,⟨(R u21 Z1051 21),(R Z5079 u42 42),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6616,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2929 57),Z7462,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z608,(R Z4680 u120 120),Z608,Z608⟩,⟨(R u91 Z1387 91),(R Z5383 u42 42),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,Z6869,Z2392,Z2392⟩,⟨(R u121 Z3144 121),(R (R Z7678 u24 24) u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z722 u74 74),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1530,(R Z5722 u42 42),Z1530,Z1530⟩,⟨(R u121 Z2532 121),Z7024,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3277⟩,⟨⟨Z894,(R (R (R Z4900 u8 8) u72 72) u120 120),Z894,Z894⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z6040,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨(R Z2699 u120 120),Z7171,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3998 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z4960,Z929,Z929⟩,⟨(R u37 Z1880 37),Z6284,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2776 u38 38) u182 182),(R (R Z7342 u24 24) u88 88),(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4436 u42 42),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1141,(R Z5138 u36 36),Z1141,Z1141⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z6737,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u57 Z2953 57),(R (R Z7509 u24 24) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z651,(R (R Z4739 u8 8) u72 72),Z651,Z651⟩,⟨(R u91 Z1424 91),(R Z5444 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2434 u103 103),Z6926,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3199,Z7786,Z3199,Z3199⟩⟩,⟨⟨Z770,(R (R (R Z4840 u8 8) u42 42) u72 72),Z770,Z770⟩,⟨Z1550,(R (R Z5775 u36 36) u120 120),Z1550,Z1550⟩,⟨(R Z2593 u98 98),Z7067,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3313⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4032 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u91 Z979 91),Z5011,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1972 37),(R (R Z6452 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2813,Z7389,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z447 65),(R Z4538 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5175,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),Z6784,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7563,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4761 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1495 u85 85),Z5497,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2450,Z6957,Z2450,Z2450⟩,⟨Z3236,Z7835,Z3236,Z3236⟩⟩,⟨⟨Z796,(R (R (R Z4862 u8 8) u36 36) u72 72),Z796,Z796⟩,⟨(R u91 Z1591 91),(R (R Z5803 u42 42) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2646,Z7090,Z2646,Z2646⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,Z5042,Z1029,Z1029⟩,⟨(R u121 Z2093 121),(R (R Z6485 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2864,(R (R Z7429 u24 24) u88 88),Z2864,Z2864⟩⟩,⟨⟨(R u91 Z554 91),(R Z4616 u42 42),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1358 u74 74),(R Z5353 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2367,(R (R Z6827 u24 24) u88 88),Z2367,Z2367⟩,⟨(R Z3101 u108 108),(R (R Z7659 u24 24) u88 88),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z701,(R (R (R Z4789 u8 8) u36 36) u72 72),Z701,Z701⟩,⟨Z1512,Z5656,Z1512,Z1512⟩,⟨(R Z2482 u108 108),Z7004,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3265⟩,⟨⟨(R Z827 u72 72),(R (R Z4882 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1651,(R Z5857 u120 120),Z1651,Z1651⟩,⟨Z2677,Z7141,Z2677,Z2677⟩,Z3828⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4246,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),Z5089,(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R u44 Z2177 44),Z6664,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2933 121),Z7474,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4696 u120 120),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1391 91),Z5397,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2404 u175 175),Z6881,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3158,(R (R Z7682 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z728,(R (R (R Z4809 u8 8) u72 72) u120 120),Z728,Z728⟩,⟨Z1534,Z5736,Z1534,Z1534⟩,⟨Z2554,Z7028,Z2554,Z2554⟩,Z3281⟩,⟨⟨(R (R Z904 u2 2) u146 146),Z4904,(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨Z1811,Z6070,Z1811,Z1811⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7301,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4006 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z4972,Z933,Z933⟩,⟨(R u101 Z1899 101),(R (R Z6304 u24 24) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2786,Z7362,Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z4460,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5145,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z2281 37),Z6743,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2975 121),Z7520,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z665,(R (R Z4746 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1428 91),Z5462,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2438,Z6930,Z2438,Z2438⟩,⟨Z3203,Z7791,Z3203,Z3203⟩⟩,⟨⟨Z774,(R (R Z4846 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1558 27),(R (R Z5779 u36 36) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2616,Z7073,Z2616,Z2616⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4040 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,(R Z5018 u36 36),Z989,Z989⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R Z6462 u24 24) u88 88),(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨Z2843,Z7395,Z2843,Z2843⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),Z4546,(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5187 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2332,Z6789,Z2332,Z2332⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7637 u24 24) u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4766 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1500,(R Z5568 u120 120),Z1500,Z1500⟩,⟨(R u44 Z2454 44),(R (R Z6976 u24 24) u88 88),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3245,Z7839,Z3245,Z3245⟩⟩,⟨⟨Z806,(R (R (R Z4866 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨(R u91 Z1598 91),(R Z5815 u42 42),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2651,(R (R Z7110 u24 24) u88 88),Z2651,Z2651⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,⟨(R Z1036 u88 88),(R Z5047 u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u121 Z2106 121),Z6570,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2871,(R (R Z7433 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z560,(R Z4636 u120 120),Z560,Z560⟩,⟨(R u91 Z1378 91),(R (R Z5373 u36 36) u42 42),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2376 u102 102),Z6850,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z3106 57),(R (R Z7664 u24 24) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z711,(R (R (R Z4795 u8 8) u72 72) u120 120),Z711,Z711⟩,⟨Z1516,(R Z5677 u42 42),Z1516,Z1516⟩,⟨(R Z2486 u108 108),Z7008,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3269⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4888 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1656 u88 88),(R Z5871 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2687,Z7147,Z2687,Z2687⟩,Z3841⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4324,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1101 21),(R Z5098 u120 120),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2211,Z6696,Z2211,Z2211⟩,⟨(R u121 Z2939 121),Z7479,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z619,(R Z4712 u120 120),Z619,Z619⟩,⟨(R u27 Z1395 27),Z5405,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2411,(R (R Z6889 u24 24) u88 88),Z2411,Z2411⟩,⟨Z3174,(R (R Z7686 u24 24) u88 88),Z3174,Z3174⟩⟩,⟨⟨Z752,(R (R (R Z4816 u8 8) u36 36) u72 72),Z752,Z752⟩,⟨Z1538,Z5751,Z1538,Z1538⟩,⟨Z2568,Z7032,Z2568,Z2568⟩,Z3291⟩,⟨⟨Z913,(R Z4912 u42 42),Z913,Z913⟩,⟨(R Z1817 u103 103),Z6088,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2734 101),Z7311,(R u101 Z2734 101),(R u101 Z2734 101)⟩,(R (R Z3974 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4014 u8 8) u42 42) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z945 27),Z4991,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6348,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7372,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4506,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1173 u24 24),(R Z5154 u36 36),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z2291 37),Z6770,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),Z7538,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z670,(R (R Z4751 u8 8) u72 72),Z670,Z670⟩,⟨Z1447,(R Z5467 u36 36),Z1447,Z1447⟩,⟨(R u44 Z2442 44),Z6938,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3207,Z7805,Z3207,Z3207⟩⟩,⟨⟨Z778,(R (R (R Z4850 u8 8) u42 42) u72 72),Z778,Z778⟩,⟨(R u27 Z1570 27),(R Z5787 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2627,Z7078,Z2627,Z2627⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4048 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1011 u24 24),(R Z5023 u42 42),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R Z6470 u24 24) u88 88),(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7406,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R Z4578 u36 36),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨Z1329,(R Z5248 u36 36),Z1329,Z1329⟩,⟨(R (R Z2353 u38 38) u174 174),Z6801,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u44 Z3072 44),(R (R Z7641 u24 24) u88 88),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z686,(R (R Z4776 u8 8) u72 72),Z686,Z686⟩,⟨Z1504,Z5596,Z1504,Z1504⟩,⟨Z2465,(R (R Z6980 u24 24) u88 88),Z2465,Z2465⟩,⟨Z3252,Z7848,Z3252,Z3252⟩⟩,⟨⟨Z813,(R (R (R Z4870 u8 8) u42 42) u72 72),Z813,Z813⟩,⟨(R Z1628 u24 24),(R Z5834 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2658,(R (R Z7115 u24 24) u88 88),Z2658,Z2658⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R Z4176 u120 120),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R Z1041 u88 88),Z5062,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6588,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R Z2881 u24 24),Z7453,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4662,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1382 91),(R (R Z5378 u36 36) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2381 u102 102),Z6858,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3137 121),(R (R Z7674 u24 24) u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4799 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1520,(R Z5711 u36 36),Z1520,Z1520⟩,⟨(R (R Z2511 u33 33) u177 177),Z7014,(R (R Z2511 u33 33) u177 177),(R (R Z2511 u33 33) u177 177)⟩,Z3273⟩,⟨⟨(R u65 Z872 65),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5998,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2694 u120 120),Z7160,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3861⟩⟩,⟨⟨⟨Z247,(R Z4356 u120 120),Z247,Z247⟩,⟨(R u21 Z1105 21),Z5116,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2220 u108 108),Z6725,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2943 121),Z7483,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z4724,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u27 Z1400 27),(R Z5427 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,Z6896,Z2418,Z2418⟩,⟨Z3186,Z7719,Z3186,Z3186⟩⟩,⟨⟨Z757,(R (R Z4826 u8 8) u72 72),Z757,Z757⟩,⟨Z1542,(R (R Z5760 u36 36) u42 42),Z1542,Z1542⟩,⟨Z2580,Z7054,Z2580,Z2580⟩,Z3297⟩,⟨⟨Z920,(R Z4943 u42 42),Z920,Z920⟩,⟨Z1863,(R (R Z6122 u24 24) u88 88),Z1863,Z1863⟩,⟨Z2753,(R (R Z7332 u24 24) u88 88),Z2753,Z2753⟩,(R (R Z3982 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34508 ok34508)
