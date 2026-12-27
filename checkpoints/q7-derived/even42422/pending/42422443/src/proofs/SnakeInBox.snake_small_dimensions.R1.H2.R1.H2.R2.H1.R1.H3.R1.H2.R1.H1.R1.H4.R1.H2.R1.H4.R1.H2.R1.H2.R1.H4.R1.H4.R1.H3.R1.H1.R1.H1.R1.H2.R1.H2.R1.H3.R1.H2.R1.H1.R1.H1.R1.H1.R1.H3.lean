import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s22838 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1117009265149542484) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 999897533499818004) (lf 15503515811) (lf 15503515811)) (node (lf 15906480269) (lf 7674566195271317061658) (lf 15906480269) (lf 15906480269)) (lf 16980599003)) (node (node (lf 94567463469188) (lf 102266258800686) (lf 94567463469188) (lf 94567463469188)) (node (lf 132504104607919) (lf 14899634270) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 103365904662576) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 10330428896601853558792) (lf 1080962874132037660) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526441) (lf 1062924287440945160) (lf 12953526441) (lf 12953526441)) (lf 13134604257418382426148) (lf 3293509)) (node (node (lf 8191210140627843104910) (lf 9372026958916594040896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 70922862567457) (lf 720654014295048206) (lf 70922862567457) (lf 70922862567457)) (lf 1974385) (lf 1409163))) (node (node (node (lf 729663413244969092) (lf 92369177608216) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 97318121808009) (lf 1112511164086730778) (lf 97318121808009) (lf 97318121808009)) (node (lf 1513271053890756686) (lf 7674728324857902694426) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2089087)) (node (node (lf 7600842271574514024582) (lf 125357211287616) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466531) (lf 76974940848136) (lf 1466531) (lf 1466531)) (node (lf 123159933780172) (lf 122058944790596) (lf 123159933780172) (lf 123159933780172)) (lf 3277083)) (node (node (lf 6789122479188201341064) (lf 1144052852273938460) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738222026805) (lf 84671790792716) (lf 35738222026805) (lf 35738222026805)) (lf 1612353544697692198) (lf 3473749)) (node (node (lf 10625756967207516225560) (lf 2023475) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 869299194305052832) (lf 8707745986390446866446) (lf 869299194305052832) (lf 869299194305052832)) (lf 2007267) (lf 1080947482781679640))) (node (node (node (lf 9597689991) (lf 11544018974) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511117) (lf 16577200160) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916741) (lf 90170691190816) (lf 14295916741) (lf 14295916741)) (lf 70927023611969)) (node (node (lf 46731190542357) (lf 125359358771296) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 81372987424776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9371954918371161194702) (lf 3457321)) (node (node (lf 18143888236565) (lf 1008898681950765096) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399665325) (lf 8707800028486463782924) (lf 103916399665325) (lf 103916399665325)) (lf 136354878750888) (lf 3195245)) (node (node (lf 11208532131) (lf 806229005090111500) (lf 11208532131) (lf 11208532131)) (node (lf 14362984582) (lf 8191048004439824875540) (lf 14362984582) (lf 14362984582)) (lf 7852564565) (lf 94569275416616))) (node (node (node (lf 92919001325703) (lf 123156577386536) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015240155279) (lf 999902483382517820) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761431) (lf 129753110380576) (lf 1761431) (lf 1761431)) (lf 3326211)) (node (node (lf 1237015) (lf 864777994168942620) (lf 1237015) (lf 1237015)) (node (lf 2023591) (lf 8707601867903835865096) (lf 2023591) (lf 2023591)) (lf 15101321425) (lf 3408183)) (node (node (lf 86441664369572614550798358) (lf 1117010366875762774) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 81373390077966) (lf 4228243487) (lf 4228243487)) (lf 1639378441600868452) (lf 3506553)) (node (node (lf 125906229502117) (lf 846775145766289422) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794255) (lf 96766955749396) (lf 1794255) (lf 1794255)) (lf 2040055) (lf 1116991672963498036)))) (node (node (node (node (lf 548899) (lf 1080987065200279648) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 12013699092) (lf 1384489) (lf 1384489)) (node (lf 6375989263) (lf 7674584209669826576410) (lf 6375989263) (lf 6375989263)) (lf 16846250171)) (node (node (lf 918828891447050372) (lf 105565196386356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 864788446912544936) (lf 15839158380) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1827035) (lf 114361021104176) (lf 1827035) (lf 1827035)) (lf 3178773)) (node (node (lf 10805780631) (lf 1026926274868150300) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 7674485122781442850828) (lf 1531963) (lf 1531963)) (lf 130307497681093) (lf 3195211)) (node (node (lf 18144022470681) (lf 1008922871206674504) (lf 18144022470681) (lf 18144022470681)) (node (lf 96718788228421268288241696) (lf 8191093037137563779086) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 70926083956785) (lf 14228217940))) (node (node (node (lf 13221568645) (lf 12080021532) (lf 13221568645) (lf 13221568645)) (node (lf 11342749833) (lf 16577151002) (lf 11342749833) (lf 11342749833)) (node (lf 131955422773452) (lf 882790197950447642) (lf 131955422773452) (lf 131955422773452)) (lf 140204511772862)) (node (node (lf 5570256915) (lf 139650862661696) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593337380) (lf 5903597689503081414664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 138553499222220) (lf 13154385988) (lf 138553499222220) (lf 138553499222220)) (lf 3178785)) (node (node (lf 50031738740763) (lf 954857689606422558) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860085) (lf 87970325725196) (lf 68723570860085) (lf 68723570860085)) (lf 16175128805) (lf 3490135)) (node (node (lf 123708011454617) (lf 806232303356608520) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 114358739402766) (lf 1613893) (lf 1613893)) (lf 2023651) (lf 86865915133980))) (node (node (node (lf 10134610055) (lf 117658348077086) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 882803944261713956) (lf 130304812884133) (lf 130304812884133)) (node (lf 1745045) (lf 96767761055776) (lf 1745045) (lf 1745045)) (lf 70926889525345)) (node (node (lf 10182981059645284720658) (lf 139653010145376) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1515699) (lf 6936669400828223897608) (lf 1515699) (lf 1515699)) (lf 9371954918370892693662) (lf 3195179)) (node (node (lf 33537051025429) (lf 954865387127341114) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472877) (lf 999876091680899084) (lf 139101174472877) (lf 139101174472877)) (lf 893035) (lf 3285391)) (node (node (lf 29139809902627) (lf 738667308125552652) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535120437257) (lf 6936696429023057936404) (lf 44535120437257) (lf 44535120437257)) (lf 16712114357) (lf 98967590363188))) (node (node (node (lf 92368171745412) (lf 12483657786) (lf 92368171745412) (lf 92368171745412)) (node (lf 104465417232526) (lf 936856486645727300) (lf 104465417232526) (lf 104465417232526)) (node (lf 14430150809) (lf 103365099356196) (lf 14430150809) (lf 14430150809)) (lf 3178761)) (node (node (lf 5838675991) (lf 1134999473395925020) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 96766150443016) (lf 4362543157) (lf 4362543157)) (lf 15101206689) (lf 3391803)) (node (node (lf 122606352326811) (lf 1135043457082949752) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114341567) (lf 7674539167076483022862) (lf 17114341567) (lf 17114341567)) (lf 139104127639725) (lf 3391869)) (node (node (lf 8412490009117514285188) (lf 9529876494) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794187) (lf 8191237155624174780436) (lf 1794187) (lf 1794187)) (lf 1693423836756623476) (lf 1116994971498381370)))) (node (node (node (node (lf 1204357) (lf 1144039659006836836) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145828) (lf 806234503587856410) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1827023) (lf 7231916395095520575514) (lf 1827023) (lf 1827023)) (lf 70926889492541)) (node (node (lf 1216014783430647814) (lf 105565599039546) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1080969475564863656) (lf 1466496) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967070931) (lf 11812208688) (lf 14967070931) (lf 14967070931)) (lf 3375385)) (node (node (lf 10805780629) (lf 1080987063388209180) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 639588121490604044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15906676933) (lf 3342667)) (node (node (lf 53328528793625) (lf 9298239994716249522262) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691323553) (lf 8707655914397899292686) (lf 106115691323553) (lf 106115691323553)) (lf 132507057660081) (lf 16644137080))) (node (node (node (lf 11074183301) (lf 14227767324) (lf 11074183301) (lf 11074183301)) (node (lf 6789194545579406164104) (lf 846764698862321696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5704933395) (lf 936833393478991898) (lf 5704933395) (lf 5704933395)) (lf 70927023841393)) (node (node (lf 10403111059) (lf 16912449608) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 78074452492296) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690001951) (lf 1062963869859545168) (lf 53332690001951) (lf 53332690001951)) (lf 3178789)) (node (node (lf 10404369013426501156891) (lf 1008893184392626206) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570810909) (lf 90169349013516) (lf 68723570810909) (lf 68723570810909)) (lf 16711999657) (lf 3490145)) (node (node (lf 123158188531870) (lf 999897532694511624) (lf 123158188531870) (lf 123158188531870)) (node (lf 1459221260487139394) (lf 999877191192526862) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1859763) (lf 123154631229468))) (node (node (node (lf 1368199) (lf 138549069316126) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 90168543830052) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295802005) (lf 103364830920736) (lf 14295802005) (lf 14295802005)) (lf 70926621089857)) (node (node (lf 99516071190661) (lf 138554572243056) (lf 99516071190661) (lf 99516071190661)) (node (lf 2023609) (lf 8707556831907562078216) (lf 2023609) (lf 2023609)) (lf 53332689952801) (lf 3326251)) (node (node (lf 33537319477261) (lf 1144019870012129344) (lf 33537319477261) (lf 33537319477261)) (node (lf 1135011022429913260) (lf 5682263785514463297550) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 137454793089250) (lf 3391859)) (node (node (lf 1315106069458231330) (lf 1112511163147206668) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 876623) (lf 8707583860102396117012) (lf 876623) (lf 876623)) (lf 16443547861) (lf 125355869429860))) (node (node (node (lf 1155211) (lf 14362706006) (lf 1155211) (lf 1155211)) (node (lf 62126769446959) (lf 16577495108) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711950549) (lf 114360215797796) (lf 16711950549) (lf 16711950549)) (lf 3178765)) (node (node (lf 10671546503) (lf 123156845821980) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 107761266884616) (lf 4362543129) (lf 4362543129)) (lf 15504023779) (lf 3309885)) (node (node (lf 122608365609119) (lf 8855301945472603127860) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 6051252710184853962766) (lf 12819226783) (lf 12819226783)) (lf 139104396091565) (lf 3383707)) (node (node (lf 1368103) (lf 806229005626982420) (lf 1368103) (lf 1368103)) (node (lf 1712333) (lf 114359142055956) (lf 1712333) (lf 1712333)) (lf 2040053) (lf 1080969473014235200)))) (node (node (node (node (lf 1335431) (lf 1144050654123114616) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 1112496870435356698) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192777) (lf 96767358402586) (lf 62128917192777) (lf 62128917192777)) (lf 16980549869)) (node (node (lf 783713206178758790) (lf 136351925076026) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 417827) (lf 5682227753418909384712) (lf 417827) (lf 417827)) (node (lf 16846119067) (lf 129754989428796) (lf 16846119067) (lf 16846119067)) (lf 3490073)) (node (node (lf 101715631349897) (lf 1135039055815114780) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004373065261234) (lf 7674512144379207122956) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 134706081079493) (lf 3260753)) (node (node (lf 53330676293657) (lf 9298276037806919712880) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 8707709957593427836942) (lf 106115288670369) (lf 106115288670369)) (lf 1007699) (lf 783709907374686232))) (node (node (node (lf 1006706695) (lf 16107044892) (lf 1006706695) (lf 1006706695)) (node (lf 163834346553378) (lf 1062937480976498720) (lf 163834346553378) (lf 163834346553378)) (node (lf 1744981) (lf 1062934183045595162) (lf 1744981) (lf 1744981)) (lf 70927023808609)) (node (node (lf 46730922074131) (lf 131955757547606) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702322458773) (lf 6051198663690790535176) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825364353055) (lf 14899216478) (lf 69825364353055) (lf 69825364353055)) (lf 3326245)) (node (node (lf 981871590588432522) (lf 1144008874627416104) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11658900734477227950108) (lf 96766418878476) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 16712081577) (lf 3457381)) (node (node (lf 2617548835) (lf 12013600776) (lf 2617548835) (lf 2617548835)) (node (lf 125358554259588) (lf 6051225691885624573972) (lf 125358554259588) (lf 125358554259588)) (lf 8121131093) (lf 864777999202385950))) (node (node (node (lf 1188972293469052934) (lf 98967321215016) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288719375) (lf 11811577904) (lf 3288719375) (lf 3288719375)) (node (lf 1540295949585891350) (lf 8707800039481580060704) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3195139)) (node (node (lf 954862087250813074) (lf 810742501127651352) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564839) (lf 8707583853505326350344) (lf 1564839) (lf 1564839)) (lf 1585337444088922144) (lf 3375413)) (node (node (lf 52229017165851) (lf 139649520484424) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592287) (lf 7231790287708884205582) (lf 4362592287) (lf 4362592287)) (lf 68727060930661) (lf 3408249)) (node (node (lf 99517413499043) (lf 16577036300) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695949) (lf 8191093040436098662420) (lf 1695949) (lf 1695949)) (lf 991351) (lf 139649520590974))) (node (node (node (lf 17985404941) (lf 16644407416) (lf 17985404941) (lf 17985404941)) (node (lf 1369155863667154990) (lf 13960110160) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 136354475983060) (lf 999889285820432420) (lf 136354475983060) (lf 136354475983060)) (lf 3293453)) (node (node (lf 13745439023113) (lf 837768490630152220) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 8707863076682223829000) (lf 12953526453) (lf 12953526453)) (lf 1876069) (lf 3547567)) (node (node (lf 122606218043535) (lf 9150593972437638709312) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862583857) (lf 7674566188674247294990) (lf 70922862583857) (lf 70922862583857)) (lf 8855504637150434525356) (lf 1138716)) (node (node (lf 11342766243) (lf 806234503185203220) (lf 11342766243) (lf 11342766243)) (node (lf 15906480325) (lf 129752305074196) (lf 15906480325) (lf 15906480325)) (lf 8523833403) (lf 131950724382792))))) (node (node (node (node (node (lf 286727) (lf 1144030862913814612) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 1062930883168067604) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 8191075029336124031002) (lf 1695823) (lf 1695823)) (lf 16980598971)) (node (node (lf 112159649513604) (lf 105564793733166) (lf 112159649513604) (lf 112159649513604)) (node (lf 106114751766697) (lf 16577708126) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376087635) (lf 8707746005082144538672) (lf 6376087635) (lf 6376087635)) (lf 3260687)) (node (node (lf 10330428900450345598984) (lf 105557948629020) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526425) (lf 9127854088) (lf 12953526425) (lf 12953526425)) (lf 15906676963) (lf 3342661)) (node (node (lf 8191210140627843072142) (lf 9298276011418640646208) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862534689) (lf 6493992582353198022670) (lf 70922862534689) (lf 70922862534689)) (lf 70926084186193) (lf 12080734260))) (node (node (node (lf 9463472261) (lf 10603446300) (lf 9463472261) (lf 9463472261)) (node (lf 11879653541) (lf 1062947928685772826) (lf 11879653541) (lf 11879653541)) (node (lf 1513271053890756680) (lf 8191237158922709663770) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 14093889002893577470014)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 630578723212591112) (lf 1466515) (lf 1466515)) (node (lf 138553499271380) (lf 999906878006476868) (lf 138553499271380) (lf 138553499271380)) (lf 3293467)) (node (node (lf 1269787) (lf 774711505487986718) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 6493974566855176880140) (lf 35738222026781) (lf 35738222026781)) (lf 1892579) (lf 3359063)) (node (node (lf 10625756967207516209176) (lf 806222407751811080) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 869299194036617376) (lf 107761669537806) (lf 869299194036617376) (lf 869299194036617376)) (lf 2007251) (lf 1116976279800709144))) (node (node (node (lf 10134560903) (lf 95668115193886) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 87969521131552) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916693) (lf 738678308409212960) (lf 14295916693) (lf 14295916693)) (lf 70926889590897)) (node (node (lf 46732801155093) (lf 131956428636256) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 5903651732698609958920) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8265145767599913156766) (lf 3506473)) (node (node (lf 18143888236557) (lf 837768498280611892) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021037) (lf 114358605185036) (lf 139100906021037) (lf 139100906021037)) (lf 136355549855912) (lf 3244397)) (node (node (lf 15235063971) (lf 1112473779751305228) (lf 15235063971) (lf 15235063971)) (node (lf 15436726406) (lf 8707556838504631844884) (lf 15436726406) (lf 15436726406)) (lf 7852564533) (lf 864783496760524840))) (node (node (node (lf 92919001325701) (lf 131952670539816) (lf 92919001325701) (lf 92919001325701)) (node (lf 855780697969049742) (lf 1062952878165819452) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967038163) (lf 1062937481580478496) (lf 14967038163) (lf 14967038163)) (lf 3416479)) (node (node (lf 1677910035) (lf 963857187447488540) (lf 1677910035) (lf 1677910035)) (node (lf 2023575) (lf 90169080578056) (lf 2023575) (lf 2023575)) (lf 15101321377) (lf 3424567)) (node (node (lf 88521357615255) (lf 1117018063457157220) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575611) (lf 666610818766503950) (lf 12953575611) (lf 12953575611)) (lf 139104396091627) (lf 3187075)) (node (node (lf 125906229436549) (lf 936847138313863182) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925327) (lf 8707709960891962720276) (lf 1925327) (lf 1925327)) (lf 2089207) (lf 1144013270727770164)))) (node (node (node (node (lf 1161964990027153414) (lf 1117015862219309152) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 22542605918217) (lf 806232304564568090) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712335) (lf 8191093043734633545754) (lf 1712335) (lf 1712335)) (lf 16846119099)) (node (node (lf 1171471) (lf 12080185396) (lf 1171471) (lf 1171471)) (node (lf 8855301943827497320616) (lf 15838666860) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1794259) (lf 8707863098672456384560) (lf 1794259) (lf 1794259)) (lf 3195157)) (node (node (lf 10268893321) (lf 1080969471201902620) (lf 10268893321) (lf 10268893321)) (node (lf 4094124059) (lf 8190993956846249820172) (lf 4094124059) (lf 4094124059)) (lf 130307497681061) (lf 3244363)) (node (node (lf 35736342749213) (lf 1008923970718318664) (lf 35736342749213) (lf 35736342749213)) (node (lf 96718788228421268019740704) (lf 90169483231246) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1657395039200706608) (lf 15033524320))) (node (node (node (lf 10000375941) (lf 12482723868) (lf 10000375941) (lf 10000375941)) (node (lf 12416589993) (lf 806234503990509600) (lf 12416589993) (lf 12416589993)) (node (lf 131956429430990) (lf 8191291202118238208026) (lf 131956429430990) (lf 131956429430990)) (lf 1148555360443547838)) (node (node (lf 10134659219) (lf 14362001480) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 6936615357632695353352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826911) (lf 8707863116264642429008) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 50031738707987) (lf 1116987276192055326) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570860061) (lf 720652914783420428) (lf 68723570860061) (lf 68723570860061)) (lf 16711999717) (lf 3162463)) (node (node (lf 105563922088088) (lf 806234502379896840) (lf 105563922088088) (lf 105563922088088)) (node (lf 55531042054213) (lf 936826796409225230) (lf 55531042054213) (lf 55531042054213)) (lf 2056419) (lf 11543863324))) (node (node (node (lf 11208351879) (lf 123155906297886) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 1062947929356861476) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416773) (lf 7231970441589584003104) (lf 16443416773) (lf 16443416773)) (lf 70926889525313)) (node (node (lf 10182981059645553156114) (lf 131956697071716) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1564857) (lf 7231817306008113594376) (lf 1564857) (lf 1564857)) (lf 9371950412022486253726) (lf 3244331)) (node (node (lf 33537051025421) (lf 1080966176693944378) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971885) (lf 129751768203276) (lf 139100905971885) (lf 139100905971885)) (lf 1007723) (lf 3441009)) (node (node (lf 55528088969251) (lf 738667312688955404) (lf 55528088969251) (lf 55528088969251)) (node (lf 180325276262408) (lf 7231844334202947633172) (lf 180325276262408) (lf 180325276262408)) (lf 16980549861) (lf 102266125246522))) (node (node (node (lf 756688309476966532) (lf 12886310976) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1450033) (lf 1062957276212330564) (lf 1450033) (lf 1450033)) (node (lf 16711950551) (lf 8707745998485074772004) (lf 16711950551) (lf 16711950551)) (lf 3211529)) (node (node (lf 5838725143) (lf 1144006672784883740) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 8707709954294892953608) (lf 3825639465) (lf 3825639465)) (lf 15101206689) (lf 3440955)) (node (node (lf 88521357582479) (lf 1144050656337707128) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325103) (lf 8707556835206096961550) (lf 12819325103) (lf 12819325103)) (lf 139104396091621) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 12013649934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925259) (lf 107762072190996) (lf 1925259) (lf 1925259)) (lf 13872528070710259515448) (lf 1144016569262653498)))) (node (node (node (node (lf 1335429) (lf 1117024658312331376) (lf 1335429) (lf 1335429)) (node (lf 10920724715757726105608) (lf 792718204798894106) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1695887) (lf 7674638252865355120666) (lf 1695887) (lf 1695887)) (lf 14020102025499227619388)) (node (node (lf 1216014783430770703) (lf 12482838586) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466419) (lf 1048695) (lf 1466419) (lf 1466419)) (node (lf 16846151899) (lf 107764756545596) (lf 16846151899) (lf 16846151899)) (lf 3408153)) (node (node (lf 101715094446217) (lf 1117015860944044060) (lf 101715094446217) (lf 101715094446217)) (node (lf 105016045559963) (lf 5903624713299868942348) (lf 105016045559963) (lf 105016045559963)) (lf 15906676901) (lf 3178833)) (node (node (lf 53330676293663) (lf 9150666047623862812768) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171377) (lf 96766553096206) (lf 106115557171377) (lf 106115557171377)) (lf 16174948529) (lf 16912572540))) (node (node (node (lf 13221666949) (lf 15033171996) (lf 13221666949) (lf 13221666949)) (node (lf 163831125229602) (lf 882803943993278496) (lf 163831125229602) (lf 163831125229602)) (node (lf 14430150867) (lf 8707863086577828479002) (lf 14430150867) (lf 14430150867)) (lf 70927023841377)) (node (node (lf 14161240211) (lf 17046683720) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 639585922467348488) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701855) (lf 13959692368) (lf 69825498701855) (lf 69825498701855)) (lf 3195173)) (node (node (lf 10404369013426366930962) (lf 9298239963929923944478) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11658630518499585720348) (lf 738667313292935180) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 16712081637) (lf 3514795)) (node (node (lf 1008911880453079192) (lf 1062947927477813256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125358554316997) (lf 129751902421006) (lf 125358554316997) (lf 125358554316997)) (lf 9224480056518695862450) (lf 131950724382748))) (node (node (node (lf 1122313) (lf 139648580960286) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025420) (lf 90168544387108) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16443416725) (lf 8191237162221244547104) (lf 16443416725) (lf 16443416725)) (lf 70926620958785)) (node (node (lf 117110136316053) (lf 139654083887216) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564851) (lf 84671522357256) (lf 1564851) (lf 1564851)) (lf 70925010329633) (lf 3178801)) (node (node (lf 33537050976269) (lf 116559775957064) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898681516) (lf 5903624714399380570126) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1941613) (lf 3539315)) (node (node (lf 1315106070263537698) (lf 9395658764) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 876611) (lf 87970862596116) (lf 876611) (lf 876611)) (lf 16443547829) (lf 131952939196528))) (node (node (node (lf 1171595) (lf 15033794656) (lf 1171595) (lf 1171595)) (node (lf 62126769446953) (lf 107764153057348) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101239449) (lf 936838891037130788) (lf 15101239449) (lf 15101239449)) (lf 3195149)) (node (node (lf 14429708439) (lf 131952938975260) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 8707800026287440527368) (lf 3825541145) (lf 3825541145)) (lf 15772475619) (lf 3350935)) (node (node (lf 87421577519247) (lf 1008905279020531764) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 6493974567954688507918) (lf 17114325167) (lf 17114325167)) (lf 139104127590573) (lf 3441023)) (node (node (lf 3154452519) (lf 1112473780288176148) (lf 3154452519) (lf 3154452519)) (node (lf 15906513101) (lf 8707863083279293595668) (lf 15906513101) (lf 15906513101)) (lf 2039993) (lf 1116998270033264704)))) (node (node (node (node (lf 1204363) (lf 1144052853146370172) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 936847139119169562) (lf 11879653543) (lf 11879653543)) (node (lf 12396716473473078771784) (lf 792718205402873882) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980549821)) (node (node (lf 927828394254614662) (lf 138550948364346) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 417811) (lf 6051162634893771505672) (lf 417811) (lf 417811)) (node (lf 16980386005) (lf 12617515068) (lf 16980386005) (lf 16980386005)) (lf 3162395)) (node (node (lf 10805780617) (lf 1144046255204073500) (lf 10805780617) (lf 10805780617)) (node (lf 1126003273486450842) (lf 8191020978444014092300) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 134706081079461) (lf 3293521)) (node (node (lf 10625612834976808796184) (lf 9372063014101892137072) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 7121298999747529801888) (lf 103363622961166) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 111830139851395718072385586) (lf 810731505138958360))) (node (node (node (lf 2617319431) (lf 16643981340) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 10737836064) (lf 103915728511141) (lf 103915728511141)) (node (lf 46734814781461) (lf 10335813658) (lf 46734814781461) (lf 46734814781461)) (lf 70927023808577)) (node (node (lf 46731190509587) (lf 136353804124246) (lf 46731190509587) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 6936642379230459625480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 105784551419033653416149022) (lf 15838740588) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375401)) (node (node (lf 981886983952621706) (lf 810740296735686696) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11658900736126696718364) (lf 103363488743436) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 136355549855972) (lf 3359079)) (node (node (lf 303139) (lf 16577003528) (lf 303139) (lf 303139)) (node (lf 1026937276964839556) (lf 6936669407425293664276) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 8121131061) (lf 1008893187278503966))) (node (node (node (lf 1188989885655097350) (lf 102265856147496) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 3154436111) (lf 12013928496) (lf 3154436111) (lf 3154436111)) (node (lf 14967038163) (lf 114359947362336) (lf 14967038163) (lf 14967038163)) (lf 3227907)) (node (node (lf 7822230218758660702340) (lf 837764098891923480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 87970057289736) (lf 1564823) (lf 1564823)) (lf 1843423) (lf 3391797)) (node (node (lf 18144022421519) (lf 963886880033259604) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228341807) (lf 7674512145478718750734) (lf 4228341807) (lf 4228341807)) (lf 1639371844329750628) (lf 3424633)) (node (node (lf 99517413531813) (lf 806225706689396750) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794253) (lf 90169885884436) (lf 1794253) (lf 1794253)) (lf 1040503) (lf 864790093830291508))) (node (node (node (lf 2195469) (lf 16912842876) (lf 2195469) (lf 2195469)) (node (lf 1369155863667154984) (lf 13959618640) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123159665344664) (lf 129753378816036) (lf 123159665344664) (lf 123159665344664)) (lf 3326221)) (node (node (lf 18143619751945) (lf 864790088797028380) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622761) (lf 122054918258696) (lf 12416622761) (lf 12416622761)) (lf 59930162520133) (lf 3178821)) (node (node (lf 7010483411371519295630) (lf 9371954901322555981888) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222010401) (lf 8191075022739054264334) (lf 35738222010401) (lf 35738222010401)) (lf 9298240007368015970476) (lf 548892)) (node (node (lf 11745435815) (lf 806241100255068180) (lf 11745435815) (lf 11745435815)) (node (lf 13758931085) (lf 9933160468) (lf 13758931085) (lf 13758931085)) (lf 8255266875) (lf 136348770959432))))) (node (node (node (node (node (lf 286739) (lf 1117010364661170262) (lf 286739) (lf 286739)) (node (lf 15503515783) (lf 1062930883906732052) (lf 15503515783) (lf 15503515783)) (node (lf 6376005711) (lf 87971265249306) (lf 6376005711) (lf 6376005711)) (lf 17114816747)) (node (node (lf 918828891447050372) (lf 131953073193006) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132504104607917) (lf 135804585246814) (lf 132504104607917) (lf 132504104607917)) (node (lf 8255168603) (lf 107763951239216) (lf 8255168603) (lf 8255168603)) (lf 3293455)) (node (node (lf 88520954929301) (lf 954868679756480540) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416524441) (lf 6051171644292049518604) (lf 12416524441) (lf 12416524441)) (lf 15369789637) (lf 3375433)) (node (node (lf 8191210140077751713934) (lf 9372062987713613070400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862469153) (lf 6936714440123032567822) (lf 70922862469153) (lf 70922862469153)) (lf 70926084186161) (lf 12886040640))) (node (node (node (lf 10000343173) (lf 11274616860) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 10335182874) (lf 101716168319113) (lf 101716168319113)) (node (lf 1080987069898670284) (lf 8707745992987516633114) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 115457138711704186634616894)) (node (node (lf 1812111379) (lf 136352327729216) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 5460875831733246869512) (lf 1482805) (lf 1482805)) (node (lf 138553499271372) (lf 129755526299716) (lf 138553499271372) (lf 138553499271372)) (lf 3408159)) (node (node (lf 32437673631771) (lf 837764099294576670) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311931) (lf 7674566187574735667212) (lf 68723839311931) (lf 68723839311931)) (lf 15504007335) (lf 3408215)) (node (node (lf 106113677910169) (lf 806225706286743560) (lf 106113677910169) (lf 106113677910169)) (node (lf 869298094524989600) (lf 882783600880680974) (lf 869298094524989600) (lf 869298094524989600)) (lf 2007219) (lf 1134990678310223896))) (node (node (node (lf 11208302727) (lf 102265185058846) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 806241101328810020) (lf 130304007577741) (lf 130304007577741)) (node (lf 1745093) (lf 8191147090228696973344) (lf 1745093) (lf 1745093)) (lf 70926889590881)) (node (node (lf 46732801187861) (lf 136354475212896) (lf 46732801187861) (lf 46732801187861)) (node (lf 974871) (lf 6051225685288554807304) (lf 974871) (lf 974871)) (lf 9371954918371161194654) (lf 3522857)) (node (node (lf 33537319477275) (lf 864790096044884020) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557138605) (lf 936825696897597452) (lf 106115557138605) (lf 106115557138605)) (lf 136355549839528) (lf 3309933)) (node (node (lf 1017911383462019235) (lf 806232303625043980) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15436791942) (lf 84672327663636) (lf 15436791942) (lf 15436791942)) (lf 7852433461) (lf 1008898684836642856))) (node (node (node (lf 756688309476966532) (lf 11678351406) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 104465417232550) (lf 12616958003) (lf 104465417232550) (lf 104465417232550)) (node (lf 15101255893) (lf 10738466848) (lf 15101255893) (lf 15101255893)) (lf 3514795)) (node (node (lf 2080579607) (lf 1008893184392282140) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 738665114269679624) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1843409) (lf 3506487)) (node (node (lf 88521357615247) (lf 1117024660526923888) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575599) (lf 6493947546356924235790) (lf 12953575599) (lf 12953575599)) (lf 132507057873069) (lf 3219847)) (node (node (lf 6641602578041397330052) (lf 1112503466699915278) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695883) (lf 103364025614356) (lf 1695883) (lf 1695883)) (lf 2023655) (lf 864793392365174842)))) (node (node (node (node (lf 1106053) (lf 1144037459983581280) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 720660610760835098) (lf 31339370061861) (lf 31339370061861)) (node (lf 14966989007) (lf 8707601877799440515098) (lf 14966989007) (lf 14966989007)) (lf 9372081034554964132026)) (node (node (lf 1215997190170861574) (lf 131953475846196) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1080961229026328744) (lf 16577822828) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 2056411) (lf 122057602613296) (lf 2056411) (lf 2056411)) (lf 3227925)) (node (node (lf 88520954912905) (lf 1008923970718318620) (lf 88520954912905) (lf 88520954912905)) (node (lf 8254890043) (lf 8707502790911056789516) (lf 8254890043) (lf 8254890043)) (lf 125909316706469) (lf 3260747)) (node (node (lf 53328528793629) (lf 1026943867054456904) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691421873) (lf 738668412804562958) (lf 106115691421873) (lf 106115691421873)) (lf 16175177937) (lf 15301959780))) (node (node (node (lf 11074117765) (lf 12885426204) (lf 11074117765) (lf 11074117765)) (node (lf 11879653513) (lf 792721503333777440) (lf 11879653513) (lf 11879653513)) (node (lf 131956429430988) (lf 8707800036183045177370) (lf 131956429430988) (lf 131956429430988)) (lf 140204243140798)) (node (node (lf 10403094675) (lf 15033172040) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 7674485120582419595272) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690034719) (lf 122059750096976) (lf 53332690034719) (lf 53332690034719)) (lf 3277089)) (node (node (lf 10404224882845128286226) (lf 8265006123018195828766) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738221977629) (lf 7231862344203410636812) (lf 35738221977629) (lf 35738221977629)) (lf 16712081639) (lf 3277151)) (node (node (lf 123156108132504) (lf 846775145363636232) (lf 123156108132504) (lf 123156108132504)) (node (lf 1459212463588810818) (lf 8707863079980758712334) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 2056403) (lf 105562444922908))) (node (node (node (lf 1171591) (lf 131951999451166) (lf 1171591) (lf 1171591)) (node (lf 130304812884109) (lf 11006271524) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295802005) (lf 8191201133424225517600) (lf 14295802005) (lf 14295802005)) (lf 70926889394241)) (node (node (lf 10182981059645553180693) (lf 131956831289446) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1515687) (lf 7674539163777948139528) (lf 1515687) (lf 1515687)) (lf 1843297) (lf 3260715)) (node (node (lf 18143888187405) (lf 1116998272247857216) (lf 18143888187405) (lf 18143888187405)) (node (lf 864795044787683500) (lf 1062926486464200716) (lf 864795044787683500) (lf 864795044787683500)) (lf 15906726115) (lf 3482023)) (node (node (lf 55528894308389) (lf 882803942651101196) (lf 55528894308389) (lf 55528894308389)) (node (lf 647235) (lf 7674566191972782178324) (lf 647235) (lf 647235)) (lf 16980549845) (lf 105564660129856))) (node (node (node (lf 92369178402950) (lf 1409096) (lf 92369178402950) (lf 92369178402950)) (node (lf 35737416622121) (lf 13153894451) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255833) (lf 107763145932836) (lf 15101255833) (lf 15101255833)) (lf 3227913)) (node (node (lf 10268893331) (lf 98967589650460) (lf 10268893331) (lf 10268893331)) (node (lf 8120639541) (lf 103363220307976) (lf 8120639541) (lf 8120639541)) (lf 6913040483) (lf 3178813)) (node (node (lf 105014166282383) (lf 1144052855360962684) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 84671925010446) (lf 12819325087) (lf 12819325087)) (lf 132507057823917) (lf 3441021)) (node (node (lf 8412526040113556504708) (lf 9530433550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053962173398220938) (lf 8191291198819703324692) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 1693419988264583224) (lf 954868683447631936)))) (node (node (node (node (lf 1138823) (lf 1135039056821846128) (lf 1138823) (lf 1138823)) (node (lf 10920724719606218145800) (lf 846775146571595802) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14966972559) (lf 8191147086930162090010) (lf 14966972559) (lf 14966972559)) (lf 16980599021)) (node (node (lf 9961593105864873598982) (lf 123157785346106) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 434227) (lf 2023552) (lf 434227) (lf 434227)) (node (lf 14967070875) (lf 114361826410556) (lf 14967070875) (lf 14967070875)) (lf 3424537)) (node (node (lf 10268876937) (lf 1135030259721961500) (lf 10268876937) (lf 10268876937)) (node (lf 138001394393243) (lf 6936642381429482881036) (lf 138001394393243) (lf 138001394393243)) (lf 16443547845) (lf 3211601)) (node (node (lf 35736342732825) (lf 9372026976508780085344) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557171361) (lf 7231970431693979353102) (lf 106115557171361) (lf 106115557171361)) (lf 132506990543024) (lf 17046790270))) (node (node (node (lf 13221798021) (lf 15301640220) (lf 13221798021) (lf 13221798021)) (node (lf 163834346455074) (lf 936847139521822752) (lf 163834346455074) (lf 163834346455074)) (node (lf 14295916691) (lf 122056126218266) (lf 14295916691) (lf 14295916691)) (lf 70927023841345)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 5682263782215928414216) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825364451359) (lf 129757271130206) (lf 69825364451359) (lf 69825364451359)) (lf 3227941)) (node (node (lf 10404369013426501148690) (lf 954857690277511208) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11658900736126696767540) (lf 8191147079233580695564) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 16175112361) (lf 3375461)) (node (node (lf 123158188531864) (lf 1112518859460280328) (lf 123158188531864) (lf 123158188531864)) (node (lf 116561924366468) (lf 9530507278) (lf 116561924366468) (lf 116561924366468)) (lf 2007157) (lf 136348770959388))) (node (node (node (lf 22541666164743) (lf 11544100904) (lf 22541666164743) (lf 22541666164743)) (node (lf 1062952877763625100) (lf 846775148047990832) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 107762877497376) (lf 1761367) (lf 1761367)) (lf 70926084087873)) (node (node (lf 810731505810817156) (lf 139654620758136) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466535) (lf 693629117995892744) (lf 1466535) (lf 1466535)) (lf 70925010214945) (lf 3211569)) (node (node (lf 1302559) (lf 117659287601224) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 6051198666989325418510) (lf 4362592315) (lf 4362592315)) (lf 62129722712165) (lf 3252619)) (node (node (lf 1315106070263562277) (lf 12013633548) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 876635) (lf 6936714443421567451156) (lf 876635) (lf 876635)) (lf 16443416757) (lf 136350985707640))) (node (node (node (lf 1269899) (lf 15302230116) (lf 1269899) (lf 1269899)) (node (lf 1369129474381430824) (lf 1062963873282097232) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711852185) (lf 8707863092075386617892) (lf 16711852185) (lf 16711852185)) (lf 3244301)) (node (node (lf 7895918115861830975622) (lf 136350985551900) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 114358336749576) (lf 8120639529) (lf 8120639529)) (lf 15504007331) (lf 3408193)) (node (node (lf 105014032031887) (lf 8855446060660679245876) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 6936696425724523053070) (lf 17114325151) (lf 17114325151)) (lf 9298240007368016167116) (lf 11543863363)) (node (node (lf 6912548903) (lf 806232304161914900) (lf 6912548903) (lf 6912548903)) (node (lf 14027432077) (lf 122055723565076) (lf 14027432077) (lf 14027432077)) (lf 2056315) (lf 1135012668542779456)))) (node (node (node (node (lf 1335435) (lf 10200776728) (lf 1335435) (lf 1335435)) (node (lf 11342766217) (lf 1112503467505221658) (lf 11342766217) (lf 11342766217)) (node (lf 1513262256791076936) (lf 8191201130125690634266) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980484285)) (node (node (lf 927837190347636870) (lf 12885491776) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1482931) (lf 6936606350433440595976) (lf 1482931) (lf 1482931)) (node (lf 16980385997) (lf 8191291225207982391364) (lf 16980385997) (lf 16980385997)) (lf 3195163)) (node (node (lf 12416458905) (lf 1135043453861691420) (lf 12416458905) (lf 12416458905)) (node (lf 1126004372998078618) (lf 81373255860236) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 130307497435301) (lf 3342673)) (node (node (lf 10625756950164884652056) (lf 9372081028500401651824) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 869299194305118384) (lf 7674728318260832927758) (lf 869299194305118384) (lf 869299194305118384)) (lf 2023669) (lf 864774700667502616))) (node (node (node (lf 1543626759) (lf 16912449564) (lf 1543626759) (lf 1543626759)) (node (lf 97318390243469) (lf 12013797408) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531287650685304852) (lf 7674584212968361459744) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 70927023743073)) (node (node (lf 46732801122323) (lf 138552827412566) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 8191020976244990836744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 105785658228184424664121374) (lf 3408169)) (node (node (lf 981886983751221386) (lf 7896044225443127574568) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115557187765) (lf 8191237151226128269324) (lf 106115557187765) (lf 106115557187765)) (lf 1117024664420122792) (lf 3506535)) (node (node (lf 319523) (lf 1112467182681440268) (lf 319523) (lf 319523)) (node (lf 15503908999) (lf 7231817312605183361044) (lf 15503908999) (lf 15503908999)) (lf 8389566549) (lf 1116979578335592478))) (node (node (node (lf 1188989886728839174) (lf 105564391079976) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 4228243471) (lf 16577331248) (lf 4228243471) (lf 4228243471)) (node (lf 1761491) (lf 8707863089876363362336) (lf 1761491) (lf 1761491)) (lf 3252619)) (node (node (lf 954862087049461892) (lf 864785696656195608) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2023615) (lf 6936714436824497684488) (lf 2023615) (lf 2023615)) (lf 15101321425) (lf 3473717)) (node (node (lf 52229017165839) (lf 1117009267364134996) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341791) (lf 8191020979543525720078) (lf 4228341791) (lf 4228341791)) (lf 1639378441600868458) (lf 3449251)) (node (node (lf 99517145063557) (lf 806232303759261710) (lf 99517145063557) (lf 99517145063557)) (node (lf 1925325) (lf 8191147083631627206676) (lf 1925325) (lf 1925325)) (lf 974951) (lf 1008905281906409524))) (node (node (node (lf 17985404941) (lf 17047060606) (lf 17985404941) (lf 17985404941)) (node (lf 106114751783085) (lf 16577593424) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354475983000) (lf 1062939680603734052) (lf 136354475983000) (lf 136354475983000)) (lf 3162383)) (node (node (lf 31338296188949) (lf 98960878764060) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416622745) (lf 999873892657643528) (lf 12416622745) (lf 12416622745)) (lf 64328745918533) (lf 3195205)) (node (node (lf 8191075032088930599054) (lf 9150666030031676768320) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221944865) (lf 8707583856803861233678) (lf 35738221944865) (lf 35738221944865)) (lf 9298226494919463764140) (lf 10604339230)) (node (node (lf 11342766215) (lf 846775146168942612) (lf 11342766215) (lf 11342766215)) (node (lf 1941709) (lf 6936696432321592819738) (lf 1941709) (lf 1941709)) (lf 17114833147) (lf 139647305891912))))) (node (node (node (node (node (lf 548883) (lf 1144031962425442390) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 9932529684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465167) (lf 720660611364814874) (lf 5436465167) (lf 5436465167)) (lf 17114816699)) (node (node (lf 112161729912970) (lf 102266661453876) (lf 112161729912970) (lf 112161729912970)) (node (lf 132504104607913) (lf 15838576691) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087579) (lf 8707800048277673082928) (lf 6376087579) (lf 6376087579)) (lf 3326223)) (node (node (lf 10268893333) (lf 1008911876090232860) (lf 10268893333) (lf 10268893333)) (node (lf 9150449853405299277976) (lf 6493893502061884063756) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15369789605) (lf 3162443)) (node (node (lf 1318945) (lf 9372081002112122585152) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241712) (lf 7674584203072756809742) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 62129722499121) (lf 1138760))) (node (node (node (lf 11074084997) (lf 1409052) (lf 11074084997) (lf 11074084997)) (node (lf 12416524453) (lf 12013748250) (lf 12416524453) (lf 12416524453)) (node (lf 123159329751244) (lf 107762474844186) (lf 123159329751244) (lf 123159329751244)) (lf 140204511772894)) (node (node (lf 1812127763) (lf 138551351017536) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 5682236760618164142088) (lf 33538661720085) (lf 33538661720085)) (node (lf 138553096569036) (lf 1062957272789778500) (lf 138553096569036) (lf 138553096569036)) (lf 3440927)) (node (node (lf 50031738724379) (lf 94568603779102) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064504349) (lf 8191075021639542636556) (lf 33539064504349) (lf 33539064504349)) (lf 1892519) (lf 3424599)) (node (node (lf 123708011454623) (lf 806229004821676040) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 8707800029585975410702) (lf 565315) (lf 565315)) (lf 2056439) (lf 1143997877564981272))) (node (node (node (lf 1122439) (lf 10603790366) (lf 1122439) (lf 1122439)) (node (lf 103915460010125) (lf 846775147242684452) (lf 103915460010125) (lf 103915460010125)) (node (lf 2007253) (lf 8707655924293503942688) (lf 2007253) (lf 2007253)) (lf 70926889590849)) (node (node (lf 10182836931263069331474) (lf 138553498501216) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 93696104730989123072213014) (lf 6493947543058389352456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 9371954918371161129118) (lf 3162411)) (node (node (lf 15944730714125) (lf 864793394579767354) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472885) (lf 122055186694156) (lf 139101174472885) (lf 139101174472885)) (lf 1925227) (lf 3342701)) (node (node (lf 1351717) (lf 1112477078286237708) (lf 1351717) (lf 1351717)) (node (lf 126458200178822) (lf 6051252713483388846100) (lf 126458200178822) (lf 126458200178822)) (lf 16980582645) (lf 1144006673658003496))) (node (node (node (lf 83572078723204) (lf 12081004596) (lf 83572078723204) (lf 83572078723204)) (node (lf 96768768655502) (lf 12617932860) (lf 96768768655502) (lf 96768768655502)) (node (lf 16711868629) (lf 96768029491236) (lf 16711868629) (lf 16711868629)) (lf 3383707)) (node (node (lf 1677910023) (lf 1144001175226662940) (lf 1677910023) (lf 1677910023)) (node (lf 1515577) (lf 7674638242969750470664) (lf 1515577) (lf 1515577)) (lf 1843361) (lf 3359035)) (node (node (lf 105014166282395) (lf 1135039059036438640) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575583) (lf 7231817309306648477710) (lf 12953575583) (lf 12953575583)) (lf 139104127639781) (lf 3375485)) (node (node (lf 8412526040113757855906) (lf 1062947927880466446) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925339) (lf 7674728321559367811092) (lf 1925339) (lf 1925339)) (lf 2023639) (lf 1008908580441292858)))) (node (node (node (node (lf 1138821) (lf 1117018061242564708) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 1112477079225761818) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448463) (lf 90170288537626) (lf 14027448463) (lf 14027448463)) (lf 2072701)) (node (node (lf 1216014782356905990) (lf 138550545711156) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1080969475564880040) (lf 1048627) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1794203) (lf 129754184122416) (lf 1794203) (lf 1794203)) (lf 3277077)) (node (node (lf 101715631349909) (lf 1144031961552699420) (lf 101715631349909) (lf 101715631349909)) (node (lf 8254906427) (lf 78074720927756) (lf 8254906427) (lf 8254906427)) (lf 16443613413) (lf 3293515)) (node (node (lf 35736342749209) (lf 1144037459110920264) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691421857) (lf 7231916388498450808846) (lf 106115691421857) (lf 106115691421857)) (lf 16175177905) (lf 16107266160))) (node (node (node (lf 13221601413) (lf 589852) (lf 13221601413) (lf 13221601413)) (node (lf 12416524425) (lf 846775146974248992) (lf 12416524425) (lf 12416524425)) (node (lf 5839167571) (lf 114359544709146) (lf 5839167571) (lf 5839167571)) (lf 70927023841401)) (node (node (lf 14161191059) (lf 16107044936) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 8707502788712033533960) (lf 134702859493557) (lf 134702859493557)) (node (lf 69825498701911) (lf 129756331606096) (lf 69825498701911) (lf 69825498701911)) (lf 3326241)) (node (node (lf 10404368998033204142098) (lf 8855301933377975222302) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723839311925) (lf 8191093036038052151308) (lf 68723839311925) (lf 68723839311925)) (lf 16175128745) (lf 3318163)) (node (node (lf 1008911880453079192) (lf 882803942382665736) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1459221259681833026) (lf 122055320911886) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 2056371) (lf 117657073008668))) (node (node (node (lf 1237127) (lf 136350046027806) (lf 1237127) (lf 1237127)) (node (lf 846773498580074636) (lf 12013830180) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443416773) (lf 8707709967489032486944) (lf 16443416773) (lf 16443416773)) (lf 70926621089889)) (node (node (lf 99516071190675) (lf 136355548954736) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515671) (lf 8191047997842755108872) (lf 1515671) (lf 1515671)) (lf 70925010329681) (lf 3309867)) (node (node (lf 33537319477269) (lf 1135012670757371968) (lf 33537319477269) (lf 33537319477269)) (node (lf 1135012671898730668) (lf 9396289548) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 16846266603) (lf 3359091)) (node (node (lf 1315079681179164706) (lf 936847138179645452) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 745551) (lf 8191075026037589147668) (lf 745551) (lf 745551)) (lf 16980549813) (lf 123156846174304))) (node (node (node (lf 92369178402948) (lf 14228488276) (lf 92369178402948) (lf 92369178402948)) (node (lf 62125695688745) (lf 13154803780) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711868569) (lf 8707800041680603316260) (lf 16711868569) (lf 16711868569)) (lf 3326217)) (node (node (lf 10671562903) (lf 102266124582940) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 8707745983091911983112) (lf 4362543145) (lf 4362543145)) (lf 7181475939) (lf 3277117)) (node (node (lf 122606352326799) (lf 8265006131814288850990) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325179) (lf 693632416530776078) (lf 17114325179) (lf 17114325179)) (lf 139104396091597) (lf 3359103)) (node (node (lf 8412526040113757855876) (lf 16577052686) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027432133) (lf 8707800032884510294036) (lf 14027432133) (lf 14027432133)) (lf 1693423836756623416) (lf 1008911878976176192)))) (node (node (node (node (lf 1204359) (lf 1144046256076603504) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 882803943590625306) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 8707655920994969059354) (lf 1712209) (lf 1712209)) (lf 16980598973)) (node (node (lf 113811198828687) (lf 131953878499386) (lf 113811198828687) (lf 113811198828687)) (node (lf 483379) (lf 5460866824533992112136) (lf 483379) (lf 483379)) (node (lf 14698569883) (lf 122058407919676) (lf 14698569883) (lf 14698569883)) (lf 3473689)) (node (node (lf 12416393365) (lf 1144037459110920220) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844221082) (lf 7231790286609372577804) (lf 855787295844221082) (lf 855787295844221082)) (lf 15369543845) (lf 3244369)) (node (node (lf 53328528777241) (lf 9372063005305799114848) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557105825) (lf 8191201123528620867598) (lf 106115557105825) (lf 106115557105825)) (lf 974931) (lf 94568201674776))) (node (node (node (lf 1105927) (lf 15435874332) (lf 1105927) (lf 1105927)) (node (lf 163834346553390) (lf 1062937480237834272) (lf 163834346553390) (lf 163834346553390)) (node (lf 981902380739747986) (lf 129752707727386) (lf 981902380739747986) (lf 981902380739747986)) (lf 70927023808625)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 5903624711100845686792) (lf 134702859460757) (lf 134702859460757)) (node (lf 69825364418591) (lf 1062971566440939614) (lf 69825364418591) (lf 69825364418591)) (lf 3309861)) (node (node (lf 837756402512576650) (lf 963864889532268584) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11658900736126696767516) (lf 8707655913298387664908) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 16711983273) (lf 3391845)) (node (node (lf 1335331) (lf 9127223304) (lf 1335331) (lf 1335331)) (node (lf 125358017388676) (lf 5903651739295679725588) (lf 125358017388676) (lf 125358017388676)) (lf 8389599349) (lf 139647305891868))) (node (node (node (lf 40134926082057) (lf 95668786282536) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 999895882286219312) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 882793496485330976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162371)) (node (node (lf 954846693886673028) (lf 711652306021744664) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466519) (lf 6936696422425988169736) (lf 1466519) (lf 1466519)) (lf 1585320401457250336) (lf 3309873)) (node (node (lf 18144022454287) (lf 136350985551944) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592303) (lf 6936642382528994508814) (lf 4362592303) (lf 4362592303)) (lf 68726792478821) (lf 3375481)) (node (node (lf 99517145063587) (lf 9396215820) (lf 99517145063587) (lf 99517145063587)) (node (lf 1486246157188972610) (lf 7674584206371291693076) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 9298276040562678857908) (lf 138550008963196))) (node (node (node (lf 1155085) (lf 16107536496) (lf 1155085) (lf 1155085)) (node (lf 1369155862660497448) (lf 13959299123) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16711950489) (lf 122056797306916) (lf 16711950489) (lf 16711950489)) (lf 3260685)) (node (node (lf 1253401) (lf 139649520484380) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 936823497874341896) (lf 8120639513) (lf 8120639513)) (lf 1053968771944571042) (lf 3440961)) (node (node (lf 122606218076303) (lf 8855446067257749012544) (lf 122606218076303) (lf 122606218076303)) (node (lf 1581121) (lf 7231844330904412749838) (lf 1581121) (lf 1581121)) (lf 9298240007368016167084) (lf 10201686040)) (node (node (lf 6912598055) (lf 1112477078823108628) (lf 6912598055) (lf 6912598055)) (node (lf 1679557) (lf 999880489727410196) (lf 1679557) (lf 1679557)) (lf 8389615675) (lf 1144019867797536832)))) (node (node (node (node (lf 1335443) (lf 86871619387416) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 999897533902471194) (lf 101716705222821) (lf 101716705222821)) (node (lf 1513271052884099144) (lf 103364428267546) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 1139548161054703804)) (node (node (lf 927837191354310794) (lf 123158187999296) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1532083) (lf 8707493781512778776584) (lf 1532083) (lf 1532083)) (node (lf 1135030266031145164) (lf 114362363281476) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 3244315)) (node (node (lf 12416393353) (lf 1144050653250650140) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 7674539165976971395084) (lf 1548349) (lf 1548349)) (lf 9003074083391570215076) (lf 3391829)) (node (node (lf 10625756967207516225564) (lf 9372081032898448162936) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 869299194305118368) (lf 8191237152325639897102) (lf 869299194305118368) (lf 869299194305118368)) (lf 2056437) (lf 1008889888743620632))) (node (node (node (lf 2617368583) (lf 17046683676) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577765) (lf 10738393120) (lf 130304007577765) (lf 130304007577765)) (node (lf 1745107) (lf 8191093047033168429088) (lf 1745107) (lf 1745107)) (lf 70927023743041)) (node (node (lf 29139004497941) (lf 139652339056726) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 8707529810309797806088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 140202833862815) (lf 3424553)) (node (node (lf 8043618172539877081226) (lf 8264979106917989695528) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472891) (lf 107761535320076) (lf 139101174472891) (lf 139101174472891)) (lf 131956832239784) (lf 3178861)) (node (node (lf 811043) (lf 1112470481216372748) (lf 811043) (lf 811043)) (node (lf 15436792014) (lf 7674539170375017906196) (lf 15436792014) (lf 15436792014)) (lf 8389566517) (lf 1144001176099864606))) (node (node (node (lf 1188989886728962057) (lf 117659019165736) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 97318524477583) (lf 882808893070671932) (lf 97318524477583) (lf 97318524477583)) (node (lf 1827031) (lf 122056528871456) (lf 1827031) (lf 1827031)) (lf 3318163)) (node (node (lf 954862087250813060) (lf 94568201125912) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1368215) (lf 8191093033839028895752) (lf 1368215) (lf 1368215)) (lf 15101321377) (lf 3359031)) (node (node (lf 52228882915343) (lf 1144030865128407124) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 8707529813608332689422) (lf 8523341883) (lf 8523341883)) (lf 1639378441399517284) (lf 3473785)) (node (node (lf 125906229469349) (lf 806234502782550030) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679499) (lf 8707655917696434176020) (lf 1679499) (lf 1679499)) (lf 974935) (lf 1080962875944468532))) (node (node (node (lf 17985404941) (lf 98967723868206) (lf 17985404941) (lf 17985404941)) (node (lf 132503030849709) (lf 14898937907) (lf 132503030849709) (lf 132503030849709)) (node (lf 136354475966616) (lf 11006902308) (lf 136354475966616) (lf 136354475966616)) (lf 3211535)) (node (node (lf 10330428900450345598996) (lf 1008905279020367900) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622837) (lf 129751499767816) (lf 16711622837) (lf 16711622837)) (lf 59930162274341) (lf 3227973)) (node (node (lf 8191210140627843104918) (lf 9298239982621621616704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862567473) (lf 87970459942926) (lf 70922862567473) (lf 70922862567473)) (lf 9298240007367613317292) (lf 11275427880)) (node (node (lf 15503532199) (lf 882803943187972116) (lf 15503532199) (lf 15503532199)) (node (lf 1679501) (lf 7231844337501482516506) (lf 1679501) (lf 1679501)) (lf 16980599019) (lf 963886877818667092))))))
set_option maxRecDepth 524288 in
private def p22838 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc0ca879d08e2176417b874f0f7e1f0c0c381a70f0616ec3bc877d017e03943d680fe8f871e743a787bf032a01d4039877909b605f43c180bf0f861df23a7c01b001e03543ce801b001e1d3c06b47c383121eea3dfc29d068e0be42e782be8f731ff431b87f88f3b0654273879c8f5b1a6433287610bd91e76316819508e201d4039801b001e136c24d817d01ae1e7431d87a70f6e200c3e287be8f3b006c00780d700ea01cc0be87ad0fda1e743e187b88c5b06543e0862c8f8706243e147c5831e1f0e06087ba8f8317f42f184db0c4d1eee03a807316a62f3c0af8bb68f6717f42f184db1a091ec63b887568c5b178c0ca87b106d2136c316475f85ea17643af47b188e21e4c32387848d831d3436047ab8fee194c406475b8eba1d6a3d0c37508b6130a176c8090c6e20320cac3e907be065425042c39a561d820cbc29d058506562388449088a111c0ca81971a3a0bb40da47978c7218ec3f742ed863e11c42ec834706921eac3e48797017e0a5417685bb0fb51e7e14f8d14832f065c3c5475f842a17b42b5c6c10e9a1d7a0cbc3e907be193c32286390eea1e7c0cb84a50ad61e04142878e8ad701d4684801d001e15b42fe861f0f421f043cb87cb0fa61f240f280bf064e15ac3e88bd48f4301c400e800f049e15cc0f5456d80e2205c2b687d8832f1eec0cb479f853a0be415f47758f9a1fd20cbc071032e1ecc3d5856d8ae2094a0cbc071003a003c3eb8815049e094c2b681ea832b0fa41ef80750eea129468481950f3e193c3e683a10f621e840cb87bb8f660a143d547a18f2e0a143d047b18f920a143ef479f80ea01c43ee879f0f621f9c05f83270f862c540a18bba832b01d46848073053a0afc16582cf05f205ec3e6879f0f621f9c3f787bb032a0c8c3e247cd8c9e18e432987f70f9a1fc42fe85710c3d1f962b5861e8f8b04945fe4197832e02fc3e1c07500e22c4c5db814b17911dd621c8d1d0c3a1dd43e286530f860d243e04775863e176417a8d4b0eea1f743cf87b1052a16ec05f87db85561b6c33187590bd91dd617a860f003a003c32786390ca61f6c1a487ab0f2e1dd43e481e5032e02fc5e38bcb17a207342a4855d0e860ec23edc31f00ea01cc3ed87cd0fee1e743d682950b760d0c05f81970fca0aac5db86db024a198c3dc869306ea05ec07080fe9a970d1c1a587cd0ca61f3a3fac6450ca61fd20c0c37502f505f60be82db030103b62f180ec9a9306746a2c6730eca1aaa601c30b180534c627284a08d2b1a540814d1586c60c5a3a7c2f90baa0a741a38449057d199e333874f0b351bd637a876b0db51dfe303862a8dbf199c36f82c68d7f1bdc3ae86be8e771dc439d469181fe0b1c66f86908d2b1a543ae86f688e311c43bf40ed86d217f4076862a88e33454698879108e235126a3c6550c7a1fda6a2c7851a7f18fc3ca447188e211dc55bc7950c7a1e2a238cd3f08e12a963ec863d0f9d11c63bb87950c7a1e2c238878700ae1e243bb801b001e1de406b8ab70182138c0d38aa50ef9350e1f483df094134e62d782e48d2f0bcc10a81030d821d3434b4d319a7234c468a878b0c9235042fe87929a830da469a4d3f802a003c0354d3b8bc618b2076c3e907ca01d4039801d002a003c26180ed034a05ea69ccd391a7534f62e982c09a770054007806b1a62136c0398d3d06d201d40c08d3a9a7b138c0d38d3b8f22006c007847101ae1ddc3c387890efa1de402b80c1154b01d40398aa5157a057c55a4d3988ee1e4269bc5fd1a6b178c3144d319a2a34c43c883e5002a34ce23583c09a631e1432a878a9a5f1fcc32a880a956f030403a8071156a34bc55b4a998282053454c4d2f82862a5a696c4e5084934ae33286989a5311141da4d278bba1482692c6291a470b4c2d947d18fa207343e44d21853a0af2160c29d0581345668a878e9a3f11a42504d1d87d20f7c2524d1b87d20f7c2534d19822a01aa68bc3e5002a0f0a68ac3e5002a1e4429683c29a2719043f84d118a921572687c7710e4509a62fe862884cf099c16c82689a1b139c08881b4840f0704103468f8e921a3a685c48f02710aee14e82ba9a130a7c301831a874b0a7c18b43a1874a0b2c1d0499592f626543288996933325f44cc86351335341e01780829a0b0da43154cfb80e233ea681c403175234042028bae9a03117c1e04cff80e2092c200802d01091d0e3a186ff8eaa1bfa67ec3ff19f700ac0414cbf805e32fa67cc071005e0fec0424cf79032202c32087f299eb08f404240ed81de03b426183e9004133ce039809c99e301ec13b8cef8ce61d9436a430580e6026c04e806900ce03cc1b8830503fd33b63b186c68cbb01ec33a865d0dfe0eba675c0c3067533a61d384ff075d1b3e2e585b28cbf197c3674ce7874e0ebc0e98ce58e021ade39786b68d931d943644cc9812233243644cc5998a01ea671c22d00d11d463b5875099c315242ad4cdf8ee21b7a66ec22100d1336e07d819c99b31b1c3b1867099af08a40344cd58122334e1e8823499a319c4667c7630cf933363b1869a99971a74664c7650cfd331e3a2872f0cf133160e88cc38cea1ad63aa86b4885b103c04e442b88560f6421647318e661cc2660c42f08ad07fe2f281ff05c932fe1fd83b689db13b42804cbd8456086c172438785d20c841c3452189da14822f4c5d90bd1) (ReplayFast.packedGroup 6 0x26c00687c68f97010404d47c982a201f23e3c3ff00e6020a3e2c3c9041e1f0e211827b0f83022438d47bd87a21eba3ddc5e70bc61302112c22500d51ee60a386da8f6f0a940f547b582861dfc05285ba8d431d2435047af8f5e01ea3d9c55d198e01f23d8c2a3054200823d7ccc70ab91b5e104827a81131cbc36b401b8036004420080888f5b1eac10e82e48f5708bc089806a8f4f00cc1fb845107691dfe0a680788a4305ac0b682e483eb07d42904745998e156a264c72f0e89131626483e1098918ae1f183e709850d062f1836f0efd0c5e2f1862a857b0d0c301861e83b30a7c1a082bf057a0c5c01881d9015a00821dcc02907711e3e14f878e8f4b06ec662467d8cfa1d8c33447a387d20f7c22484a68f430b3c16581848f3b137c25247118e220f5a3cdc6290e291e5e03d841d0f2719ec379871c8f23139c252478f86da0c5a3c6c07b0cea0174336c7550cd91e2e33f87898eca1d0237ac6f50cc91df629c847c86230a5c09283108ee30a5c188476f859e0b2c0bd47618ee21dba37ec48702be04ba373c2db07451b6e052812e8cc70f9403d46298eca1bf22f7c61d0949171e33880788b7704bc2b6cccd0ce111c62388078893711242504471875a0f9633d86f30e050bde668808e85db045403342698ee21b9a0c5c5d90bdd007600e878681db0dc4131401d84d203b400e80e907be01d4039800f076a139c27284db02fa0f940c582f705da1df217bc0e901da09a417b418b83161de21f2c2870c520e820c5c18b0ef90bde17b83ab0f110bde29a878c85db314c03a807316ee057c5ff426989360072076c0ed0f1d040600d800f0222035a076c01d0936040400e87b3020203a400d800f01da14dc13480dd05da0bdc03a807301d2007427384db074205f414187d90c6e171c3de42ed81d2040400e81a905da0bde1a487d50c6e1f62176c30107420e7c11682ab85b60482134c5cb06020a741a381df057903b60748101060200741ef801b001e0eec13486370f6e200c40882ab03521ee41d580ed01ba0a742e78347057a088c1d040ed80ea01c43df80ed17962c5c0a18bbc8557200c2dc87b70bb201d400d800f01ae1e9c3df82f701821f8c2f682950eb2198c36d82ab063e0c9c68487ea84d30fa41f2801b001e0bb40aa856d08e2035c3df85c708d6132c3b085bb04d21ffa3b0c2690f5d16ee03a878b0b76061c5fa8bc502be1d823c5c0c1018a1e6a3b0c07309ce2d4a2e3c01b001e035c03a807310021ed43d184db01822f145b0815f17e915b61ef800f077601d4039801b0a62200440787b50ff60eac2b680d70f46136c0608be9177a057c5ac456d903205541f483e500ea01c423681a9100a132c25b8c23167a050c62942ed80ea01cc68b853105d911c623b853a85db1ef426d81a702f909a61f2801508aa0f1a080c101003a0f9400a82691a661fca134c101003a18dc3e087f684a7140c2d94101803a1f0469f401d88e204042b680e908e204043b085e10b8e14c41f5801d0a6e094a080c47101d2040429b878b102609a4176478b81d2040429b847104d20bb43c542698bc60da4134410182020d2423887d302020d243c887d50c9e1f3a3c8c10106920d1c2f087910f260e3c1348aa48f2b16242c28cae8f27003c00e81ed01d20c041f483df002a0e8c16c823100ce11d425047918bc20e341348ab68f17206431e880a8f0b117c2614783823606ba3a7c43f0b6511c6080861b01d214e423885e30e9d11c6074853908e21d3e3a787908eef046c03346298c3a1652238c3eb003a03a429a852f04a713dc2fe86291a4617f41f483e5032a1e84314410181d2094c29c80e902020a7417d85cf057e11c43bac44908fd094e0748101053a0bec2e782bd03be076c1f583df0af2187c2fe82528ec31d8440488130ca61fc23b0cd2f0ec2193c3f747618ca2194c40447238b961f92080c1011a850bb6176864f0c72205a2b6c56d0fde1c8c406456d9a8e344c40b42538f161e5431e878e8203173403a8d0901d20fac00e8253020217f421f87910bc614c429b84f71a4904062b68cf708ce0402391c63f101115b607483e5002a15b434cc467078115b618083e907ca01d440587e90fc21ed440c83270c7a204c143839d06ce1ef426384b3024a3072129c0e90b9a1a64038856d0bfa1854391880d0c6e202414382530f9d1c8e038864f0c72205c14382530fb115b62e6869901d2187c6a087230c9e18e440b82870ad91c8e40686370e451a6634c85fd0c3e1dd43f786510e4720242b887ce88e30fa41ef829d0b9e0bf423882be8e3f17642dc8cc10bda1ec4391447181a61282081c211058e337c35d40e981d2040c3c540e988e203a432987848d331e5c3d540ed8fc6031440140e981d21a6408184710e3e03b43a7c78b0c721e5238fc0e902060fa41ef8d1e8d33040c68e4665852a0aaa316c6630c59062e0c58784832b178c0ca462d8e3e10f22ddc07500e21eec2dd8b1b02862f022ddc07500e605740ac8b5085871dac38f4103820603a20cac5fd0c4d040e236810187ca00541e040e988e2065431685bb0eee1d3c17b85d9002a003c3e3881b0b6e346c232810100d61ff4403805701d217b43b086650d32040c3db807500e22a62080c2f70bb211943fe880700ae03a42f682c302011dde31787928e9f1e9431787a68b77)) (q (ReplayFast.packedGroup 6 0x34626d8c05105c936be2048dae8db7055c36d808e9b5f05740474dad815a36ae0128449022a035a6d4c45b086d358e6b1808e88a70ff430c8453094d369e253813d1b4b0db43014d759aea16ca6d1c03900b536266c480789b4303ec02d4cd584b206ec66a4d9f8046020a6cec4011b3709140434d998a4e0f126cbc15f0b75359e1fc8d6680cb009c0324d958812057c0494d9380ea02b406a8d9183ae00826c7c0d50baa035a0d5c1ab06ca0e726c6c16f082a1f3a6c5c07b1b130f941d74d878a9e36162a685b29b07174c0cb4d81814a051c37e4d7f82aa342a3f1c43907561f8c06c40df81be073a6becb150b66153c1f64d7b8872139c2504d798cfa01626bbc1c30a4613da6bac0af086d35b600f81e881bf0a9406cc0df0022036228dc3fd0a36142c6b64d7387fa15d430c8b1507d935c611f8223006207a400f80d69adf0ff428785031adb2c5425284a10c2a1d3a6b5c36b0c0535a640c80788a3b00d428e47398cf219c432f8ccf0e71359e28887f29acb144465f4d6399a201fa129c50f04a535866698cf49abf0f641f18578979f026c02482e48a3b0fe428e8bce9abb1a841eb444b8a9e1534220c441089616ca6adc7030cf601e26acc58f0a2615e26abc0030119355601580dc9aa700b411e808080cb08a4032470989fe06ec2af873f0469031627f80a5074e15240dd83d70e221c2435086b90dfe04bc0e980c507613546667808e9a9f1a84341808e9a9b059c09e8d4b8c061e426a3c1bb0469350e02380209a83117c1df4d3f8d92152412c8707001208d2699c549037619843884d078a921c1a664cd07075d1da612c8cc90ed134be08d806c8da31b4411a4d2b837613fc11a873f0ab51b4636887109a4b08b41474d2383820082087c031021d347e05681389a3b0fdc01984510775345e2a486e29a2b121c2dd4d018072023a67ac03901213306209809e9793333c3b547ad815a035a3d5c1550ed7096404947698a92096411b47658c0e0dbc18c476382be1bf43aec001011d025600180948eab104c026809a8ea700e43388ccf01211d362a482590e73024400182348e6f00e4399c25901211cbe01287ac860b010418246f9874e2f222eec0250f5507d62ee81f48de7104468045df80e233d21d6c3a707590ec61d383b0875f0e9c1d744578bbe115a312c5df198117ae2ec85ea8bdb17642f644598bbe11622edc5db0c49188e2ed862285530a54154438786aa0e1a301c29f0c051b1637c86c48dc31d7437046618de61982368c6f30da11ae637986b88d0f1bcc34347078eca1c1a005c76500151ace3b286b28e531ccc394472b8e9a1ce2387c76b0ed11c363b587368dd31dac37446f18e5e1bc232dc7550cb51b8e3b186e28caf1d8c32b470b8ec61caa2cdc7530b350f5e38683d68e131c2c1eb47078e120f5a372c70f07ad1b8e38383d6858f1b9416346e18dc60b1a32cc6e1058d002e32c800a8cc31984005465b8cb6002a32bc6570015344e04183db027134162f18d049a1701d4685413b80ea04ea09bc075026d04f603a813c827f01d409f409980e60262050c0730141189e2f18626863b0a7c18e431b853e0c6a09cc0750271021e0388086810301c404040b5854602d215fc29d057d071615081c4813701cc04d442d80e610b2042c0710109020e038808299fb103c3e7474980e233f2396c7490e5916ee0a380a50b7601fa087c2e5021e0ac406a4d078c5219aa67bc5230b65337e27387dc962b123458a4c1d8ce619fa3eec3f70fb91e162088784813b01cc2738d0d022211241cc81ad0a42012c12f809d18030f641f084a097ff01cc0b28d0b0362005c0588391073202645f4c25f05c92f5628285150b652f3e22283ba8393072406346738eca19ca5e5c36103e62d625e4c4ff0cb92f06335867f00b6023c07b8155035919ce339807a8087010c02282e4976f2c9406b47d980e21f625acc05d00b6040e1798102964b005c0324b1f8e86156a3edc0710fb519be379866e96370fdc0388d068ea3046c037c22d00db01b4006806e83df0fdc22280350769079e163859b0ea21b82009c1ef0026079a58bc17305c92c5624585b2962700140994ab7845e0b92403cab702a2201a55bcb2502963002552c2370cbe1a8a54cc2a718e11a763b2869c90370fdc0148d28903319ac40bc7650ce5205601a83b68ffb18443de4301860206d2363c7fd0d8d204e020802500c92046454889f0c722292407c6ad0335203620183f1084d202e28b81ea886710cc2d9449b89b6126a404c01903d1201e0a28b1e857b173415e46ed999a1bb2402c145029e2efa3a0c7410eca1c52345c7650d15200e07b81b2900319dc35681a28d1b1d5434647ff814a04ca3fec7630df51c9e3ae872686330a7c18c469b8d361d8c354479d89121e723fdc041004601a23fcc1a30e3a1abe37986ae813f01cc04f47f786fa067a3fac4390146032a3f9c029076d1fc615882e48fdf029406347ed87e213a421347eb81ee035a3f4c26b04ce1f9e12c88648c07180c18c47e584b209e23f1c2a503a91cfe676873e8db70f3c36d47e1821a019a377c7490ddd19ee379867a8fbf052c03e47dd888a12823edc0230fb30ffc04147d7808233ca356c7490d591f3603987cc8fab122426347d38b9a187a3e5c0710f951f4603a80ad1a151f3e03987ca8f9b) (q (ReplayFast.packedGroup 6 0x333c33c865f1ac10bfe17f82be81cf039c75b4ec382960c2c03f83390ddf1bbc33b4eb781ca3adc1e7c3cf011d3b0633680589d7f18742bd4ebd84b21ccc0498003024a08ca689c1651a26020c00b83d901353aee13c8cef00fd0bb6224847a8433009417642078432149c1034eb98c3616ca263c489081a131a75bc0a701ca04ba75ac04d0041089e156822703c9131e26e84c69d67333c3994e498e66333c7244e538812394a758c2591d5f1ccc27a82769d5b160413d4ea7805a3a9a755c175015a3712754c4170b293a9e12380849d4b104c02687550782055422a84ba9d4710540b787cc9d430bf415d4d418822350274fc45f1cd93a7602380689d3709044a3415b807a056c0474e99822a01b2401c15510053a5e00686f2901300344044e958816011c1e14e938816109a748c16d19793a3e2038039083e19bc02e4e8d8e2a1082216c04108593a2e1cb81b49d1302c40b181389d0f0bec15d4e85880a1082741c405194138561ed8e14902b16341f984288dcb0fbc40a42b583d2004c0e182b50b650f5e2a4830b07ae1b94350865f026600147164e81880209340434e5d89c239723e5c3c90759019e3eb87cb00cd39fe22288c09a5b0fc46964e7d87fa0f9c2b184a69ceb102c2728426901b39d45f884e5101939ee21c8e109cf3144c2bb4e7782de1d5273ac40716c2013420286f317e939ce138819e8c4b03ac3124d9f87ea367a6ccc0511b3136c60278db09cdf39bc62e84cf18b139c63b186709cdf13542698caa989f054c0a68c4e9cdb122420884c08d230f2401c84070ce219d4667866d0122023c02e8e4f01ca0d840f982f30d2139ae0a587629c1b00e42038e0d00b515ae2b585ec9cd316042104e67880a32d2732c589084519f601c84071a0219f47274909809a104c1e04905896e03ac2174903920624141d589089cc70c0c1cf4e61839a0cea72fc3c90839397620684269cb7164c2a242ab86060aac1cf43bb87ee0eea72cc37d0fc9036e01880db1caf007c0f54e55880e1072729c15f1a0129160a9807e91830fdc1d948b5915a22d41d588c0928f0ffc043432d90e610644364327911a228c190889686470cb419183271289250e0528e45026523be02683c2865b23bc4a1832d128d27ee4fd82a7148933266648e4e9c87034c7214e5188a200cc06e4e4f8792016a726c4070121392e4ef80391355355614e82a31aa93926389841e8ec7333466784090ec5391e35087189c8b1a8433b807e9c871754160408d8072023210ac35704da07cc10a4e41880e024a71fc407083d37866f0841e9c7b00e402e4e3b8b0e389a021c04300d538e62c3842085ef00e417b475d8eba04ba254c675102e1bfc38a83ad083a10e426684a389460f6c2544e3786e209926abc3f501051b5612c82790daa1b4c3648ccf1aae37ba6eec1411bb907ee0a1807c80cf019c03481fb1bad180601186009c6b103c2134e3382ca33f2718c793084135366a681389c5f19e403d4e2d8a9208e26f0c79b07591afe0068017091e04f46858085094a0db41a18602842b0bbc10a4601880237822bfc06b08de0f022bbc57707ba15fa10ac2150d7e0e2a2ffc5ff0c020fb2715c3f707d919761d383c90cb90e26026841319e50d661ac83889c530fbc3f945578aae1b8a713c407083e1a1c04845fd8bfa0c5a712c58d1c470fcc2124df782be121c6fb808e9c432c5430a849e8ab70f442ad4e1f886e36122efc02d0bbd38761f18e1b8c56130470cc3751a691c366ce8c988dbb06ec0dfc1bf037a1c32154c2eb039a0aa410886c10db9378e6f18d1e8e1b084438685009c2f05bc0d94e1587ce15e2709c48f0941384633183ac8e1b1c3435e4e0f87ce1282706c66f0839382e247813c8213047408482e49c1305a468f4d718a2635c229ec5e10a7936162bf85790bfe3612703c223047e0a42702c65b0ce9380e20a816f013535466a887128d0f1a1c38e47479c021ae635c87468cdf19bc38e4e0183760742663ccc700f537fe3c9807a89eb333c369411381e6008409e84f504020db40e282e5022608926fec40902ba024a6fdc0031bdd1b1e3638ce89bf312540c14df78d0e1c426e1c2571b85339667281d082f32fa40bc809a8927124c1f64df589fe0ec26f9c46107811fae1d6805b08721faa24dc48909350b7e16f81828f971f2c1b887d69be309641194def8a9208d26d2c13d1b4a04e26f6c22903d50c16209804707860c141e04deb808e1bca6e3cdc71a1537a60dd800a8b9b129425085cd0bfe16ca6f3c04d0de5181e0528dbc86df181c1b78d349bcb0ddc1474de386da04f26f0c2450109377e28485190b65377601c8da10cd619a434e8ccf0db5376e05e81d29bb3136c24f4ab7843a2ada6ebc11f02160b926eac3fd09b61284223843f1b0e0fb26e9c5490abd2fa604d8be919e5374617e82be9b9f16542a24dcd8886361a5f4c37117d1372e013804119b93726056813c9b8f05d46e2c3ed027a182418c4dc382aa0282220c3b5076e14142204dc1854a074a6dfc2e50be615123dac159090e1ed26dec159090e04ba0e4c1c90cad2c5e0a68d691b411c960ba8b16885f10bc22b843d05861c926ddc5c90be6348234dc69b033936e636f86bb0429045e08b810705c933662a4823919b201f26dbc155011d36d66d7819d1b671ab43414d19804a) (ReplayFast.packedGroup 6 0xd4614e829f06a13afe151829f02793aae2a2842b1d2f11dc0364e858c0604f20bbc41502ee026a721c48f0f211bbe03f86ef0665381e0b28d0b002e026a6fbc40f0fd937c630e83f3091e139425247e180821f826d4c3e70949365e6ff8d9389a23a123cdc3ad0f36108a6bdc3db07ce15f236cc0731d561f42087c1670db2043a14cc29913d135662c789b69a9f38c403c4d23882a05bc04f4cf9855a004a664c3d907c615f25e7c521179d2f0621f84a6963f179c07982e48a7b179429e4299871201ec33c865f052e0a6412b82328cc7198c1d8479d87fa18743ce4b138566004a36dc4091bed0bc60a086da831f063c17846bf87fe1afa547c3c919912a1e2438d969287051c4a1457f847e15fa53fc58f1c0d29b62008ef68bb70d9c691435f86be176a248c4911b51126e1ff849a94cb2c7c1d74a5987fe3a9a526c3471625289617e8e4293d303244f44a0787c615ea4dbc61d0aed2686121872e8fe71a3c20f472f87fa3afa347c79b075d15fe1fe822d0b1e009c6ac851303d20f8c00c857f0a8917e61b28e628bbb123c25243fb8c1e129a1e6c48f1af50cd6205881485370e1413c42958c3a3bea149c65f1c59058e114806c81eb011c68c8115004a02b46c78d9301aa17746908ef9052611840b180f48527011c2ee872f03fe179c1e2413389d604440d6411382ce0e440d840c9866a29dc1fd89d30192102c1e68815150d03261fd89d3026629b41d3833514ee0a6c14c80c9140e17e41fd89d313420a4c01b8039136e102c74a8113144a050c3f68a3a82270f040128075015a123c0898d0a81930fec4e9813314da0e9c19a8a7705360a6414a814d02a6051c51d8a65144a0fc4274848f0942129421c861d150e01ec33886750cae1a3437f8037007203246fa89b701ee019452643cd852e0a6466c41338266206c4db413382661e9c503413380720fec4e9829b052e0f3451d8cdf0902123c2448a2514fe051c099840902be353a1e6c14d079a1a3c33b877e8cd3122426f84a0866b0fec4e986730cd229642038715066a2a1c5e08a8f14da0f244db8deb14fe1fcc21084d119f12a3e38a8335150e101c54785830842133c53f8d259d2e34a25e0c715066a2a1c203841f0fe7160c547433587f6274c14b8299066a151c7808238866b34943348a59066a1fcc1fe8bc09a4b19a42c78a5899f31d4451d4bc18cf21adc2bc84f9178235645264bc185320a540e947f387f63bfa238c3a708e119a61fd89d31e0237c2330c407074e0a6c14c80390792107c330871c87f70cd41fd8a7707ea021a1fdc33507f600e433443fb866a0fec334c9b7004602021fdc3fb140e101c19a829b053233e453683a70792195c00586690e26368472f8a3b099a2f021fdc33507a700ac04043cd85360a5407d80c6866b0a6c14b8299052a0f3452c8335136e00e41e989d3047a09145268a871c5a1b2c35a865b03a60e9c27c8cbf14d90f4e14d8297053201ec33c86710cbe195c1e98238866b0f3452c829705320fec4e98335149a08fc7814335879a29641fd89d31c5e0f3452c87f3150e0ff47828a65052e0a6414a86b70cbe1bc40e98239046613e42a38257052e0a542c785750c1e0cd41bb8d248fe70a6414a8f070cf21adc0e984f909fe29b41fb87f29e0f0f3452c83fb1dfd3c161e68a5907f6274c14b829904863c0e5438e2d1e03197c71743fb852e0a6414a8601047a2a1c5268e2d07f61b2c35a81d287f713e427f8a6d07f61fca1e6cdf10cbe19e41e68eff80f6274a1e6c3cd007226dc01b82591be233b436980231dfe29dc7818a4d04962a1c2c38f0104ed3c0e14a8df1079a00dc01c89b700461b2c35a8299039e3c0610480689dff008c20583f5078610a42978068879b37c432f86850d960a6c14c8733079a196a6f8c297053237c271ac3f109ca38d277ec3fd0c3a3bec0bf8dd98912376277dc48f094d3be61898167026d3bde12680849ceb0fc473a459187e6164421447e1804a1f8266ec02719b93bd62068d2c9de7164c3724ef19bae01aa3bbc0410eed3bbe0b68ab69ddb37fc2104eeb8052338a71fcdff1c7d3ba620883ec8e9b1c4c66787150d921d32773c13907c2026a772c6b50d953b8e68387149dc333447294edf80722f0276ec0cf00411076202841c8fe31b643f84edb807236ba76cc40f1a593b5e0aa809a9b8f00446e34da7815a123c6d38d1e8c0f050430347eb806e1faa76ac05900060742372c40b1a59145e28b86e49da7083c42a4ed189f20eca704c4951c113b3e2478cde8a23144473f43b787f214441db4ecd87f214441d94d2987ee34a2765c3ff1c25339667283ae9ba3083c01c8dd09d93083c747441d89a21072763c45f08f53b16204808e9c0b00ac0424dd180ba33563348ccf0cd61b2466a4cd384b2334c3994db589d610aa6b5c15d1b69348e0d28e6286870d0c6b54bfd8802021236cc0511a451a565fe815f1899184e2fb861286d717540698dd086b30bd40c542f181ca0bc434a835884d309a436c431d863a0dac1454b1385f21d662e78d2085ef101c17b80788e1f33b4666823704660f5458945eb8bd6184c38787588def1b8437b43e580f60f946fa4cc39986074a2fcce0500f5176e2fc85da9ad300e46b4805c9d6f0bec2e981df05810f3e1e7812e8dc300f401f86e0873f0d9c1cf4d618ce2)))) (q (q (ReplayFast.packedGroup 6 0x117c01b8db709851d163a2854918e213fc663807b0abe19d430786ff076210e4529474580b60f247e484ff0ea22c0c2a4807b0b061d127e4c75115c53f1e28f8540844f139c379841108be122400c822702e2130a113c00d044e36c230dc6170c362c542d9843f08ba300421b8fbf802e0f02572c43915c93da627483f1094933ae3088560979732540a98bf096d32da40a38b5a95cb183c529c4e7094529462668e5487a32c0c6f28af487230a7414f834c80b72e3402d40f987c20f6c214405b80b60f441c8818704d61d447df807b080e19c433a86f9199e19b45728a5314a200e440c805d19ea1a4404780f917950e4602d83d11bca3e7a0c2c11108923da4316405b971a0f4402d85811c7e32cc3a885811c7e139c0c28c951d1603dc40c8af4830b1604055c6111f71016e3a882231f5a0f440c384e7015632cc64d807b1c7e19e46c58e110ab21bc44f48a9316062064348805b02a6030c1bb833a8157139c3a882231f5a0f446f28c9519d604440188d0d08923e5c3d681ad0722005c05586f3030933ae3088de515ea01ec40c805b1c2219e41bb86f117e2054c6754e8580223a126f2c5831c7d0cde0a5833687a30f445c6c5931b691ebe086806e87a32ea43d78751171a160c1e88a6509fe2e2a3d7cde50b022ea45da83d10f5e2e6c11d886c8f5f18443d74de59f8a2ea219bc07f0cf21bc42e3830b04ae379419b4fc5976a160c4574fc3815a3e5a1e8c3d11e193f062c185609f7f1be46394b8d95662e347dec4ff0cb93eee7dc886d0c2208ec64a481980f620646d1410f891e3a240874fb980f619e42648d10962708ec589410f806201d42478d1f015a043a7dbc61102961eca7d6c3971f593ed61108d2e9f533ed40da405b80f600e43388675199e19b402d805d01ee08247d44fb581de06c266cc15301860c8402d800319b11ce639c807a9f6716cc21f845d08f13ec62038dfb80f619e4338865f199e37ec0484faf8a921d0a7d6c23b0521172e7d585cb0a893eae2a2854309e2147a7d4c1b3051e055412b808c8e1f05540d745c78616052c38785c68e9f111c3a74fa7809a0f027d2c14302b23d1206dc3af075a13e406d40df8006037a3f5c0170fd53e8e62c84ff18793e8608a80648d27112406c462d89ce1124251433f83620d8c19f860281ff03fc31686929f3f1be46384f9d82aa02627cdc11109ce128c0d78a4d01b13c662478f189f3317cc1834f978222112406b4f95869206ba05cc0b900b53e4e3928cc09f1f050c7228f8e9f23134c1c281a08537161414d4f8f828636f27c6cdeb19193e2e27381ac9f13133c5814f879bd63c2a7c2cdeb19713e0e08f8b1e8eeb04543ba4f77880a3dda7c0c2f905c9108e20f8423080a317c26a8cb89eff13e46c54f7d8b123dee26a842299af009c66b4f798be611f27bbc4d10f2d3b9e21c8df49a273b9c6894f7582220352773c00d002205947734f738bce178c2624f718c1e10e42514175822205d2771cee3083d3dbe1d38d069edb0594685422586d60afc2e784a28233009c08c8224843b087455b8b1f1ed7178423e4f698eb203623f7c041023601923dbc14501f60a9c3f74743875e1d0c2af41b7836e1eda7b3c60f09453d860a287f70d561a747b04f6586d234ea2aec44902e9037601880dc87f70ffc24783fb0ab93d2e2a48f4a8637182418d4f63828a3d861858ef89ebf1bcc62f4f5d9bce31da0f3c48503cd070e0e184f69eb7183c6884f59806e1bca06dc43901b5349e17d8230878f013422f83c691df101439dcde715f502e605c86568e6b104c47744ed89da349c39d87349eaf30bc656848707ad3d5602082189e933d2438046c78d8e1fc2672c4ff19c91c262a48708954b2a9409641eb853a0a840f54f538b120a6a5a4c4d509a22d223fbc15902e51fc62a48d4682eb0acc06c4173828a1fda06ec0730fa202b406e817302ea1fc27a8c405168d3c6e2098f1a9e9f13fc3a3c74719c13d3627f8f49899215247a48ce09e9718442ae4f498cbe1adc700826f1a8d3d1e2a48e010d731ae42af4ed581f6181c351869f0d6e19b476a4d2b8a9234aa7a2c38509a6067a7a1c2a706753d061ff8efa9e7f053c0d14f3d82b2121c25d4d5d890e357430346598dd2196279dc2ad19293ce6247813a9e6f11942534f35882601341e185271c6f1d5471b83889e670d9c1cd40678082008c0334f319e5e128430d8b149e5f1294251844716293cb60a8819e8db3123c36c4f2b891e3722794c381033d3c9e0a8815317993c9600987bf052135b60088d6c83db0a7415081ec942b0c2c6174323864627f40a38a149e470acc1a9c39706a53c861ed83e70af53c7e0258be89e3b01343aa816b17d13c6e2f285e7009a0f1a78cc1650275012611f858f0a26088c29e8013053a012278bc3fd0aee39f42be4f158296054c55a4d4b82ca123c685813b002e3c446a54f13986a133c61d4f1184c205b404c4f0f872e326a024cd5f0092097c1308bcf1d230e641158290809333cc04f828d00923a42409c10d102526de12189b69e1b37fc20f4f0b98ca133c62f4f098bca0f1a6bec3fd1af93c1e1fe857507ce127a503c3d9140d1a3e347841c9e0b1014781c4870dc53c0607d8da11dff00040634cf98b1e39e210fc21f19f105e620a804102f13be6243815902613bde020802519c5) (q (ReplayFast.packedGroup 6 0x15f670a8e1e86f72c0426a8e54861f18741fe857c85d7163c6af41e78c3a3c5a070c0e1045a079c2c98269885601b423b8f7f1cb5088614685f90521079e07082691b960384134804b044216fc175835b192a01fc33a86ff075e13ec27e83ad17520c3c03f86770d5a19c466783a717e229ec53b81631bd610ec2a480f7195a05742048daf0126066c371815b007e09741bd81e685d70384175807b102e1c5420e87531f0916fe07084d9845a3a62175c04b16fe3794632426989b20bac67484ff0e0619ec03f814d0286054413442eb85d6197463884d90df201ec40b87150f7915662c98c7086b73c9c64a422181c208846e5855906b6088418f85bf075e1c0c33d807f029a050c2e5865d04d22f5a2e5c0e11eaa08822dfc4ff09f2038411685bf0b263aaa2dfcc710ab30d6c07082210df201ec40b87150ea6372c63f435b81c208846e584d884430bac11d80e10442009c6c584f91012338a134c3af0e02197c35b826885d7038439d85530752164c116842b00da172c2ac42698d8e15240dd8e010e86339c71685bf05d619942fb835b04d21dc23f5c5e50bc2150a2accd8b0ab222ba39dc6f918e201ec40b87150df21cec3dec75318fd1cee02586f916e230f46f28c4283cb0a7415081e48b9711dc2e54711816616ca361ccbd1b7d10a620584288ccf1fac37945598ab222c232ec5931db1038677980e08aab138476344d98df2012c62043d1853a3e02186c07b102e1c543388ccf080e20640c8cd010322395210fc309037638b2070c0e115ea03841e884d90aaa1d5403d8d8b09f2087c64a815500f619dc35686750d1a19b470884390cba0c3453e8a7901ba2fc210fc2230cea1a34336823b1626004c152821f17e119760a8807b0ce2333433c865f037a30ba2aac6f901c231c226cc0e1061f012c62d40e181c20c3c03d88170e2a1d4c581430f81c2012c56d430d829a03ec7808cd9033503861e880e100f6205c38a841d0ea6379c65c421f829a3c02070c3d10df2012c6208f1b044603841c441bd861638b4002812c81c301ec33a866d0cf2197c32e84fb09fa13e470886f9009609ac12b825f04c228ec51f85491bde08dc00181bd0612017472782f304221aec0708c51061a171c3338c0508763cac5e940e1947e28f451d826b0476087c58982e517a6038421d8b59061e199a1e8c3d115ea0f44025873b17523e7c01c807b0cea19b402e82090dfe19e4378881901ee316c58b84d9051a08ec64a8cb302a21ef415280db17e113662c08fbb19650f4626c83d100961364554807b102e1c543a98ab289b309ac1d386f91022101c01c816d0cba206403d8e3f1bca1e5c3c682f30ce219ec2aa81f30422333c38886c3011e1cc4256819109b1062620387150e261c5c40b8ccf0cda01e468081891b45204603d88170e2a012c5bf875317691ef630887b387020cea3a9c5831ef51cee39d804b1f3e21b413e823b113a3254659838118b51cee12b873b1f622acc2c188af04fe21b239dc25702da21b413f8fc48973160c5da416d880e1d4c03d405b8c42204431d86411189012e5c6804b00b60e9c659854900f619c473b8755197205947828c3a80972e3402d804b08263c6c3aa83891f4e29e40b2816d02d6095c12f8b1f185e32f408483990be612e42e38f3b060d12e62098f1b0eaa0e247d38a7918e205b40b5825704be2c7c3f881bb09fe32f408483990be61b2c18386b51b81012e025875100b60f242c18de715f610142098f1b0eaa0e247d384b9137205940b6825f163e088c2a48ad302120e642f98fb7060e0ab457644b980b61d441d3875507123f240b282570a9206ec56984870da1012e39d822300b61ef450a804b0476325430885490e8613e425c8581066e14f404eca79013912e62a4861114521eca025c22300b6012c2c08fad051a325412b85c714f229f404ecd6d185d012e02d82230a92012c1d38a6509f2004c14e8d7f14fa28a42738bff013a01fc6178bf10ce2121c78184b90b751ef602d873b0446012c656805b0e76088c025858310da08ec78687bd0c22325a025c16f09c6348c025827d036135fe11188091e2234ec4ac4d6d89ce2ffa025ce0302de138c20a8d23001a00640258f7304c2079414e8109179e0e6470b4a2994f229f4273809d17fe2fc40a38c2e8e771d4402d85530752104c73b8f1b0eaa05b40b585490e7628a42c0858314f232f478e8399036d1cee39d8f5d1f7a32b250ac58314292f2e27f87429453299427f8c71142b1014786441b899e106a02dcb8d00b505a60b487848e8b331c2b044c3944e28a4172422784760a2a0dbc5f3023a15147d585d3060d016e3a2805b19662ea47da8af5007201ec33c86710cea132466786ff044e374c02d87451f6a2bd45d48cb3007201ec3388ccf0cea1bfc1138fb90b0219e432f822314fa29e41d384f90aaa15142f984c3192a06dc5e58a15081232b424484e30de61e140b88db0942b333c371808f02aa120464a84e70f0a32b47ab84b5095a3ce43b28916836f00c47e18a15185e38b40db8ec28987088c1cb823b0516202412b86f319ea10246564227844629f453c860f0c22325411d8f2314a6089c5f88439195a0ec42048a8709f2023c6178d6d1afd016e02d83c90ea22ac4581807b080e160c3388817199e1c5421084cd099e2bec24484110de6) (ReplayFast.packedGroup 6 0x4442ae40ff87e2123c2248d3081b706fc2c780ff045a09a417582c501fe06fc06d83370afe08b42c7826b00f619d437f83af09f226dc0c98c950a8a36ec63882a71115064e03d86750dfe0ebc27c88170e2a1a343388ccf0cf21bc470884390532101c71f8e55099a3c1c3078619032e08540a6841d09aa326c19c82a70676064c0cc8eff011d0ce66f58c78842b101c029833902a63104153833b127619545218214867337ac32b433781fe0bac16280db17e201ec40b87151caa3e1c20e84d51bd62fda186c23f06190b1607f81bf01b60b12175c75101fd0b167bf857f045a163c4db875106720b1403f86790cea205c37886ff0e2a0eb421c85451bd63a5c2c789b7058a3c1c1bd860f07160bac20e8bb1066e2e22175cb7117022dec26782ea87172e1c5d58b79054e1eca1bdcc9516ea2e1419b8c9a86732d6c5a98b5500f6205c38a841d16ba136c5b1833789aa0bae2a28941131a36ec0e6897281ff06fc21780ff15ea0bac07f807b0cea1bfc1d78e1101b603841d3826b066e2fc2175c0ff00f619d437f83af09f21a3433686790d6e384421c8671037e163c06d83a716b62ab44f289e3136e32540a982eb047e12a45c342eb87fa163c17585770c3215e46c3845d1f7e15f207fc1bf0532036c070826b06720dec07f807b102e1c5472a84cd1c7e19d437f83af09f219e43788e110872163c783860f15820e2c11f8aed02a62c0c57186551e850e2e26683fd1c2a128207fc07b0cea1bfc1d78e11074e0cdc07f437b95620dec19c81bf071606fc708807b0cea19b419c837b086208fc34686790d6e19c41d38b9b171612a60dd82a7017201560e7800100aa031a218c15317350e2e03d86750dfe0ebc27c8e110872163c1758e151736054c218437b81b62d8219cc07b0cea1bfc1d784f9037e090c6ac43378b8201ec33a866d066e19c2186c58f0446144c7928cf8858b05340a98b74837f3bcc0df85f9058a0c340708cae861b03842038797061a13542688deb196d0c366f58e6f18c50b163a881bf81b603841868339037e2afc56c877f102e1c541bd8ef315e506fe06d830d067203841d3826b007206fc40c807b1c2219c433a8ccf0cda1bfc02e83af05e61704162843901ee00e45e88daf0aaa2fca0dfc03901b60384135838b162e06fc62c438b94062fbc502838a867303845af8aaf16fa2c5c01b877f102e1bcc38a8bad083a3bcc5d3430d971a036c2fc80e1074e09ac03d8e110ce219d433686ff075e17041868af317de0cde40c80391c7a0bcc162430d80f6205c38a8e110872061c070826b1caa06fc55f882f136626d4266815309462bac30d8b010a46133c6a08af8837f01ec70886750dfe0ebc2e0866d0ce20e9c40c80391c7a0bcc0df82c58dba02e20dfca03140a1a4206dc4a901b610bc0df40ff861a384403d86750dfe0ebc2e0866d103238f41c582f3058a165c07f41bf837e036c2808f7f09de163c05b81b7066e325403b8807105d0cde2c7829900f6101c3388675102e1e5c7088ccf0cda1bfc38a84cd08720ebc78385c10c1e199419b82091c7a2b6c20e84d502b60ce457e4337880e1e5c33386c109aa0cdc56a46c1866e2b0a333c38b061a0cdc50646659936135456b8a310d21195e64d84d5099e3132280cf7f01b613bc2c781b700f619d437f83ad08720ff433481111ae214022e5c3fd08a6129c30a8d748a0306143d08f9a89df0ff42c782430c3a3c8473d84a6837f06fc254ce11087208b40128115176d06fe06d81bf085f163c37241bf837e036a0dbc3fd1e561f441b681b6837f06fc2c7807b0cea1bfc1d784f9136e205c38a842f095213bc55444a98952054441744ef80f6205c38a8b7916f6101472f84d9899e2e02254cc9516ea10745cb442f8b1e01ec33a86ff075e13e4708843907fa122420884db0f0e21b42178f0688630ff425388270ef210be2b483ec837f01ec33a86ff075e13e470884390b1e26dc08884e71ae2036606c8dbb08fd06de4db83190c06153c2ba40e387ce129a06dc4d901c610bc0db81bf04460384579807b080e19d43cb8e110dfe0ebc27c8b1315d610e426680db15b2135458040db806204443d684a301b62b4411ac60f054a3b0a0dfc0e104d6206470883a700f619c401c81c70cea19b471e86ff075e0bcc2e081bf0cae10c433c865f016e10f417981bf0e421cac3608501042213bc0f98234885f3bcc0708aaf01c6088c5d3807b0cea205c33686ff075e13e45898b99085e2df438a841d175a00c4333442f80f619d437f8e11087200c4088862d01b61eb430782a51d862daa1c5c07b061a1a42071c0e3036f164c2e540e38bf202dc07080e3036e2bcc56c807b080e1e5c33886751c22134466786ff15f2056c1d785c1067310bc22f88aa836f02dc070807b0cea1bfc1d781b7061a32ba0dbca371f4628e434840e381c2038c579826b01c206da10ac1cd1cc20ce410a835505de0e2c37b8090836f384421c807b0cf21adc2038e3f0b022b840c383a90952044406c82a50cca2934001803f007a073c34b8209036e237c1a5818481c7038440c807b007219d4708866d1c7a19d437f83af0b820bcc21c867101ee061c05b83a701b2199463781cb0cae10c407180fe8ccb205c38a8671199e101c72a84a9011e1334526870e8bf303845d945cb889216fe2728c011a59))) (q (ReplayFast.packedGroup 6 0x29e03e8b1b0cae029c13582d305920e6c16a82310ae628bc523820f10ba1b061c28c9a8ae701f458d8657014e0b2416a826b04620a7c14e857306fa28ac10788590642216a2b9c07d1636195c053826b05a60b241cd82d504620a7c448885d0616083c2fc8a10814f09ac16982c907360b5411885b10b4a0a744d489ab135a0df443580a709de22842b9851e8d2301f4333c26b1e69195e03e826b05a60b2452c839b16360a7c32b8a3314be0df444885f90616285a32bc07d04d60b541698f3504c601c401687b100fa09ac67f8f35006e0b4c1648a590736199c1e489a9135a268c1be86568ccf01f41358f3505a60b241cd8667053e0a7443f888111060c845318e3b13c1199e13582d305920e6c2d785a504b227744f0837d0c3e13ba32bc259110513be14f829d08a322244488329114d04b64dc820f149d048e12c8856814f21740e6888880fb296c0538a3d00fa048a093c0710259048e4f5812708a2050c0ab82d305ae048c0bd88228937030c0e94451824e11443338a23134e15f450b803900f619c46678daf1a4a287a228c4510d220a7c151813688a30b4c16b8deb03050bde0dd8430824f1b7416982d7024605ec0ab829f13aa049c422830b1d36298a0f2c23d005a0792093ce9b00e2049c096c0230cad049e2a48157080e04b418589ad1a0219fc09389ad0072055c16482d70f521b6c530849b13fa048407d88d6824f0c2c0a0812713fa341c6aa83a708a2297a096c157053e211203eca3d014e296c27786dd13aa27ac0a182d305ae048c0bd840702ae0bdc360824300fa19c46678ccd0ec6023c000812d061637ac53046c182ae210217bc14302ae0bdc16982d7024605ec14f8845061626b412188408ccf0b4c16b829f054604dc6fc8ebe89df029c51e8a5b048a1804277866705920b5c14f86c1016e03ec09086dd1bba169c4f0830b11b51b762fc8a268d831b041e985f913e11b0616982d7024605ec1e9829f13b6055c2d386c113f9199e14e85a707a626b44d2814f19fe1b744d544ef8cce1804122829d0792163c2d383d309de26b44d289ab029e1b7615388ec8d830c2c49246678c02199c6b289ae8ccf3594300824505920b5c14e858f0b4e0f4c2778a5f13fe048452482a701f62362311c2a1053a202a2fdc3c901b5029e0538a3c897b051c2fc8a0a86a318741a840a7814e01341aac6f3150102a6153830b110d029e52d82d305ae12ac2fc817f014e1d240548159144d02a6333802905920b5c090881f01f62822053ca2713aa001e243815909a210147c78143000e02a405380790ce219dc40b8ccd0e163c0c35687151df23cf425e85fb033e364c1aa863f0c461dcc39384588d230b5416982c905ae130a333c029137119963fc8e5e8caf0a841518d42870f0f243cb42e985d20c8437a83868bf3123c75f45a78c3a09341a8459187fa361430c85768a1f143c6be44ef844608fc28984ef19f115f61e480e08acf02b418a813c8abb3cdc2524559855a0e4c18340b388ba02ca050c72505ca0984050421587c2129a0f2c22303c902ce0598214844b0bf4112445b87c6136c22d8e1a89df004c2a2861905fd047e1fe811e89233764248810a895313e473f442d861204fa1eac3ff00e61f642478dc682ef0bd410840978b9e065a014cdcb0052025c53880411dd500a604b804100e605dc0148a6e85230a9c18588f882ef0104775809702ee3bdc5f54177812e05dc3ed8b3e82ef025c636817719fa05541ea8c551b1a38cc1488ca087ab053404b842d04ae103c03f86790cbe1fc42c88ca482ef025c6368177193d0a4668a8c2682ef025c0bb875118a905de04b8041029a1dfc33c86710cee205c32f8ccd0d5a1c541488ca1082a05dc3eb809b184e095c0aa87b907aa351a148c04109a2364c2c0822d052201b407b8dd7033a097c7ce402980521ec2221c4d5084110c615381d28723054c1538cc300fd025e04b822d0ff5025e04b89d508261d541c48fa700de097c1308f828717160c5a743239386270417242918082098404c8367051d05e65448a8d05c9047e30e85dc812f025c207822d0b2601b4215846d1f4d042e30b8eb8812f025c116806d0ea2372c1d48041023e042c78d84130eaa0e247d38be906e211bc2348efd0b4a3eac13f82810721035e2f085e50b3a16a47e3409781ae0104116806d1dee1d446e58077023e042c1c5825f04c209541488281012e026c20183d907c205e4218844282f3169c69c409787161d44116806d04c201dc6e580d704aa0a441408ef7023e0aec085804100d2004404b84ef0ab212a41d2832302fe05e424487ba89530104254455980ee155612a88268a03195c64a44ef8ea2010426d817f0953123c09e8ebf0632169c5f4438b845a01b406b8dcb00ee01041c58098886313342c084311dda0d6a221c3e107b230043e984a4886301fc33c84c90b02133423984a70c1e1c8c4818e31192a10c462c8381196110c62c0855909fe1582148ce6305210e2e2ed82550511035e020822d00da1d44039858f08261d541c48fa706e203bc379846f08d211b40bf854507fa123c1f68567093d02be22180af01ad0dee78a8ac9028e2aea19cc61d0c590cde1ea823885d700e46d042c59bf204f2134cc4f17a205445f14215887e10da0dfc15f17e50666244878482cf059c1898f388327) (q (ReplayFast.packedGroup 6 0x13040f081f5040a1ddc2808847112622cc0c684b318051dde4c689891262262c4c785c11209081610285cb0a02201c267841909a2240c44b45cb919222dc25b884a840b325c40385cb116a081459e45cb8832225c426818d180507d623c883f03ea20ca067c2fd057e033c690836b053a08fc1fe85cb1c2a1284731846d086e1dda2e5c50b1cc60b7458a85cb0a351c7e17a80eb096e1c7a2e5c46d0b950f6e2f1836907a10b161b285e504060f420bdc13702f5081664b815118a504de16281368403080410281fc86c70d8c73181a5106e0d8c1ed8d1f07490f6e1f083da907f20fc455890d096e245a455c4b30962243a41fc8e511c612bc473483785fa0d8c15f859f063107f60688edc804307f40104539805a355a24cc53908550f6e1ed849889af117c37984d70f0920d61fe8e1289af05c426b483199a236ba3a6cc1d1b5d1cf624788aa8e63101c3a68e3889af36646d8847d82123de217dc0f708f907e60ed82fa804307e401041f5832a32e441f863d1072135c0fa8c5f074213542c98cac89af0d2441341f5830e065441f8cb90c7a20e429988350a722094296883703ea1cf4398882f106239fc26b8475194201b41e48afa906320c44ce899f107526760ca899c933f065465c883f0c7a20e4299882f106a39fc1d58ca0933b32e431c883e8c0b18143134999880201c4208897389b612244b9473f89fe1cca0c0c4db0912117c37987851cda013c0c0455f87ba383a11cc5490376157c39f8238932f103c1f646958d2a2dd2455c40b07d912661d28319015a1264455498385b20b2c11845638ac60fb24bfc4490cd125ee0a187630ce207ea4bcc367073913766c08ccb1ca505a6271849502d1109626e840d084925ce22f83ed0a9e386a4b0c11b1f1525062238dd888830f6c220493b80da01a40228dd68883124c220492b800a376a492c401049a381217dc2fb0eb1240e1858c06834f0d9c0d3818291f324ac4b584b712c11f4e31089990fa62602343c41d0d0e36ba3ebcdaf0d0e364a34dc1590d35188631087d682273a6c089430585420c12476c4491f351b7678d86dc81eb063c07a48df815a378a25ec14d0979125e1f88e5c8167125c05948db847e33e246bc07d146922c60538a74915701d46e242b583d60ad22e6c3e70b99229e01c88a1841e3ac2448c59308550bb627282ec9113083c03d8cc50cea000c76048819a8a01e243ac1650ea921b60198111089a1eb23b5c15d0ed5218e20380391aa2397a42eceb30e251a6e30384d1028203ec34d485b808e335a42cc11b02c5143e107805c8a07140c2874857841e38f2422c41f0cde368a411c3c91043101c2c3874d083d207e1f185748daf0ddc36b48118072203e03d8eb30ce1202e40786828163013c05883c101e6342a3fdc3f1081617fc712861e8ff31f4c4cc87e78fa61f9a3ebc7f913321f4c3eb47f98c6e18fc31889828fcf192c4cf47d38ca218ec3e947d78c6e18bc4bf47d38c8e2672399cd5b076113d612c84f50e6513ce038848f09ca02cc1f686bf0b9a13cc1e147bd872a06d22b3c4990acd1ee60a68d490efd1ece6868263149a18b23d8c45d07811ea627883c28f3309646fd4797892a01d47744787889638aa3bcc14b02a62d423bbc2dd05a63612327c64f0eee25e431f89968eef18f432a89848c9f1944327863712f51dce2a684f68ea7160c64d474399e60dc404d46dd88263c72089c48f07fe139c3ec84a502263a12349c0391d891a46431885d04e2215a32bc07d14d1188e01a82230c45098e0888692825f1a74097418f804a098a053c691014e29ba054c40719e9029e053818f0dba0a74009807d0bf20b240c28a0914ce289c0548a4e802708fc11185130025063e32b818e8e771874251472b853a0a8c0158f748e47100467d418f831e0b5471b8725137227ac3918a5a8e4b0f244dc4723880e00e472442a180e60a841518eb4831f063c0068f350e42195c03d88170e2a27ac203842106aa133c54846578cae296a390c7db13a9063e03e818f0eee27aa0c7c18f00fa098e08682a3053a03520c7c7db0e42275416a808b05a6098c18f840700fa01ec33c86710112333c52d82590122024c01b811b00a601ac1048cf104ea16240c787990f611c86053872105420a742898dec8e43022c3ed82d505a60a7412782630fce29544fd88668e1f1d4403e46f780523cd21a6c29f053a09041a646f587fe19a236ec24306a10d361cb834c80ab000c02a46918a22029a054c29f053a02a2053c2d505a60b2416b817880fb01f41358f3500fa073403e80a70cf2022451e8f531521029e03d80a68caf1624548457380c6018401040a7814e275227ac4f504e9073612c89ea824713542688cb8814f049c053408580460212053cb1b00fa09ac32b80a7039a093409189ab135e26cc79a858713460e6e12c8d2a824701f458d8657014e0734126826b0246292452583c91e6a0e6a091cb1b0cae01f405381cd049a0b2416a826b04620b5c1078123146615cc3a481208ae70a74151882101f627fc01580d4824706ec107826b05aa0b4c1e48f3519ca098c09189e6839b029c16482d500fa09ac32b8231163616c42d2829d0ae626ac42a8867039a21d42d3851e8ae7029c16482d500fa09ac32b823116363b4c52483c90b4e1a44525839b93be392c2c382591c4d) (ReplayFast.packedGroup 6 0x1e6206bc4a919c1034e4478321113503461bf84ee819f19e433184c908723d9c2b040b586c2039436f400b8d9206ec683800b025638b2034c3c90169018601c8a8e80430184068818d0042033c1a2833d068e0c7c17e84a3144a034c0908469034a3ce40c384a3087e077c2e9829d01ae141c2d985f5108221a4413812506221bac3ad8069118a231c43082f50b6e17b2034c35d02c2217c45d88bd05ea19140c540618236033c068818d068a0cf41a3831f00d20da4251846900c1045660a814717b901a617e813d019e0d1408a813b03520acc01081e303820cf414e8069026e005c66b406980d224ec02281f1038906a60678345104d04f601480630745045601082fd022a34f206bc5e30279034601080d71d6e045401080d705fa077c0d480d104360bf406b80cf0042077c0d480d1071a3adc0fa85d307a216a40ee41f5819e0d1c1a284730042035c29a80ea83e307c40a1814713ed07c64f9814d141d07763d3851e83af163c28f41c58646271c0a089be81d7038c39740d7819e0d1441380cf068a0d1c43d80d7031a033c1a2887881af033c1a2833d10d203ac067834510aa17dc2de80cf063e035c18886eb0eb60bd42f640d7819e0d1418f81c501ae21f20e2c0cf068a0bf40e2884081d711cc0c680cf068a0cf449a895d12920bd42fb80eb12be18bc0eb40eb88e6033c19e834512920a5c0c6895d0bb20c7c17e83db08da07140f8895b12520d7418880eb0cb1075e23980cf067a0d144a4818d12ba16dc19582c50ed907161b481a9097e075c18b81f50ace04820e0c021022a3ada0c6c0cf068e11d423b84a282c303ac25881610d4e1a9439386e908ae1664188413b805a020206bc5bd0bee0bd431785ea80c70d9c1b2836a80c321c443d886910e6018c030887d0ece12bc1af40b5880e2112031c6450c6625aa030c87b10d221e42db86128043035c08a80cf068a018423b834708e6035c68d80b503820084247848903ea1234682846d03b9008617e8063045200842b981fd058102d606b80610352033c19e82fd016a04ec26d81d6816b018426d80cf068e0184239834501ae0ee402981f508ee11b405a826b071a08b42a085e51a7606341e885b503e221ec43c887d0c5e07144ae895711f2258c1d58ca2838b17a43af8757124624d449c89371a1e088205ac0610352033c1a280d703ea0d1c2398d1b05fa045423b846d09820e8c16082d906d2168c2d080b5038a15cc0eec879108221c443e88550e3e21ba0ebc36709da069a0e0c48f091602d20c6c2fd022a12ca06bc0cf00c206a429982fd053a0484159847709ca06346e7829d05fa033c03081a9068e04841598d1d08ee1e8c0c68533071a150406b820107a10636068838d050e07fc29d40d193060e8a030c533019e0cf41a382fd053a128c51280d300c2048421f847508d206941c78f39016a03440eb81dd03fe06341708359077a13dc79740d1867a3ce41c7834701a206361ed83d1098a0812068c397068e128c2ea829d01a23da46e740d183820b841f38b150a4a13da030c0cf068e128c5128345004e018410b80d0827b3dcc1024061819e0d1c2518a25004e034c1a2843f08ea04f41f4848f091a02d4030818c827b033c1a384a301a611d421f846907b6289419e84a507b20f7430682b51f7e04f215ac027019e0d1405a83df031b063415a43df87be018601380611b2114ce0678345068e35ec0f383fd08e61292296c02317f913b601483a283ef07dc27644b389660b02260c2290967202466b42058bc2179c1028a21150a1304259450185c23c7a260c4c10a02049441986451079140644d864511291306425864510a112ce41d8899024a213a237c3c91e190ef61ef802086b30fac010431186ba0c42195c32b0c250b163ad8358819f033c16283bd0f7d0dae0208098858b033c162836b09450ef608883a086bf1d841af43638c8a18cc48f42c583520e8210ac3d904290afe00186d0851b1344398428388121e62102c5cb040a214c2578848844b326c64b84cf1929081625884b3117d07f62d081c483eb06940f4c36702fd078631c892082ef244c48a862f122d03460e081e8819f033c1b583df07d21284067836b07be03441f482fd094e1d6423b81e081a30a143c040cf819e0a1414082fd01a234840e3828704d60dac0bb846f0a6614b440483c482ef2154432887910de07cc0bb82f50b7215aa0c6c5e50a8103462e980cf050e0a1417e80d11d42089440481a919ba0482068c5d306d623042e485cf0b4216d4067828705020a142c08363016e034415c8f2b0e92128c0d485db1cc60b641b481c5104e164c2a0828d1d3a0e240fe8181006e0ef410282c5192e06341e48a9d1592050c56b418d972a1f5c62540e387ba038a067c36306d60a74067859d0b9e17242e9818d1d423cac3a481f50a8a0a0c41341f5894606a42a281f505060d9c1b485770b7e136c236828d10fa0afc162875319310b1643d832b10d10afe15f89670656252a15fcc9719360afc49984b713210afe3178964851b201c64a4221896e1892102c92712a62564482895483eb32f42a2418d819e17240f040cf85fa0afc08882fd1a42033c0f0846f08ee06320f0c2230a8a150c0f082c5051906361b182fd1a420dac60084a31aa6088c2df82bf0f4e3cac05b85db1cc6187c1b4848d0442))))) (q (q (q (ReplayFast.packedGroup 6 0x85e03d86790992035e2c380d6838b0714307861d15aa2b442c18fb8838b0714568804b1596111452941c5872e090c10b4115853a051c6178115029a051c3a88c04822b0a740a381c5022a3cd4151807b102e1c5415942b589fe37d457285608567161c0238deb1e2610842038d02854730e45b58589080e01ec40b87150842133c6f58c3285431014267821b80f61e4c71c4115828e071460b81150b06306a08ac14700f6205c38a8c1b028e02dc37b8b65080e10842678deb022907b6697816b82d63bba0e2c153028e05340e28c04831b10e40c641c5983e154c05384e707fa187425283e1050e091a08ec14d028e30140f6811d1bee2db20d8cbcf02121ef208ec1ed038a05340a38c0502a602dc50d8b69143a3254273824709ce287450d8c2d1e6a0e5c0258e8b03623ea4610811d19be14841f0850083db07140a68147180a054c05b829d192a07b4609821b185a287450d8277050630aa10dc0390f3a30ac204880e83db139c50e8a1b01160e5c15081ed185a0ff430e82430f3a0a7c25183530b420b04512821a83db287450d804b03da3082150c4e7143a286c11d82a1185a012c61083f7006a111414f850d07750a861fe861d0a3635ec252429f8c363cba14ec14d028e301414bc40b0fd90a4612c8cf0850f179c118c5e5077d08862c6840b1c4507160a38153038a307a0f6c01919bd07160e281ec80330fdc245848d17aa0ecc2278018838b05340a38c0519be139c1f084451182141427c83f7076a00340f783c10786179c2958f3108fe071450880f7111107b60a68147180a08840f683c9142e286460884e7048e309403d88170e2a09dc1188c2284ef139c24484d6846310141188e3880330f841f38b150a46006427b424787fa18746b78f2f094a148c1f08773003300641e14231899e30a20f6c14d028e30142738221028e05346028f3500f6205c0f68b6c844305340a38c0504d60e5c0e2822109ce08c41238e8b023a1b72123c0db16cd08c603d8671199e101c01c88191006023a110c3c9184d086e3d081ae842f0d4c1a7858f048626844db854f1d6e0c72102c2cf0596060a100c201129e18bc4a642018c7618d44b441ff92da2544323896a82cb187407540999eda059400b809883fb0fbc1d941f589b6060435f86f283db101c76f41eb88723b420f2c48f0fa2237c0c1406b808e01aa097ce5302be121c052812f0cfd078e1f384531b9905fe3a1817e83bf172417f41dd8c0a06542bd41cd880e2c3a0e2c129031604f4519829f097a050c4ff8f2b142d04f6094818b053a077c0c581290bf2285c0e68a6903ba29ac04f813d139a051c5398583107104f60c581290bf2285c0e68a5b053e0a7409e81c502920a4452441df84c627fa0eec18b0252154c0538a6907e6027c214418d89f2198a0c5c161031605840c641cd813e36d20e2c1e514b5063653c8a5b00fa012c4ea8a5b00fa1cac1a681e5053e063452389f90bf2284418581a9829220aa0c6ca5b00fa0d342a480f9013e13fc0dd818d135a0f2453286c719ca160c12b82091e1e0a3a0c6c0f90e4a049e0dd84ff0a9233a45e58ce70e020ca414940f981f205840c640f981f2029c0b08a7881f303e404f8ef514b629e403e804b0e4103e609380f8831b296c094870f14d1049e3a88a5a81f32a0403e80f902c2049c4e740f980fa29e40c68a5b05ae00a41698183013e0a7c15180f9027e27ac4bd8a26831b0b5c52d802905a6060c04f829f0546235c4ee8127008e271407c813f0432282c54389f48253206c0948161813e1b92094ca5b0c46293c094816114f2029c03d86790cbe1fc40bcc257071105862fc816082df334434941618252058416a82d305920b5c14e82a31ca205bc261814713b6349403d8ee1140105be4d3814713490586094829d054601e43388e5102c2268c4d387631a4a26c20b0cd29001a28241aa8a2709ba27aa094cb1b13a9002e05281bb1a66002c32d867f0d96023c0948e2c825700e409541378c421fe44c3412d882a137c0b787d481a314a439a409f81a229e4053807d013e160409689d5009601ec5378679102e197c38a813713d6101c2108a91099e3494540413785420e2401a82570fe2293a096c09f01a229e403e834d14ce029c2a985af0b4a0a7c14e8a910c3e184443d888f11360a1419084ee81a3164c04fc18d0b1a034416982d504ca0634207809f0b5e16c42a8807307e2265c24782d709121fb40bf40d194b607344f5818d0b1a14a4068812d024e06a47148a8913aa293c53784ff02c104b64dc82d30b5e063469a80d1025a275403d8671199e071467a81df011904b6169858d05ae0b5416481790a52160409b8cbf025a293c7a78a6e839b27ac0e681dd137207740c685810072078c13c8277152204b41bf8a6703d6275403d8671199e02446a08409150107ae1fa8ea683c700e416985af1a6a1b4c667808d0122077e0aa8409098e2a020eece95031905862c08161151107160e68a5a81a314bc104818d0b0216bc2d282d3059214d42c681c514b62a440ee839d0c3e034453341dd94b6077c0ee89d483bf00b412381ec83bb073467841c585aa0b2474a823083830f2474741a9804e07aa0d2c37f04f106362ca85530317029c53c4161998e338209ec657069a297a09bc02d03d504ae6678e4c824b101c7574121880e) (q (ReplayFast.packedGroup 6 0x1d3c22e8437002e0f12018c51301a6187400981db00620d542b4861d0c2a007427380ef0e9e30046b9403183b6144c069861d0026099c0ca81c70aa60cbc0ef81e1006232541bf84e7114616a444f41e181a60654009832f0bc215a4289861d190203bc1248d09064e16a42c941db8a26034c30e861507fa004c0ca85790a9a076c1aa84e70e9e157a0edc32f0bc2077c273874f0b3a384c1128d090ad50416138886a806316240fc88cb110a0414298888d03ee2332010c45105c9004e11f80d30a26088c009853d0b2229fc3df8031004202ba069c8db03c232441b28c9b0a260ff42ba854d0a9e0f9c73c826704de07e40ed80d31c860c6a0f0c51307fa15d4302854d0a9e0f9c46d836503c209be1aa874f094d07861df81e10b2507e634885b103f209ba2d8c8a304da22122c9c4e70b390e962c983a500ea0fb22d7c3d9103d16b678d8f9286a30f2434742a98b860aa2075c35101d5142e0918f0a83c319240f040d58bce0352142c3490509070e28581c289e7102c279420184da08020facde703e9037678d80dc89b3136421b426f84de220a2d4c6550c7a22a22d2c4e712ed168e43c887b0c5e21f22d0c8cf11a618bc468459d913e230c31f88c885cb36c46f982e4877f228c1df88d086c723dc47a863911e10cbe19783630ca218fc46a4363919e18ec46941e18caa18f44c341ad835a25e40da417782ee0d8c0f0891c88a3179c784432f9146229431b88a881a711440698325065e221a195c64f132a264c31d8976826f188409b87d30656190c4c2435d86ba15da2ccc41d1c8e3d8a2c9c60b063115ee01c868680ab1adc34680548ae70dd42fe456d837609646b0456b90ce21a4190886a8acf39c43ef412b80f61e34786867104de04aa2b0c15d02a2062a2a1c37f099e1f0a0bfc8890186075204dc17f0135150635586a90d3a333c3ae4219808e08621cfc8fb040a0e7a29ac51f0a670a9c295c14f11f514a67398e408a4b093c2bb42f5854e054c17a4507822a1de45ab42498492141a19bc30b066e250a17ac2f50195141e1fe848f0a0e15d2290c48f1a99062e2698f28825304a40c544ef890e13ba28fc3fd032e175430c84a68a3705541848f388a1b0934397432382ba0c8a283c6190c2a1c446d2418d87fa187414a818d0ae914062b68f6289df0c2c4a144ed8cf219dc04486ad072b0e1413c8dc3033d0c3e2218ba485df205c38a82ad888632a2022c151029a2f92021c229004e046c0328043008a0e5415682ee852b0ff414a424984920c3a1d7c485075d13660088e568927153c24941c38a9a070a26bcaa100522c3a1f4c3fd0892384c1f4448d8c4e181424683ec8987130c73f44c79f122bea262c0111b49130e282829e885b0e3421644c188862c0a25fc44319450bf641a82fd11fd12f61538153019912ce27388ac8963133c65444af8a222bfa254cdad07fa0ce43f083e88887160c221435389f20d4a245c3fd09ce18746b7857488f3160c23bc4cf023911d65dc8bbd024e2eea239c4e7036906c627381b088b7160c5fd44578e922f82229ce9b0e19113e79a8b908867052441c434b86962aaa214c5871dc506fe0df8bc2883709bc71e440f829202940dd830b0cb61a7c3ff43e992fe061647687a103090f7e2c48b0287bb2e6c0938b8a87b70e841bd889c877b10541de43d18b12329a1e7cb210fa22c721dec4db09121eec6ea434587fa0ef41a243c384b206921bdc37b19220e0464043c187fe01c4244841507d90efe31a88d286d30da428743bd8c3225021a2c3451b0d0be617c82ba87771bdc5d943b9800a10c21d7c54b0e0d0e360088b2486f70df436043698cde39921b3c5891951025e41e809710510d961248e7886c3095c2e3435f84523a621aece151b4902e62a480b884b7096412d4311899e06943e0842084b70c2c243815f1b2a19fc34e86c9026a001411941cb8616029455240b98d720bda02ec7150e261c5c314866d075e0eb402e81cb017107660a4812e820713645bd40e58072101c3898717199e19b4048808f1c7a368c12e825b01ca040a078c74119c103be188824e81ab174421940ad87a601c424780ad0056372409c88df0306081407780f11b1e076406a435987fa0a546d3407f822a01fa159c5e705650d5616882dd07390d4e55b8544868b122c1a2434d87ce3872169c14305a50b5e2c482d683cf09340f3434b80522bb2195c63f06550c462838d768333136c0cc420780a2081a0c5c18b06210876117821c868f122c5e043458b5a116a19ec3dd0b990cae2c087e6821f17e408743298bf22ffa191c15f18090c766528583193d0a1614283a0862f0dd469b4311827a195a17fc065049d0bf62ea819685eb00140e742ef82123e62169c0050006333466782d285c30b3c37342d9808e0f0216bc583191d0b56273849e85a7055c1e742c9880a106a162c00d0022117421b83e107810b06642825917450ace2f0847884e720c43bf41f986ee1604139869083ef170c0fb4105869607e2010c10500410a763b78f3284030d5c0f982ef1b7107fe10081fe83c7179c7b541819bce06020e2c4ff0e89051e3088ad481d7187439781e301d504762038eec822b02dc0a68147180a047414e811506f62b340e28ac700f6205c38a82b315a2048479a8aa685671e745678ad5080a0a8e26785890841) (ReplayFast.packedGroup 6 0x17ec03e8a4116fe2b6c2bf822d188203a474c8bd301ca314403d80e70cf2301435b80b3020a13e417b41058a7e151429185f11afa16cc30a85ae81cb187412189a1136e281c2a7825308ba0b62024c01300fa31545d18c850092324c04ec56102a22202024ca7107fa18744d089b70a9e0d1c1294013809232b40098875009202740728c97020a16245a38c350e4610cc5fa4105809202746468d9d168d03967408b46813b0124009809d192e30d40bc85c6813b004c0828f3480c7139c697811b045e05ac03181b280df1c4c164404980260124037809d192a0dfc0728c71021a2d0c6898723185e2fc42438149054e0c2c3ff86ed0665043664a837f04d60ff4086811915e9043664a8a7d14f204f40868bf0827b054c52282a70cf219d437786f10d1a0c2419d8f190c1e30bc68a80a502aa032c3e7843907c20b5208cc20f00f619e402684130112034c13a40e580de004c273851307fa29f453c807308261cd4484852308ba35cc6be859107ce15a4223849e813b01bc53e8a7903bd01be02480130aa6029c26784050b1202740378eed01ca046468987230fb604f45768ad308662b0209ec589079222ba08cc4050b12133c776826b13b22cec1bf87c51542043459d81c7163a0a9c2738d2f1d0e25d2072cc93167e0dfc6898c270616225c3cf88a280df162420284cf00de3bb40728c691662344c3918c0f08662f6a072c589080a133c1358cff16760dfc0728aa1008204642d2806380c60e72072ce5f0e360224026841304f2034e12b8cf280df16246368cff00dd02760248589080a133c7408eed03ed01be7768b3e8093004c09e806f193e32240728c95009231c4069802915ea0e9c53e805501390126024801281cb004c04cc2431d221b72037c013099e10140e1806f01ca0e9c04c8c8103562ce468987230fb630645f0805515d106ae1c381b915d10436409810d045e05ac0d5836a8373297409e81ed0ea902660e38013011636740dc84d716760f2404c87b3163902666ce81bb0116135c1d382a719ce13e402a8b211c0e026478c8d5f068616ba02ac2a7090e103c18581490ffe1a8c02a869e8373004c01481c7080a133c1c38aed03721ecc56041b9837600a44dd8a450cf2197c273833706522b4a072c405190a367459f807b0ce21c2c43a8ea5090e309a037c013080a133c03780e518ce07e41c381b881cb101426780131b3a03940098029070e012457141f999fe2ce20e1c13d020a29740ef41b98fde2ba2072c049166101be642804918d9004e0728cad037203940378a7919122ea4009840918e21f6c7408af5192a00e4107837f09e9069603d8cef034906e6072806f14f2327c6448ba91686004c2048c7100f619c466781b9192a01ec3388ccf0cf2197c0dd82590b8e08cc049851b185d06e620482590e7236542a3818d185d03960378553014e004c0dc80e50fb632846468c77175e2bec2c483c91d91039620284cf0372154c053801300de1f6c0e1858901ca2e8c5c58ab10792083c3cd87f3087213e40f38543173503963ed81c303f208941238589099e139c0ed80e515822bb4153837f12ea0be44bb42478aa6029c12689250a1a0594072854f0a9a08fe4dd874e844b16243ed8405114e2bc20fcc405099e31b457183c90072217473241c3899e32145c98c6715d2218c0aa815f01ca1f4460c41b980de070c0fc40e7854e054c03d86750d1a19c46668ccf0cf21adc05280c70196039c1d581d5072206e434b41f98aa6029c6468b4715062ebc2c4807b0cf202240ef83c3192d070e2a980a7002601bc0e141df8c3a0ff42738da90915070e20284cf03be070c20284cf03f2162408e81f71676096418841f793b207da0fcc405099e321459c838715d207e4640807b0ce2139c2548ccd17c236040a982a705fa30620fcca5d03ef154c05381e189ce091a0efcc6716622e2c2c4811c83872e4c58785891dd9039620284cf074e0f2401c8e5f06d201745f0406f9b3a01bc5a1806f01ca2cfc5a384cf1ea22c3c0e187511541070e1d383c910c6397c01c815502be01741e740e580de3d44135813d00262cb459784cf0ea227244e58b0504d62a6c1e480e51cbd01be135813d002601bc6388751195a2ea4082826b027a004c0e1416f82de01ea0edc4e707d1070e64a83fd15ea139c03d83e90ce219d45f88ccf0d1a0a9c0a984dd0d2630bc0aa8e130fea342a069c7b317e101be03785fb01a61d4457d40d3820a09ac09e8013099e17ec7e4875115622bb427383e915820a9c0a98a8705fa2b4a037cca1020a09ac09e801301a631b4649806f0f5e3a845f582a702a620a2069c3fd15e22e8c6368c9300f619c433a8ccf0d1a1a4c06984e702aa0fa47098d0b17d610e405182a702a6032a082c3fd0c3a090c790879081a732845d18af11ca6309a009ccff10b2004a018c64f065600c43298641133500c6195864f130218e44be40138026034c30e803101df139c1318111056206b2018c51d0a26034c30c861d0c2a004c1338031192232cc08287bf06aa077c2b480ef0386139c0ed41c38c3218542d98b150a26070c3a7845d09b1077e43282591769041630e8c910a26099c0fc8209020a15a40778b4f176a32a454a8b0317f609241e481151ad1076e29d85e51f65041643b810510c9070e30c86150bc214c40e18b150b66))) (q (ReplayFast.packedGroup 6 0xa345884119880a142c10d40a381463cd45da40a39966028c09088231545028e42c80a2821b342c0d786d70719028e6598587014503b6616840900f638bc338865f199e3af43b140e98812121c0a280e880d708a403540e98a8205ca073c4ff1e9237d2072c0ed06e20b7a06acb1b103603945a680e503de39fc27c8b0101aa31f2072cb1b103603940f780e715462ccc10785871cfe13e43a340e7842e039658d80e481bf03dc06f40e583de206c73f84f915ee2d1463980d5841e1e92065c4ff19c102fe01183048147094443b40858bca178429d406780323b342098786800f1444000c001195a028c0038013009202141bd83a1000232342c488a28093000465680670002001c051801300fa32846468b47150616241c280e70091019e0008007014613546468b47186a16240a181fb1a9e19e433b8403080e02243568baf009a0e52003cd9d000232b40008007014613540338c970702325c2478b4702a201e433b86ad1e5a068c0aa80f70fa22fd407d8afb008e019463b82a70dde08b4216406784d604a430e8243134226dc14a8067140e153c2a680d50461028e000801318bd019e1358129048602fa003c0010026317c26a8007192e0e045a38c3503f619dc3568f2d02aa055c5d783611981001e1fe826b02520004009861d048626844db800702ca0d1c2e88d87089207c44e84007800209ac0948007194101161e487f2800f26dc27c8b47150636241e480e515f500060098001000e019c0228085192a0e841bd80a3091e33fc3a4851f18e214cc5f8408787fa021a051cc9509a632247b08c2e810b18742d380a30bc2032a022c04500ce001c00080130109032e16882dd0bc60e8c09b408589a6322453c8a7d16860e140428c2f019603a403d80e70cee32543568151013a3cb40d18ba902aa03dc3e88bf101f62bd402082fe81d30ff40ee80bf07422542065cc89010a30bc1c28a7d14f2134c03d86790cee1bc435680e7192a0e840a8809d1e5a068c5d4815501ee1f445f880fb15ea0104485863100ca2a6419d40bf87fa187414a872f0aee0d1c2e88d86810b3e946a281fa80cf0ff46cd80070002019c64a838109a62d0c0a8809d175200a457a80790cee1ab479681a302aa056407d8c2f0fa22fc2033ce9b134215342a7824304d604a453e8b4301d62fc43a782950f6a30ba022c001193d001e000801318b500060008045070a001c2c4826b002601f40338f1b01460122033c001008a0e14003858904d6133c0098e810742364c38d871d01121abc033892f033e06840be8205015a33fc15d8f5312e202fc12c8b6080cf05640ae8b6d173602b45b0814f12150116009800700021624135807d1482028c1d08c5106fe228a003c0010026001c2c4826b070a3cd402240498742228a022c4cf1186228c17083a11eca069c30e85a111a6213423584b71171001e2c48405099e108438a881700f62ca2000c3fd000e1014267801300fa01140248b3914ba312400080a319020dec042824b00fa297405183a100e2312420980cb0e6a019c29385231212117423584651afa140c2a286191a4e175a065c37b113d02161e9808517c22ba407d814f0cc9028e03883fd0a1a187412683e3068e140c2bb40019892133c5c9815d10c62ba40118a6d19020e841bd852d0496319c0008be1015a05f460c814511c100060ae814f054e00040c5404987fa133c03e80490146366c0458405099e135c1e48e5f06a2043438e84f916761abc1c08599164206dc58e80fb1e7d028e267804900fa028c300824507a6032c0748ab115822bb40ae814f07020c340c58ae30d520a9c3b18ad3091e006c28f839f1a1503a61d383fd080a397c1a8871309f2333c2bc8edb0a8e3c1400d835d16d9032e12286010a1a26dc2a7854d09f205941a8823e8147133c024807d13b22c3c0ae8863154208b42bf8b3101ca3a6459d8b1d0702053c153819f00031aac35486ad0d161acc66787191b5e1074001800101960eac2184049874e0ff45948601048a2b6c1e98bd300922dfc2ef84131d02310462883d500aa3012024c3c9074e00e472a805d0bbe3102022c3fd167e366c6424007808a01cc03b8405099e004c03e800700922974624804d0826028c640837b02a201e433b88170d5a1c540c581a31cbe056407b8ae9183202cc0328503049e1642051cc49080a01f40748c19070e121c7c781590b762ba40518dab17c1012620284cf00fa00a4024810d00f60e1c33b8aed0d5a054402684131dae062a086c02900e6187412189b7140e13e41a889bb009a1ec42814049870e2b6a003c04500e60ff4267801300fa31546428a7100522bc40038413184e012464986d9070205445f5807901f62002024c3fd0c3a04344db4045802601f40248045172631244bd8c1901d2027464040e994ba039e14a8447087e361c0c640458092133c009807d0bf6039c07481190afe08b40228b9b17160e040a8807b1d3219e4338867716c21bc466686ad054e0ccc303818b03460c245b6815501ee123c1c6813e808b1014267815d12f604f404e80750fd631a46d680b3008a2f9408280791ac61ee427c867900061ccc35b849a827b027460f41199562027457640e987fa004c03e861d048626844db8a0707d603a411687eb021b0d1c28140e98bf62ac44dd850312f602cc56940e781b6) (q (ReplayFast.packedGroup 6 0x10a047ca7104ee32845d18407194a03cc6368223011e324c1cb85490e72095c113858108ee32a2047ca7104ee32842738039080e046403d8c270cf219c4087865f199e2fac047815302aa152479c8309068238b400486e3095a12d448b40f3994a29c413b8ba30072101c079807b0cf219c40bc865f199e023c0aa821f1e710146028827681e700e40e388ed02aa019e60e808e801b003420b812900330fdc78d841300e600640338735121238ac29185510bfe1572006cd250019003e1fb83b71d9a003c22583ec806b3074729400d882e04a401a84170252018c0b387a7015600345d78b6116fe13440a684b91a9d003673f84f91a5200340f787a7088a0fdc76781830a0e01e433c8675102e1adc3468715175e2d845c58b6d173602941538bb503aa031c2c18057059102ae03180ab01e6317c03d88170e2a110c65c40f39a52003422282c5002207bc73f87a707ee063c0798c1d02e1063e27c807b0cf219c435b8ccf1db62f4c62082f718a102ae694800d027a39fc27c844507ee154c273807b0cf219c440b84c90e2a006424f80ab1972183c7e040ab999e39fc1fb8d29001a11140c18ecf1ca6307c05581a5084106360a68d4e82cf105c0948b0f168e058e2228d29058a00340088e7f07ee018c0c6816301e605c4667871302ce0e2c2104163831a00e43d38b3b16522c742688162831b34a40068e7f0f4e11141fb8ecf03062cec58e81d9164106162228d291cfe139c162818c806b00d41fb84451a5239fc00682c50a0a145409e810b030904f62f3813c8307139c0c14035831e14445a58d29006a1e9c0d282690aa90696694803509ce0954196418385660a7c60087a881e7123c77d81391c160db40c182e301e6042c27883c4831f018c2888b4b00f6205c38a8421099a111415980190fb906362848519088a0fe41598e211bbd0616253821508a22c520b8c3230d25059e5a48b27099e2caa0b1c0fb029e35aa09fc4170b02160c0b9411b882e160416b8172821b101c5c940f5863218241d240518bca350200ac4110de6117c271828700a200540b8847d05c902662c78098802b104427186f308be1e1400680150c56110204fc411013d03b6484809b88260134230845f0135027e379845f092a005c265836f027d010e0008ca8803f3154649804d082621d46798361184d004e02187db003e2ce404f801f002632442c08deb172604742678c8c813f007c6444063880a069a00fc85b1e6a018c3ed8f35161e004c79a87db1686160404f8259003e1f6c5a78deb0fb627640e68b470622078459d40638026018c2c080ed1bd601b2076c06300f619e43388ccf0112004c2c0811d04b2390413c815506ee13343c140639e6a007c6598c71002616040dd8299175229ec148807b04b2083433c8671034a022432f8ccf192a09e46a3823319a61e741bc854b0dc232b43758d950ee1010e0218013013e018a067c4ff19d5018e08d84e703c6018a057c2a702a6031a036cbaf00da2ed2055c4cf1cd630ea021c4e70236004c04f8961036a0e3c69781c301e61df200fc5950027004c6b3801e8027007c0c68deb0025007e40d801e804b101c2028b0a803f1f6c00f80250086113c59b818d1bd6322c26782d70239010e0128b390dee007c0c680251726160c08e84cf1f1900960128b4b004a1bdc00f818d0b1237ac0218bad00db10142678eec808737ac2c4811d099e32d2012c025167e007c012818d00da37ac79a804280db16246f584771941010e1508b9e804b009400f818d0236011c0328deb16623d442c48b47099e108438a87890c520ad2012c18d003e0a8403d86750dfe19e426485890236011c6f58065056a31da00fcc890fb6009400f8f35174d007e01280ab031a01b479a8585003e139c4f189e5173a3ee43078a53087202bc5b489110e7e19345c3890b071e010a057ca53087227944f1816707ca010c5c340ab9e6a2c22012c18d1bd600945a08cab01562fbc3ca80af185a04547228d80815f139c6f58cab0812046c03d86790ce2022466787ab021902ae5a08deb195603d40764025831a00940558b430b0a37ac08d84e702c602bc0dc8bed17ce2efc20483a700f6033c24385570ce102be2c281b7015d058e08d84e703c637ac023848f0bf2059c7448fb90c1e294c2ee83d90d32058c1418c9c82c70d4c067406d89ce046c0d6830100d902be0b181b2804b061400fc18f02363a6401284e71f2e18b42248775015e078c00f810b0abe14dc29884f6830b03d40128deb0116046c035818481572d0c0c68585015632520e1c11b043a34ba0dcc58500f6045433c8911011219343f241b78b0a0454488891911e60d247ca890b0ae6190448d41b396322f9c0e28bd6831b37ac0c641ab880e358a0c6c7db0319069e2038bae831b046c0238065169e046c27381e302e612a42a98cb3014e077c0318c9b176a32e463f8bfb150e0a9c0a98c3b091e147c48088fd083223fa0bccba319422fac5438c2682cb321c268844f02ca320a0b9c0a3192105ae2bd8b0682cb0574431413d8bca0f1206ac3c91dbd033e067807a8147028c06a8ca8823339ac33887de814732ec6598cb90146046409e8587080a3cd41d38ab307921524214841f1bc2121c38a843916de1e241fd413d823232cc4118b0282331f6c051ccb31e6a028c65c81191656) (ReplayFast.packedGroup 6 0x3060a58ad281770ea42c78049160502b620b812900a1028655e8adf09fe02e204dc58f00922a8a04ccab10ec62bea04bc15f018901a600f8ae8808b0264096401f803e002c1e483a9082e025c79a80a1008602ec04d813f008a378420f85c109fe1c4c38b8ccf0cda030405680d5007219840e080691a02389c0f982f304221aec35e80b50586165c0b38a2c81ab0ea402183c9082e026c09f841f0e2a1e2402284ff19223cd406a40c180160ea400f80970142010c20b80bb013604fc23740bb8016007c04b80a10086324479a83c90176030409f80451bc2107c27f84390e2a1c4c3c48ccf01aa00e433081c100d2340471381f305e6084435d80b514ae152472983fb142503565c18a591e963202060c3ff0792113c64584cf1caa218c38a815f0c52305c1e683ac814302840fa80bb8016007c04b8c911e6a043416b846f1671028626f8489003e324400580971e6a0f2408682d71bc210e42518785062e023a04dcc4702ca322a04bc01f00160f241d4841707fa025c02180a1192200042c08de10872026c04385711df5026e050809b082e007c005809701760f2402183a9192200042c08de10872011427c81e702fa0f6c4238b730646311205dc3c9082e010c1d48c91000216046f084390175026e00583c9003e105c04b80430752324400085811bc210e405080bb00e20ff420989091cfa0fb4247809a8177251c2b88a52815b2cd40b58b228143007c04b8c8d1672010c0058c91099e0e1a04bc01f012e105c0948a5d0155025e00f800b0792025c59c8c4919221354033810d1726062472f409789120ff400f800b0792137c3ce8c81012e2ce45f0815308e210e424f8615011e38640cc4099882a0e241b9826504060f1a04bc79d19020ff41e486691c1210e459c8c19029611c2021c405191900ee24483c1082a03ca00fc4170252007c021803a80c30ffc24787d9098a129201dc01f082e04a401d8413009a3c6c039809880bb133c259405b880a32e201dc4170252002c00f805d00b600ec5a583c91eee399c1c384d5196d00ee20b812900c215f45a383c9083a1c5431483ad0e2e19b41a884fb09fa13fc20284170afa104c0268f1b074e04a458e89d713a603ec34d8da10876152402f8b2100761cd4383852712121214230859b01421b14173821080c315f41e483a7168e0d4420e84ff0e2a1c4c59886290a920eb4782843901ba2c8202dc06118c2104c02683c91c0e1b747888389059a0e6469d82571696139c2f9806f1166016c64c85c7187101be2098f1b036101862be83c900c221d45944061874e15245908b471e0a01bc5a7405d9bce007e0c18d9d0016060c00f8947048208f41e481ac803f060c6ce80390366060c00583c9003e1a1c65a805d047a00e41e4868700c231da02ec3d3027600e41e4868700ba03ec1758ddd1c1a19ac2668629075a10e47658c3300c2302a02ec03907921a1c5f9806117b1007e0d9818300160304120823d012e31840568bd300720ffc1e483a7003e3104247805d09fe395426684a50c1e3eba056c3c9015a112409388630cfa133407b80d8812f08f41208039080e0ffc1e483a719f605e408984e701aa0eb421c84a30942183c24081b51ede326404b8c0d03b231d204bcc99054e025c05d8de8836b0ffc1e4817919f6044c11e8241080e06d46808ccf0e26107c22d8bf88183251c0c1401f880e0f2460281270cfa340433f8629075a33a4060801e824f0c8c34a8c5d024e30fa0dac1bf075233a423a815f17b106ce005818303ea0f246ce8e9b0dea137c6a984390f9618a406a81ad87ba2eca06ac40701a9060e00583c901b6060a0c8c4d10205060e0c18b0e80df160c03741838306002c0c8803907922d1c3438b28834f163c09741918306002c1e484e7168e2d3c26788ac8307002c1e480db0322105c09481a7161a060c0d241a78016105c094818e834b0ff4208848901e61e5c0c04191801615f458784170252002c2be818f93b2023c26d81990de6117c1ba81551b6219f42f982fa830726f413b4061880e0f2427f8ce900c21bec37f8ccf0e2e06420bcc40707921bfc314871714a203520b3cda1087904be0248b4e80330cc40e9400b80160064574410988c60cf2055c27703e900660058c850032002c79a40199636002c5c98d25001600642888c8e8033006420b81290155006620b812902c62cd2005c01900162bc200ccb1b082e04a4005810900322ac2084c00b095e002c3d381091542101c56d8ac10efe205c38a84c08233134408e41098f4e2a8456081091d9e2b4a084ca87001b349457d400b8016003420b812900873a6c20983d501da104c1c4825f009a1d0c78d86dd07320424239400b801a2c6c0058d9d1949002e58d8ba3080e002c62a81191a02333c38982ac801700e420383ff1d36044c67d85df19262fac6368c27001605243bd401f978e04bc61f400d882e04a4006801f0085019e1fe841300cd007e59f801f082e31540b38ca50b1e379c0248ca882cf379c6508d970b0632a204cc58f121211742308503020a08ac5f4401f882e061c73b8e83003e328404c8ca90ce60c742678e8c80cf01cc4b94043801a2cfc0218ba318aa101c01c8067023305540ae81991941043e40b8715061d03ce26d87bb0689023e26d8e9e8087105c094800d167e29c413b808f0b1e)))) (q (q (ReplayFast.packedGroup 6 0x2bc4005801b1372003456d8015098d0036005801b09a20032005c01b00d223bc00b800b003e086c0074069803e005c005800f0036161c6ff807c803f006c58d8aa08037007c00d800f010e01a404b8b47161e27540b1401f81322c6c00f809b0072007c03480631636005c005800f0b0e09ac16080910cfe1a143c4808914b209e46498769064a344204cc01f163602a401c80988153007c58d809b802e2e8a034c069002e34940fa8a6f00a1026600b800b001e161c5d18c6d080e2282043c07700f6006c33c84c9001e005c06b800a80d3349400d404580ae2072007c017008a003c5778b1b001e011454f80170016007c0078045155e2bbc03d8671102e333438a806915f2017c6c98ad90f4e3b3c55f8d8115a101a60078045002e3494577400f808a003c58d8068801f029c0228069001e005c0058aa115f601ec40b871507be364c0c28ada801f01a424484111376003a03ec421080e2ac2034c01715e101160228b1b00d2007c0228017001607bc13582510fd22eca034c511008b005c652801b19fe011200dc0170016006c13582c1174605b459f401b80d2005c59f807b102e1c5400d8e83194212c4210401b8116005c00d4069802e0d9c0054045802e002c00f804500d231ac5d08259041e00e41e8812480d3005c63680170016083c13582c108022e8c20380391c9a06ec27a8eb10cfe160435986c903a2073c6a3823309f2151c1908579049a324a022cc6d17462cfc2b6807a803f005c333800a8037379c5d14017808a007c0348afb0036005c7c4873080d3007c034807d03ea2a8203ec01b002e04840224069803e26ec4dc8276808b007c0228afe80cf160c07884428037007c00b826b1e6a2ac200bc01700363a6c034401f808a0f2400f8067080e00e40438099013600e420383c91c92161c03e8a8d0155026604c80390152017c59487d7168d02a604c807d031d021e00f80670072101c02283c9010e026e02f8e48810f007c03380450792208404340998072101c1e4812a810f105c458805080cf011400f826b00ce161c1e48ea9115d01c6081819109aa2ec2033c045003e09ac79a8bb280bf09ac20b85810b12028a02ec59502e5016e1d0852a808b0114740805b00ba2ac4022801b15da09ac02f8ad3091e33fc57187491582147c153826704b221fa02fc01b00b62bb402e8ab1008a096c4cc8afa80bb0114740841300b626ec022840100e2154c053805d00b6104c0228aed15a60c2c39187cd15821e3c0d4405d891e021c1f685690a9a153c3a78efa808b016c0228adb1542005c03d88170e2a017457d83df1b2501760228553014e0692022c05b0aa6029c4dd81e100b626ec550801704d6154c0538aed008a139c13b8afb00ba2b040a98f891065011600b826b00b62a8403d88170e2a011457d840505462c0a02ec0ef03b5016e02d8e81012e0174031805b003e0f2467f80670132107c6f087150e361c4c38b86b30112333c336809b10ae017a033c05b19fe025c00f83c90132107c6f087150e261c5c21c86b3199e19b4033809b8e6e2e2a04cc3c90b122ed46e88c7e80bb016c2a980a703ea0ff4038841109120fb42a6849309be0d343dd810880b7025c02d83c9161e00e404c8b470d0e2d3c02e8b288133154c053818e812f199c00f405f841e143c13d805f0006073c0618b5706fe2d8a033c20f0a1e037c02f405b803e016c1e4807b0ce219d440b8ccf0cda1c5404b806716fe3df45da4067879201ec3388ccf0cea19b404b806700c60264237406793de154c053827680b7007c1e4807b102e1c54033805b0846162465c841d18c9016e03383c91c2210e403d86711b1613e4026841307fa139c39d8e13013611bc2028c97186a052c02d837f01a63aea04dc553014e3c6c033841300e60e9c2c085891972016c61d87351e06148c2a38d72813316245da40979c7e106c0544017812e01a400f800b002e2a8405d8adb15f6101457f8b031bfe110a00bc0971bce066404783750822060437980b1002e0dbc0bd4097803601a474d80c480df104c02683890e86097c037401b812e01a404c801f00162bb41ff85df07521d2400d8aff15c60ffc27f8ac1013602e435b860f0e023b9c77d40a19dca026a00dc3ff0bbe123c122801b02723694705836d063203d42cf85ab1992075c503409b89fe0bda04bc01f15da105c094801f00d2025c04c809b15b60284550815100f2205c38a8aff15f6101426040a195b602845508ab115f6027458140a187fa104c36c848f00ea0fb42a7854d1e3602cc3a78d7d0c32236c2c785030be2041474385d68137026404b801f15da2b6c6f38ab1011e06643b281551e56026c5508f590355026e0a8814f152d026600f809701362bb456980ed15b605145588afb01322c0c0ab86a90315026e0c0809780d2007c00580ad012e044c04d8aa100962bfa04dc3a907fa352c20b809b0752105c0318afb00f6205c38a8b030092133c7344097815a01a400f800b018a354c3a480a11592325c229834b15ba2aec2438405012d028603480c50e92354c6ce80ad003e002c05080d501b22b1455a84ff028e02e206cc405074e121c18583d71a2e05243588ab909fe06ec00c823881ab01a46ce801f15fd028657c80a10c222bf2062c0ad00d2007c00580c5154102ee20b80ba818b105c02580bb15fd) (q (ReplayFast.packedGroup 6 0x1ae00183ca80d3000c644406780062f9a032c00317d9018e0018bf080bf000c5e6405d8006327a024c0031959011e0018af48087000c65940418006308201bc003177d009e0018c2e804b000c6044023800630aa00dc0031861005e0018ae6801f000c61e400d80062f5a005c00318e1001e5d480038006154c053800b002e09ac0038077001a01cc78d84130e6a2424291845d0a0635f430c85f1088e175c007835f1d320adc2978524801f000c2a980a7001a104c78d87350a4601cc484845d1afa111c30c8503001e16040718d72801f006c20280030aa6029c006800700e6003c1de81231dd9006e0068413001e000c0398553014e0ef400b80070246002c0208bf5197201ec0a6858909d9003600b8007001600346f58bb50b1201b2007c017000e105c005826b002600345bf804118ca16243798f5f0a1610147764007882e002c00b826b0026000c1fe8553014e006c039800f1e360ef405f84130e6a24247a88b470a46115422e84d11afa18642f88447169e12342c4800708421c4c3858f3d1642123c14a83ed074215940ff401b882e002c00b826b002600340018b0f16fe008c5368b9b06fa07d40318baf02462ed41d0858908421c7435787f716da123c3a48cff0a3e2d842998b8a802f000c2a980a7082e002c00d8025002e01cc01483bd00861cd40918c91000e16042978d4f1d3205345f04017801a105c001801700162e4c2c78deb00022ed2012c00d001600dc014875116fd006e005801b00521f6c59c401b801a000c0058b0f0c022e4a007c417001600a400980bf16510036005885b001e061c006801b0006154c053800b008e162403d81a5043219c433b8cb90a162fec66786ad02ba0534294400d801e006c013800d008e105c00b80030b0200040c3800b004a008c536812307420dec64d8c7f197205740748c3b0e92123c29a8bfa804b00940014047882e005c001801b0b0200340008c91004f105c00b8003003616040068001004e09ac064800f0aa6002c091858b0e9608b45498cb91d3205745fd877f029a09cc3dc80fd0ce219dc3708ccf0d5a39041ab819e804f002c0018601004b006c2c08417002e0034097401b801e003400d81230239006e006800f080e006c012812308421c6c3898089199e1dac0058003004629b472c8c96804b003c2038b4702ba364c5e487128037003400d800f080e000c0058c8d167213440ae802314da1084640871d0d5e32440c5814f08ad006e00d800b0006003c0c38407082e005c6f5858f045a000474c850b031a2fea00dc00b0006180420b80171bd6069a007c01b001e00942c0800b008e01dc20b8003002e1bcc0248c64804b006c007800b008e0474379850a803f054c00f401b882e000c00b801b0b02003c006800118c9006e006800f003600940058023080e000c5368c5f1892314412c831118c900960078b2880370034007800b0006180420b80170b1e012459540038036002c00183ba8037009420380030016006c1358deb00be009c2108713199e1dac65a40258036105c005826b0026000c630401b8036002c37b8003004a01745c88407043237ac5ef8c8b029a134408d8d4e80bb0174005800300c9017600586f700062ecc012801b001608b4203877f0ce2333c0ad88170e2a19dc356814d1bd6000c029805d09a205746c98e41033e03245458cbb0402192c31f88e9032a23aa032c22d1d322fe202ec0031969009603480031695006e001801b18c1007e15380cd018e0eac00283908037002c3a880030016105c0098c468007009402e801b003e002c37b800300ca08a46f58e9900c612e40338d9716b9019e0a680711a9d0196005801b0dee009402e8003171613fc5da807b102e1c5433c84c90b06156c221405d8016009400d801f0dee000c5bf401f8016105c02580128037007c005801b0b0e005c6f58e8300ba205c38a8d93097d017603d8024803f005c00d800b082e09ac0098c548037002c37b800b1bd6005c0018025171e007c00d8b77021e01ea001c025080e1e64005885b004a000c01b800d027e046464640038016011c01284070116014c02e822d00ca019c03d84ff13d219c433b8817199e1ab438a815b088637ac68c806b19722a4c5fd815d0e9a0534001406b804a012c285406780ca0094203807b102e1c542218c7e80cb002c012805d0096011c7af847918c901760128407002e003402e82ef00f5017602e8479002e006c62b405d802e002c3a88c52807b0ffc2ee4037882e002c0098c48804f105c26a805c804b002c3ed800b10b6003403e8025082e002c0098b47027e2ca46c98b310e2a1e240654025801601f437b800d00a6021c048806709ae002c01384d104d603e41168025074e014c0ae8037063e011c09e806b1d3227a44eb80f7163a15246ae8b21169e160c22187d70e2a1c4c38e803d007e341c1d78ccf0d5e120c04981a104ae09741008383040e1b841638ef10dd61ca4189877108b224fc236893c806f0e2c0ae84d100161f5c6c980370e3a3e8403286af01ee067459d814f1639019e03e800b0dee021c59884ff001a00940338b4e812300345a3408780362ca203ec017167d01a63ed800a803f005c2028407173d006e3a8800a801f002c20b87510025000e720819f0006003a00bc81b0015003e1008cc4801b37ac005c0170036) (ReplayFast.packedGroup 6 0xcc74d8087004e00240074013801e154c25580a304d601ac02c80330026009c729867f03b21e24314808714b2002c15a807f96360172035c05900fe01a41ff84e70bba183c00785530956028c035407f82260162035c00f0812004c688878b0e6d01660008e7500f9013e7ad85dc8067013c031806b00660e145fd403380b2018c29c8bdb1de62f8403580331b3e2b02035c05901aa2f4a02cc0011639013e5f08ef300c500ce031820f1db61a140448ead0dc9003e01984e50442013c0198d9f15fe013c01980d5003a060465a80590066013c00e800f090e30da02cc033009e0354630400f8072003c019806b041e013c06a801d02e21a04336805901ee1a0c396840901f62fe41768cbb08aa035a035cc8f1de600ca027c001009e2d2a02dc3e1102901460008b38809f0cd4019c001006601f2025c58f01d500ce0078091006600d67408086806700cc6ce806900261d2401c820f0376018c15381cf0d62333c6768cd2806701dc6ce81c7030e3a0404380330e92029c034806306fa0a9c02d40339b3a3a040438035004d003e0078033012233fc01fc00100f900d6045826700d20df412c809a801f003c019401d8172102c143400f8a7200045a5842f09ca003c0008b4f052e13941f9861d003a0e8401a840d091202ec212403580022ca459c838501162d1c269815d01ba039412c896e8067002c19a8c7a802b0b3c16d804f0041003e2c685130b5e3892000c015001e000420684e1084e0fc4000c015001e136c0008063089201b4038845f011e06641ba8d99022e11ea00fc7a700c5005600f8ef3003e0864074801500022f4c6f58bf517f625ec04e8bc51be22f9200fc2190002018a00ac2190002005200bce9909ca12643ba4015901a2f843cc8bf8801f003c00a8017003e328402e80ff006a309a00fc00f002e00e4224801f0092102440880690066139c131862d00960a94307809106b21cec0778026806701243a68076803f003c00b844901fe007c61a80331de63232019c25900f615b46b085c70ce231dc1698c9702ea317a00fc00f002e05bc0aa8133015d005e01c800100c62fd41f884e502de1d340aa815f17a62f142ee833f1e71005600787a7002a000401a8bf4802b00040458015002e018c1f784e5088a384a00bc44d006621b407640158f4e2f12007c04700022b0457d800f15b625ec07f8ad2801f011c0008ac101fe00045608afb001e2bfc569833915da03042b3400f80022bec56087a715e20e9c0078ad312f62b6c02580c515d1003e0008ac101fe011a000ce75000201dc3bf8671199e0054023800f1bd6012412c8dfc801f000403b800f00ba1dfc3388ccf003e01246fe808b00d2005433b825d04e600fc0ae840902b61ab40a680930192036c03580430e0a134c00b86de803f00546f58046802f03f40ce4015802a01a401c800100ee053407d807b04e619c433a86770092333c666866d0d5a0bc402c8027013e0554046826d0335005600a800f00b900560008077002a022c06d80b701f61dfc33a868d002e021c00f8050802f005405b801700a30244186800a802f0c7c07d80390efe19d433680590ce21a340a6808b01b60e9c135820b0392005c1d582a90199005e00286750dfe19e435b8ddb076100561d380390002005403d83e509fe19e433886750d6e19b43468077029a03ec02c892b0391005600080770072053407d877f04e619c433a8677199e333433686ad05e20164104800b0092009c04f81551a0202340cd825706ee0a24147823b0b02021c3fe8042801f206c0238e7f0a0a07bc00583f7088a0ed4008800100f619e433886750d6e333c346800f00e201dc0368edb09220122007c3f7016e021c00780fb0151000614b801700e2000401384dd00a1000614b80150122144414b8015012201fc3388ccf002e05a402484090e6e01a42c780010085005603d829700e2005402e80c700a3014402440c7852e012c1418068802b0a5c00a81ef0015005614b86790d6e005c063805d002a13747678026818f012c27f83e500d2083c0bf4015809201c400a407f852e01fc056ca45010d01fe273811f00fd017e03d86750d1a19e435b820f054e017a03acd8700e9017e17a80c703a9005e02f80ad0ea20a5c00b40ad80be011c5c68ae880bf09ac14b80138026011a007c087088a0fdc02f81ef0766003c6c184f9015a0a9c0ea8057111503be761808681db1eb408381e481d30a5c00940e387ca1be410787e281bf16141cd4095890e152412c8d3f0da219fc04a40dd89a60e1449640d981f6057476d8db31f2102f60dd84ff074e1acc3148de903a602f46fa40d782ba134c25d40d587ea13ac74940d38216128a065cae901ce2b8a062c54904b2031200bc013002d031e21c84f903f900261858487081202940a486fd07ae1a8c0048292818731fc5818039018503162048487057e1b6a061c20f19aa016203ac0750e7902fe2c286d4814716043ca80a2817317e405c40a384d6028a05dc56f0ac502e61ff84f28163171c04340af82aa1f4419140ad948a19e433a86b70d1a02a625e81eb077202ba053c3ff032e173c2ea8efa81370c7c0c3815710860a744414099841e35e2001c0031009025e001835a8127000c53d4091800632ba043c003192901f60018b4280ef000c62d4071800629e2036c00314f9))) (q (ReplayFast.packedGroup 6 0x19c432f8ccd0022003402e804902b23e3c3038ef9000a018c48484610026002c11181bd1bde021c12b823b1626330406881e90515004e000800301c200a401a80790cee1ab433c86b704d613fc39f81d3198a171402b801d0336134c17440118002000c0a18ef300f219c46668de70092181c00f400f82c204a2006cde70001000e000865d0006004c03e800d00163a6c043800f0121003603e8013000600040088e9b001a1f1a009cd5300f9003604880010712095c3aa8155010e00ac01780070a92004c0068025006e010405087f0801b15241858487046e1b2c36686b50d4204c409a8149000a0034033870909fe0062009c02300ca05240e5400f8002002403b8029006a06ec1858e2d0d961a343db874900c5002600380268007000c03e4007800221d40008389000200241358ef302521cd4293804d082600b401085f300da005465e8de71a76242429180b3000e034c0858393002e11b409b830704fe0abc01d8012800f00041358ef3025202cc39a8527009a104c01680210be601b400a80091bce34ec291801700620a04181827d001e11fc2d18007003500c6000826b1de604a405987350a4e0134209802d004217cc0368015002e379c69d85230066003c00381370062006e24e801a80670004779808704d604a439a8527009a104c01680210be6379c69d875504fe05544a3804900fa005c0ff86031e56018c04b80ad0cee1ab40c58076802f3bcc0214009800e00041358ef302521cd4293804d082600b4010806d002a32f44848523016600a401a8439088a1124232874f08d2111c00b8d7d00fa00cc01c803d04fe00ec04b8008807b0e24000403b862a185c1a7403980020a041c4403380c6017403e85f300da09ac0948cbd001e3eac27c83b10e0619ec2ac80ac805b00041358ef302520b2c13085ac803b22040ce40179d360182009c001016633dc39a400f810a1b0a004c82f008a2092003c0730003002400380170002206c0044001800200e414b8006800301ac00384e51122002404780070066003c0008d9f00fd000602c802d00a200042c2803e800327a40008051029a01e401686770d5a19e40448053007e134c1c28f450536068c13d81f301fa02d435d8f4d0425002601a800900fe004c00e8539000d004e0098051011e00b40038b1b0066139410784ff01ce3dc47a3400980120144009cef3000d0026004800f00b1002601f80070012001c03d86770d5a00e426983851f4a02041f884e50bba21cc44f82850855003e24b800680130fc4275803f006a00ec0198009005a01ec2c2867909921adc00781110026020c07181930039004e18f80cf011a0072007c03f005a16140078f4b0105003e01f85850026003c008829f0b56189c027806b0b0a004402c8081022a121c2dd8155107e00f47ad84a2807b11a423381af02ee0d241b14009807a011c041805b0011011e035831f0022016402384ef0101011e009800f0a42384c21a844700e900f619c80ff04c618b40418235010100ee01a87a700d6004c0078517003a017c2618082806b022c71a8046803717fc3674011892e39dc003400989d217ba001c74919fe000c03b800b00c600d40088d65011e3a8c3ed805d004e012402383a700a9000e04c8035002200f40348245012a023c04980710006018c01d800900360e0446e4099806a004401e8069048a0254038831f0006023c750803b00c60024012801b054e0e044a240098016029400487b70d1233346de8048812b00d40c3800900a60c7c1558035063e0be40498063006a002c15388d88127002407d8062807b00d41be8011007a000c416403d84d6061c18f83a0802300d418f848f007a369400887d8807b023c7a0803d08ca242201ac3350069023e19a8006811b13a4131844909460ae408087fa801300240234001800227b2045c0011561020e0008b9a810300045b6407f80022c3a035c00116c101660008bae80a300045c9403f80022ed201cc00116fd00ce0008ba2805b00045d9401d80022e2a009c00113dd003e00089ea80131bdc003c007000339d401f8009000201b403880aa8013125c000c0011cea0122000c013007e007400480ff001e00b41d3840900022c840af8094805b002400087a7167d007600e801300023bcc03e401d80a2004e3a4800980123bcc0048059005a004c64884d31b3e002402c803315d200e407d8d6b0282007460c4013805a004c03f800900b200cc0078d9f00d613947658439019603ec06c80c280d701640048d9f00fe01ac01984ab011605f404184e50101020e0078c7f160630ec27f820f1da902060ae80d909a62b4c0a088e4805b004c03f806b001e312463280df1881004e035800900b2003c2a9802d00263124272808302aa0c8c79c8ecb007a0af4040408380d6003c632805914b231441bf80be802701ac02c8a5907420024019837b0026324464084e509a6053c483401382ba016452c800f017e002402c80331936053c0098d9f160501fe0048ef3001201646cf806b00b200cc58d8c55190a2bc406c8ca880d7016406a80088027057407d880b1db5002600487db00b1002603580470066004c02c83ff0012003c01c80771db619fc2ef80bd001501ae02c83ff0106011c02c802d001200cc01c806900ee002c07d80991db5004e03f80588013004c034805900d6) (q (ReplayFast.packedGroup 2 0x145c680010712095c0018007004e02c4000800504d6003c0374005800a3bcc03b40059de600247798005001a0122002cef3000a002c04340059de600140088063048601b40254011800205640018143005200d43038ccd0d52010c2698cda8017000c28087c8800b000400181431de6001c04880790cf2) (ReplayFast.packedGroup 0 0x11e6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22838 : (runProg 6 (evenMask 217) (s22838,get4 s22838 0) p22838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h38 h46 h52 h55 h72 h78 h85 h99 h108 h110 h116 h119 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s22838 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4610,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z977 91),Z6214,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1941 101),Z7299,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4814 u8 8) u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1236,(R (R Z6682 u55 55) u119 119),Z1236,Z1236⟩,⟨Z2276,(R (R Z7641 u55 55) u119 119),Z2276,Z2276⟩,Z3385⟩,⟨⟨(R Z589 u44 44),(R Z5123 u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1425 91),(R Z6882 u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2563 u52 52),Z3639⟩,⟨⟨Z774,Z5749,Z774,Z774⟩,⟨Z1622,(R Z7081 u128 128),Z1622,Z1622⟩,Z2859,(R (R (R Z3990 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4735 u8 8) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1027,Z6276,Z1027,Z1027⟩,⟨(R (R Z2035 u8 8) u38 38),Z7354,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3211⟩,⟨⟨Z352,(R (R Z4853 u8 8) u72 72),Z352,Z352⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6729 u55 55) u119 119),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 (R Z2377 u78 78) 110),(R (R Z7761 u55 55) u119 119),(R u110 (R Z2377 u78 78) 110),(R u110 (R Z2377 u78 78) 110)⟩,Z3446⟩,⟨⟨Z612,(R Z5192 u78 78),Z612,Z612⟩,⟨Z1501,(R (R Z6930 u55 55) u119 119),Z1501,Z1501⟩,(R (R Z2616 u52 52) u55 55),Z3712⟩,⟨⟨(R Z802 u8 8),(R (R Z5946 u55 55) u119 119),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1656 u128 128),Z7134,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u121 Z2932 121),Z4106⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,(R (R Z6344 u55 55) u119 119),Z1135,Z1135⟩,⟨(R u108 Z2145 108),(R (R Z7409 u55 55) u119 119),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3274⟩,⟨⟨Z472,(R (R Z4883 u8 8) u72 72),Z472,Z472⟩,⟨Z1357,(R (R Z6762 u55 55) u119 119),Z1357,Z1357⟩,Z2429,Z3512⟩,⟨⟨Z672,(R Z5375 u100 100),Z672,Z672⟩,⟨Z1531,Z7013,Z1531,Z1531⟩,(R u116 (R Z2697 u100 100) 116),Z3811⟩,⟨⟨(R u65 Z859 65),Z6038,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),Z7183,(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,(R u57 Z2954 57),(R Z4254 u22 22)⟩⟩,⟨⟨⟨Z175,(R (R Z4792 u8 8) u72 72),Z175,Z175⟩,⟨Z1182,Z6514,Z1182,Z1182⟩,⟨(R u108 (R u99 Z2205 99) 108),(R (R Z7486 u55 55) u119 119),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3327⟩,⟨⟨Z512,(R Z5062 u78 78),Z512,Z512⟩,⟨(R u91 Z1391 91),Z6803,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u108 Z2466 108),Z3574⟩,⟨⟨Z747,(R Z5485 u22 22),Z747,Z747⟩,⟨(R u27 Z1570 27),(R (R Z7051 u55 55) u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2779 u22 22) u38 38),Z3863⟩,⟨⟨Z927,Z6126,Z927,Z927⟩,⟨(R u101 Z1895 101),(R (R Z7236 u55 55) u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4658,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R (R Z6226 u55 55) u119 119),Z989,Z989⟩,⟨(R u37 Z1973 37),Z7312,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z298 u78 78),(R (R Z4827 u8 8) u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1248 u72 72),(R (R Z6702 u55 55) u119 119),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R Z7665 u55 55) u119 119),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3412⟩,⟨⟨(R u108 Z598 108),(R Z5142 u78 78),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1447,Z6893,Z1447,Z1447⟩,Z2573,Z3663⟩,⟨⟨Z778,(R Z5754 u100 100),Z778,Z778⟩,⟨Z1629,Z7090,Z1629,Z1629⟩,Z2879,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4755 u8 8) u72 72) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1031 116),(R (R Z6288 u55 55) u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2060 u72 72) u100 100),(R Z7361 u128 128),(R (R Z2060 u72 72) u100 100),(R (R Z2060 u72 72) u100 100)⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),(R (R Z4858 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1329,Z6733,Z1329,Z1329⟩,⟨(R u110 (R Z2381 u78 78) 110),(R (R (R Z7768 u55 55) u119 119) u128 128),(R u110 (R Z2381 u78 78) 110),(R u110 (R Z2381 u78 78) 110)⟩,Z3469⟩,⟨⟨Z634,(R Z5213 u22 22),Z634,Z634⟩,⟨Z1507,(R (R Z6944 u55 55) u119 119),Z1507,Z1507⟩,(R u116 Z2674 116),Z3722⟩,⟨⟨Z822,Z5970,Z822,Z822⟩,⟨Z1712,(R (R Z7150 u55 55) u119 119),Z1712,Z1712⟩,(R u121 Z2936 121),(R Z4123 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4776 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,Z6362,Z1139,Z1139⟩,⟨(R u110 (R u108 Z2156 108) 110),(R (R Z7432 u55 55) u119 119),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,Z3278⟩,⟨⟨(R Z483 u2 2),(R (R Z4888 u8 8) u72 72),(R Z483 u2 2),(R Z483 u2 2)⟩,⟨(R u91 Z1378 91),Z6768,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2433,Z3519⟩,⟨⟨Z677,(R Z5445 u22 22),Z677,Z677⟩,⟨Z1541,(R Z7030 u128 128),Z1541,Z1541⟩,(R u37 (R u21 Z2710 21) 37),Z3823⟩,⟨⟨Z885,Z6045,Z885,Z885⟩,⟨Z1831,Z7191,Z1831,Z1831⟩,(R u121 Z2976 121),(R Z4318 u22 22)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z4801 u8 8) u22 22) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R Z1198 u85 85) u119 119),Z6538,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u108 Z2253 108),(R (R Z7520 u55 55) u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3351⟩,⟨⟨(R u27 Z522 27),(R Z5086 u78 78),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),(R (R Z6827 u55 55) u119 119),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u110 Z2476 110),Z3591⟩,⟨⟨Z754,(R Z5506 u22 22),Z754,Z754⟩,⟨(R u91 Z1586 91),Z7060,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2788,Z3874⟩,⟨⟨Z932,(R (R Z6161 u55 55) u119 119),Z932,Z932⟩,⟨(R u101 Z1902 101),Z7252,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R Z3073 u44 44) u52 52),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1011 u52 52),Z6238,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z7333,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,Z3173⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4838 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1253 u72 72),(R (R (R Z6710 u55 55) u119 119) u128 128),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2313 101),(R (R (R Z7687 u55 55) u119 119) u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3432⟩,⟨⟨(R u108 Z604 108),(R Z5174 u78 78),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1470,(R Z6900 u128 128),Z1470,Z1470⟩,(R u116 Z2579 116),Z3670⟩,⟨⟨Z784,Z5833,Z784,Z784⟩,⟨Z1640,Z7115,Z1640,Z1640⟩,Z2901,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1036,Z6307,Z1036,Z1036⟩,⟨(R u57 Z2074 57),(R Z7376 u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3266⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4866 u8 8) u72 72) u100 100),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1347,(R (R Z6746 u55 55) u119 119),Z1347,Z1347⟩,⟨Z2389,(R Z7816 u128 128),Z2389,Z2389⟩,Z3488⟩,⟨⟨(R Z642 u5 5),(R Z5270 u100 100),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1519,(R (R Z6957 u55 55) u119 119),Z1519,Z1519⟩,(R u116 Z2682 116),Z3762⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z6010,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z7166 u128 128),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,(R u121 Z2943 121),(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4782 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1144 u85 85),(R Z6397 u128 128),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u110 Z2161 110),(R (R Z7442 u55 55) u119 119),(R u110 Z2161 110),(R u110 Z2161 110)⟩,Z3282⟩,⟨⟨Z499,(R (R Z4899 u8 8) u72 72),Z499,Z499⟩,⟨(R u91 Z1382 91),Z6776,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2444,Z3525⟩,⟨⟨Z685,(R Z5463 u22 22),Z685,Z685⟩,⟨(R Z1551 u78 78),Z7037,(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R (R Z2748 u85 85) u119 119),Z3835⟩,⟨⟨(R (R Z906 u2 2) u22 22),Z6084,(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨(R u37 Z1880 37),Z7199,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2980 121),(R Z4346 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1210,(R (R Z6564 u55 55) u119 119),Z1210,Z1210⟩,⟨(R u108 Z2261 108),(R (R Z7544 u55 55) u119 119),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3372⟩,⟨⟨(R u91 Z555 91),(R (R Z5095 u22 22) u78 78),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),(R (R Z6846 u55 55) u119 119),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2516 121),Z3603⟩,⟨⟨Z760,Z5604,Z760,Z760⟩,⟨(R u91 Z1596 91),Z7068,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2794,Z3881⟩,⟨⟨Z936,Z6170,Z936,Z936⟩,⟨(R u110 (R u101 Z1933 101) 110),(R (R Z7270 u55 55) u119 119),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,(R u116 (R u108 Z3092 108) 116),Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1019 116),Z6256,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2028,(R (R Z7341 u55 55) u119 119),Z2028,Z2028⟩,(R u110 Z3201 110)⟩,⟨⟨(R Z347 u72 72),(R (R Z4846 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6715,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2322 101),(R (R Z7730 u55 55) u119 119),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3437⟩,⟨⟨Z608,(R Z5188 u78 78),Z608,Z608⟩,⟨(R Z1495 u85 85),Z6909,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2584,Z3692⟩,⟨⟨Z796,Z5869,Z796,Z796⟩,⟨Z1649,Z7125,Z1649,Z1649⟩,(R u57 Z2924 57),Z4066⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4764 u8 8) u72 72) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z6339,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z2117,(R Z7396 u128 128),Z2117,Z2117⟩,Z3270⟩,⟨⟨Z463,(R (R Z4879 u8 8) u72 72),Z463,Z463⟩,⟨Z1353,Z6750,Z1353,Z1353⟩,⟨Z2402,(R (R (R Z7848 u55 55) u119 119) u128 128),Z2402,Z2402⟩,Z3496⟩,⟨⟨(R Z666 u78 78),(R Z5326 u22 22),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R Z1525 u22 22),(R (R Z6980 u55 55) u119 119),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u116 Z2691 116),Z3780⟩,⟨⟨(R u1 Z833 1),(R (R Z6022 u55 55) u119 119),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R Z1762 u97 97) u100 100),Z7174,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u57 Z2949 57),Z4210⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R (R Z4786 u8 8) u72 72),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u21 Z1151 21),(R (R Z6485 u55 55) u119 119),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2194 u35 35) u44 44),Z7465,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,Z3319⟩,⟨⟨(R Z508 u78 78),(R Z4953 u22 22),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1387 91),Z6790,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2458 u44 44) u46 46),Z3563⟩,⟨⟨Z728,(R (R Z5472 u22 22) u100 100),Z728,Z728⟩,⟨(R u27 Z1559 27),Z7043,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2764,Z3859⟩,⟨⟨Z914,(R (R Z6096 u55 55) u119 119),Z914,Z914⟩,⟨(R u101 Z1889 101),Z7210,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4366 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R Z4810 u8 8) u22 22) u72 72),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z6622 u55 55) u119 119),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z7560 u128 128),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3378⟩,⟨⟨Z567,(R Z5115 u78 78),Z567,Z567⟩,⟨(R u91 Z1421 91),Z6875,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2541,Z3620⟩,⟨⟨Z768,Z5735,Z768,Z768⟩,⟨Z1615,Z7074,Z1615,Z1615⟩,Z2802,(R (R (R Z3978 u8 8) u72 72) u78 78)⟩,⟨⟨(R u91 Z964 91),Z6178,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1937 101),(R (R Z7290 u55 55) u119 119),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z3118 57),(R Z4574 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4618,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z980 91),Z6221,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1958,Z7302,Z1958,Z1958⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4815 u8 8) u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1238,(R (R Z6684 u55 55) u119 119),Z1238,Z1238⟩,⟨(R u37 Z2287 37),Z7649,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3386⟩,⟨⟨(R Z590 u44 44),(R (R Z5138 u78 78) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1426 91),(R (R (R Z6883 u55 55) u119 119) u128 128),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u116 Z2568 116),Z3641⟩,⟨⟨Z775,Z5750,Z775,Z775⟩,⟨Z1625,Z7083,Z1625,Z1625⟩,Z2873,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1028 116),Z6282,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7357,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R Z3233 u55 55)⟩,⟨⟨Z406,(R (R Z4855 u8 8) u72 72),Z406,Z406⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6730 u128 128),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 (R Z2378 u78 78) 110),(R Z7762 u128 128),(R u110 (R Z2378 u78 78) 110),(R u110 (R Z2378 u78 78) 110)⟩,Z3447⟩,⟨⟨Z618,(R Z5193 u22 22),Z618,Z618⟩,⟨Z1503,Z6934,Z1503,Z1503⟩,(R u116 (R u99 Z2623 99) 116),Z3716⟩,⟨⟨(R Z803 u8 8),Z5958,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1657 u128 128),(R (R Z7135 u55 55) u119 119),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2933 121),Z4110⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4770 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,(R Z6347 u128 128),Z1136,Z1136⟩,⟨(R u110 Z2150 110),(R Z7410 u128 128),(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z3275⟩,⟨⟨Z475,(R (R Z4885 u8 8) u72 72),Z475,Z475⟩,⟨Z1358,Z6764,Z1358,Z1358⟩,Z2430,Z3514⟩,⟨⟨Z673,(R Z5431 u22 22),Z673,Z673⟩,⟨Z1535,(R (R Z7014 u55 55) u119 119),Z1535,Z1535⟩,(R u116 (R Z2698 u100 100) 116),Z3813⟩,⟨⟨(R u65 Z866 65),Z6040,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),Z7185,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,(R u57 Z2955 57),Z4270⟩⟩,⟨⟨⟨Z181,(R (R Z4795 u8 8) u72 72),Z181,Z181⟩,⟨(R Z1195 u85 85),Z6522,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u99 Z2207 99),(R Z7487 u128 128),(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z3331⟩,⟨⟨(R u27 Z515 27),(R Z5065 u78 78),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1392 91),(R (R Z6804 u55 55) u119 119),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u108 Z2468 108),Z3575⟩,⟨⟨Z751,(R Z5496 u22 22),Z751,Z751⟩,⟨(R u91 Z1580 91),(R Z7052 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2781,Z3866⟩,⟨⟨Z929,Z6138,Z929,Z929⟩,⟨(R u101 Z1896 101),Z7245,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4466⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4662,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z992,Z6234,Z992,Z992⟩,⟨(R u101 (R u99 Z1985 99) 101),Z7315,(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z300,(R (R (R Z4828 u8 8) u72 72) u100 100),Z300,Z300⟩,⟨Z1249,(R (R Z6703 u55 55) u119 119),Z1249,Z1249⟩,⟨(R u110 (R u101 Z2307 101) 110),Z7679,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3413⟩,⟨⟨(R u108 Z600 108),(R Z5144 u78 78),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u21 Z1455 21),Z6896,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2574,Z3665⟩,⟨⟨Z780,(R Z5761 u100 100),Z780,Z780⟩,⟨Z1631,(R (R Z7093 u55 55) u119 119),Z1631,Z1631⟩,(R (R Z2881 u52 52) u55 55),(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4756 u8 8) u72 72) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1033 116),Z6294,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z2062 u72 72) u100 100),Z7372,(R (R Z2062 u72 72) u100 100),(R (R Z2062 u72 72) u100 100)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4860 u8 8) u72 72) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,Z6737,Z1330,Z1330⟩,⟨Z2382,Z7809,Z2382,Z2382⟩,Z3470⟩,⟨⟨Z637,(R Z5219 u22 22),Z637,Z637⟩,⟨Z1510,(R Z6945 u128 128),Z1510,Z1510⟩,(R u116 Z2675 116),Z3750⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5974,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1726,(R Z7151 u128 128),Z1726,Z1726⟩,(R u121 Z2939 121),(R (R Z4130 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4777 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z6390,Z1140,Z1140⟩,⟨(R u108 Z2157 108),Z7434,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3279⟩,⟨⟨(R Z484 u2 2),(R (R Z4890 u8 8) u72 72),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u91 Z1379 91),Z6769,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2434,Z3521⟩,⟨⟨Z679,(R Z5450 u22 22),Z679,Z679⟩,⟨Z1544,(R (R Z7034 u55 55) u119 119),Z1544,Z1544⟩,(R u37 (R u21 Z2720 21) 37),Z3828⟩,⟨⟨Z887,Z6047,Z887,Z887⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),Z7192,(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,(R u121 Z2977 121),(R Z4322 u22 22)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R (R Z4802 u8 8) u22 22) u72 72),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1201,Z6558,Z1201,Z1201⟩,⟨(R u108 Z2255 108),Z7528,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3352⟩,⟨⟨(R u27 Z531 27),(R Z5087 u78 78),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),Z6836,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u108 Z2479 108),Z3593⟩,⟨⟨Z755,(R Z5507 u22 22),Z755,Z755⟩,⟨(R u91 Z1590 91),Z7065,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2790,Z3875⟩,⟨⟨Z933,(R (R Z6162 u55 55) u119 119),Z933,Z933⟩,⟨(R u101 Z1903 101),(R (R Z7255 u55 55) u119 119),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z3074 u52 52),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1013 u52 52),Z6247,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7335,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R Z3181 u46 46)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R (R Z4839 u8 8) u72 72) u100 100),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1254,(R (R (R Z6711 u55 55) u119 119) u128 128),Z1254,Z1254⟩,⟨(R u101 Z2316 101),(R (R Z7695 u55 55) u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3433⟩,⟨⟨Z605,(R Z5175 u78 78),Z605,Z605⟩,⟨Z1476,Z6902,Z1476,Z1476⟩,(R u116 Z2580 116),Z3689⟩,⟨⟨Z787,Z5847,Z787,Z787⟩,⟨Z1643,(R (R Z7116 u55 55) u119 119),Z1643,Z1643⟩,(R u116 Z2904 116),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4761 u8 8) u72 72) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6310,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u121 Z2093 121),Z7389,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3267⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4867 u8 8) u72 72) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1350,(R Z6747 u128 128),Z1350,Z1350⟩,⟨Z2392,(R (R (R Z7817 u55 55) u119 119) u128 128),Z2392,Z2392⟩,Z3489⟩,⟨⟨(R Z643 u5 5),Z5308,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1521 u22 22),(R Z6958 u128 128),(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R u116 Z2684 116),Z3763⟩,⟨⟨(R Z828 u72 72),Z6018,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z7170 u55 55) u119 119),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R u121 Z2945 121),(R Z4174 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4783 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1145 u85 85),(R Z6399 u128 128),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u110 Z2162 110),Z7448,(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3283⟩,⟨⟨Z501,(R (R Z4900 u8 8) u72 72),Z501,Z501⟩,⟨(R u91 Z1383 91),(R (R Z6777 u55 55) u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2445,Z3545⟩,⟨⟨Z688,(R (R Z5464 u22 22) u100 100),Z688,Z688⟩,⟨(R Z1552 u78 78),Z7038,(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2753,Z3841⟩,⟨⟨(R (R Z908 u2 2) u22 22),(R (R Z6093 u55 55) u119 119),(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨(R u37 Z1883 37),(R (R Z7200 u55 55) u119 119),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2981 121),(R Z4354 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1219,(R Z6566 u128 128),Z1219,Z1219⟩,⟨(R u108 Z2262 108),(R Z7545 u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3373⟩,⟨⟨(R u91 Z557 91),(R (R Z5098 u22 22) u78 78),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),Z6860,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2525 121),Z3613⟩,⟨⟨Z761,(R Z5610 u100 100),Z761,Z761⟩,⟨(R u91 Z1597 91),Z7070,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2797,Z3883⟩,⟨⟨(R u27 Z941 27),Z6172,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1934 101),Z7284,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u116 (R u108 Z3098 108) 116),Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4730,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1022 116),Z6262,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z2032 u38 38),(R Z7342 u128 128),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u110 Z3203 110)⟩,⟨⟨(R Z348 u72 72),(R (R Z4847 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6717,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 Z2367 110),(R (R (R Z7732 u55 55) u119 119) u128 128),(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3441⟩,⟨⟨(R u108 Z609 108),(R Z5189 u78 78),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1498 u85 85),Z6912,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2585,Z3694⟩,⟨⟨(R Z798 u8 8),Z5870,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1653,(R (R Z7126 u55 55) u119 119),Z1653,Z1653⟩,(R u57 Z2929 57),Z4070⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4765 u8 8) u72 72) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,(R (R Z6341 u55 55) u119 119),Z1132,Z1132⟩,⟨Z2126,(R (R (R Z7397 u55 55) u119 119) u128 128),Z2126,Z2126⟩,Z3271⟩,⟨⟨Z466,(R (R Z4880 u8 8) u72 72),Z466,Z466⟩,⟨Z1354,Z6753,Z1354,Z1354⟩,⟨Z2404,(R (R (R Z7852 u55 55) u119 119) u128 128),Z2404,Z2404⟩,Z3508⟩,⟨⟨(R Z668 u78 78),(R Z5342 u100 100),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R Z1526 u22 22),(R (R Z6990 u55 55) u119 119),(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u116 (R Z2694 u100 100) 116),Z3784⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z6024 u55 55) u119 119),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1763 u97 97),Z7177,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u57 Z2950 57),Z4226⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R (R Z4787 u8 8) u72 72),(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u21 Z1160 21),(R (R Z6486 u55 55) u119 119),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2197 108),(R (R Z7466 u55 55) u119 119),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3321⟩,⟨⟨Z509,(R Z4954 u22 22),Z509,Z509⟩,⟨(R u91 Z1388 91),(R (R Z6791 u55 55) u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u110 (R u108 Z2462 108) 110),Z3564⟩,⟨⟨Z729,(R Z5473 u22 22),Z729,Z729⟩,⟨(R u27 Z1564 27),Z7045,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2776 u22 22) u38 38),Z3860⟩,⟨⟨Z920,Z6102,Z920,Z920⟩,⟨(R u101 Z1891 101),(R (R Z7213 u55 55) u119 119),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4426⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R Z4811 u8 8) u22 22) u72 72),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z6623 u55 55) u119 119),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z7564 u55 55) u119 119),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3380⟩,⟨⟨Z576,(R Z5116 u78 78),Z576,Z576⟩,⟨(R u91 Z1422 91),(R (R Z6876 u55 55) u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2547,Z3632⟩,⟨⟨Z771,Z5737,Z771,Z771⟩,⟨Z1618,Z7077,Z1618,Z1618⟩,Z2803,(R (R (R Z3979 u8 8) u72 72) u78 78)⟩,⟨⟨(R u91 Z967 91),Z6186,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1938 101),(R (R (R Z7292 u55 55) u119 119) u128 128),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z3123 57),(R Z4578 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4638,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z982 91),Z6223,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1960 37),(R (R Z7305 u55 55) u119 119),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z296 u72 72),(R (R Z4822 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1242,(R Z6688 u128 128),Z1242,Z1242⟩,⟨(R u37 Z2290 37),(R (R Z7650 u55 55) u119 119),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3388⟩,⟨⟨Z592,(R Z5139 u78 78),Z592,Z592⟩,⟨(R u91 Z1428 91),Z6887,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2570 116),Z3652⟩,⟨⟨Z776,Z5751,Z776,Z776⟩,⟨Z1626,Z7084,Z1626,Z1626⟩,Z2874,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4752 u8 8) u72 72) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R (R Z6285 u55 55) u119 119),Z1029,Z1029⟩,⟨(R Z2058 u100 100),Z7359,(R Z2058 u100 100),(R Z2058 u100 100)⟩,Z3234⟩,⟨⟨(R u1 Z411 1),(R (R Z4856 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,Z6731,Z1307,Z1307⟩,⟨(R u110 (R Z2379 u78 78) 110),(R (R Z7766 u55 55) u119 119),(R u110 (R Z2379 u78 78) 110),(R u110 (R Z2379 u78 78) 110)⟩,Z3462⟩,⟨⟨Z621,(R Z5210 u22 22),Z621,Z621⟩,⟨Z1504,Z6938,Z1504,Z1504⟩,(R u116 Z2624 116),Z3718⟩,⟨⟨Z809,Z5962,Z809,Z809⟩,⟨(R Z1658 u128 128),(R Z7136 u128 128),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u121 Z2934 121),Z4114⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4772 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,Z6354,Z1137,Z1137⟩,⟨(R u110 (R u108 Z2154 108) 110),Z7429,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,Z3276⟩,⟨⟨Z478,(R (R Z4886 u8 8) u72 72),Z478,Z478⟩,⟨(R u27 Z1376 27),Z6765,(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z2431,Z3515⟩,⟨⟨Z674,(R Z5432 u22 22),Z674,Z674⟩,⟨Z1537,(R Z7015 u128 128),Z1537,Z1537⟩,(R u116 (R Z2699 u100 100) 116),Z3816⟩,⟨⟨(R Z878 u85 85),Z6042,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R Z7186 u55 55) u119 119),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,(R u57 Z2956 57),Z4286⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4799 u8 8) u22 22) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z6525 u55 55) u119 119),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u108 Z2250 108),(R (R (R Z7488 u55 55) u119 119) u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3337⟩,⟨⟨(R u27 Z518 27),(R Z5066 u78 78),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),(R Z6805 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u110 (R u108 Z2472 108) 110),Z3578⟩,⟨⟨Z752,(R Z5503 u22 22),Z752,Z752⟩,⟨(R u91 Z1584 91),Z7056,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2783,Z3868⟩,⟨⟨Z930,Z6140,Z930,Z930⟩,⟨(R u101 Z1897 101),(R (R Z7246 u55 55) u119 119),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,Z6235,Z1000,Z1000⟩,⟨(R u101 Z1986 101),Z7317,(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z3155⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4834 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1250 u72 72),(R (R Z6704 u55 55) u119 119),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R Z7680 u55 55) u119 119),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3415⟩,⟨⟨Z602,(R Z5165 u78 78),Z602,Z602⟩,⟨(R u21 Z1456 21),Z6898,(R u21 Z1456 21),(R u21 Z1456 21)⟩,Z2577,Z3666⟩,⟨⟨Z781,(R Z5768 u100 100),Z781,Z781⟩,⟨Z1634,(R Z7094 u128 128),Z1634,Z1634⟩,(R u116 Z2897 116),(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4757 u8 8) u72 72) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1034 116),Z6303,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z2063 u72 72) u100 100),Z7374,(R (R Z2063 u72 72) u100 100),(R (R Z2063 u72 72) u100 100)⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4861 u8 8) u72 72) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1344,Z6740,Z1344,Z1344⟩,⟨Z2386,(R (R Z7810 u55 55) u119 119),Z2386,Z2386⟩,Z3472⟩,⟨⟨(R Z639 u5 5),Z5261,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1512,Z6949,Z1512,Z1512⟩,(R u116 Z2678 116),Z3754⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5986,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R (R Z1734 u2 2) u38 38),Z7164,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,(R u121 Z2940 121),(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4780 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1141,(R (R Z6393 u55 55) u119 119),Z1141,Z1141⟩,⟨(R u108 Z2158 108),Z7439,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3280⟩,⟨⟨(R Z485 u2 2),(R (R Z4894 u8 8) u72 72),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u91 Z1380 91),Z6771,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2435,Z3522⟩,⟨⟨Z682,(R Z5461 u22 22),Z682,Z682⟩,⟨(R Z1547 u78 78),(R Z7035 u128 128),(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R u101 Z2732 101),Z3830⟩,⟨⟨Z898,Z6062,Z898,Z898⟩,⟨(R u37 Z1878 37),Z7194,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2978 121),(R Z4326 u22 22)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R (R (R Z4803 u8 8) u22 22) u72 72) u100 100),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1206,(R (R Z6561 u55 55) u119 119),Z1206,Z1206⟩,⟨(R u108 Z2256 108),(R (R Z7529 u55 55) u119 119),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3353⟩,⟨⟨(R u91 Z541 91),(R (R Z5089 u22 22) u78 78),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),(R (R Z6837 u55 55) u119 119),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u57 Z2490 57),Z3598⟩,⟨⟨Z758,(R Z5508 u22 22),Z758,Z758⟩,⟨(R u91 Z1591 91),(R (R Z7066 u55 55) u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2792,Z3876⟩,⟨⟨Z934,(R (R Z6163 u55 55) u119 119),Z934,Z934⟩,⟨(R u101 (R Z1904 u97 97) 101),Z7267,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R (R Z3076 u44 44) u52 52),Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4714,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1014 u52 52),Z6250,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1999 101),Z7338,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u110 Z3192 110)⟩,⟨⟨(R Z326 u5 5),(R (R Z4842 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6712 u55 55) u119 119) u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2317 101),(R (R Z7710 u55 55) u119 119),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3434⟩,⟨⟨(R u108 Z606 108),(R Z5176 u78 78),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1483,Z6906,Z1483,Z1483⟩,(R u116 Z2581 116),Z3690⟩,⟨⟨Z789,Z5849,Z789,Z789⟩,⟨Z1644,Z7118,Z1644,Z1644⟩,(R (R Z2909 u119 119) u128 128),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z6318,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u121 Z2100 121),(R (R Z7390 u55 55) u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3268⟩,⟨⟨Z455,(R (R Z4869 u8 8) u72 72),Z455,Z455⟩,⟨Z1351,Z6748,Z1351,Z1351⟩,⟨Z2398,(R (R Z7846 u55 55) u119 119),Z2398,Z2398⟩,Z3491⟩,⟨⟨(R Z644 u5 5),(R Z5318 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1522 u22 22),Z6977,(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u116 Z2686 116),Z3775⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z6020,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R (R Z7172 u55 55) u119 119) u128 128),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,Z2946,(R Z4178 u78 78)⟩⟩,⟨⟨⟨Z149,(R (R (R Z4784 u8 8) u22 22) u72 72),Z149,Z149⟩,⟨(R Z1146 u85 85),Z6450,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2170,(R (R Z7451 u55 55) u119 119),Z2170,Z2170⟩,Z3284⟩,⟨⟨(R Z506 u78 78),(R (R Z4902 u8 8) u72 72),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1384 91),(R Z6778 u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2455,Z3546⟩,⟨⟨Z724,(R (R Z5465 u22 22) u100 100),Z724,Z724⟩,⟨(R u27 Z1554 27),Z7039,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2754,Z3854⟩,⟨⟨(R (R Z909 u2 2) u22 22),(R (R Z6094 u55 55) u119 119),(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,⟨(R u37 Z1885 37),Z7204,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2982 121),(R Z4358 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1222 u8 8) u22 22),Z6618,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u108 Z2265 108),Z7558,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3375⟩,⟨⟨Z560,(R (R Z5099 u22 22) u78 78),Z560,Z560⟩,⟨(R u27 Z1403 27),(R (R Z6861 u55 55) u119 119),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2529 121),Z3615⟩,⟨⟨Z764,Z5634,Z764,Z764⟩,⟨(R u91 Z1598 91),Z7071,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2800,(R Z3915 u22 22)⟩,⟨⟨(R u27 Z945 27),Z6174,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1935 101),(R (R Z7285 u55 55) u119 119),(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z3105,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4733 u8 8) u72 72) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1025 116),Z6264,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7348,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u110 Z3204 110)⟩,⟨⟨(R Z349 u72 72),(R (R (R Z4849 u8 8) u72 72) u100 100),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6720,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 Z2369 110),Z7743,(R u110 Z2369 110),(R u110 Z2369 110)⟩,Z3443⟩,⟨⟨(R u108 Z610 108),(R Z5190 u78 78),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1499 u85 85),(R (R Z6915 u55 55) u119 119),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2586,Z3696⟩,⟨⟨(R Z799 u8 8),Z5871,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1654 u128 128),Z7129,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2930 121),Z4078⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4766 u8 8) u72 72) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1133,(R (R Z6342 u55 55) u119 119),Z1133,Z1133⟩,⟨(R (R Z2140 u44 44) u46 46),Z7403,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3272⟩,⟨⟨Z469,(R (R Z4881 u8 8) u72 72),Z469,Z469⟩,⟨Z1355,Z6759,Z1355,Z1355⟩,Z2406,Z3509⟩,⟨⟨(R Z669 u78 78),Z5355,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1527,Z6996,Z1527,Z1527⟩,(R u116 Z2695 116),Z3791⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6032,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u99 Z1811 99),Z7178,(R u99 Z1811 99),(R u99 Z1811 99)⟩,(R u57 Z2952 57),Z4242⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R (R Z4788 u8 8) u72 72),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u21 Z1162 21),(R (R Z6488 u55 55) u119 119),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7480,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3322⟩,⟨⟨(R Z510 u78 78),(R Z4955 u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1389 91),Z6795,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u110 Z2463 110),Z3568⟩,⟨⟨Z733,(R Z5478 u22 22),Z733,Z733⟩,⟨(R u27 Z1565 27),Z7048,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2777 u22 22) u38 38),Z3861⟩,⟨⟨Z923,Z6110,Z923,Z923⟩,⟨(R u101 Z1892 101),Z7233,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4442⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R Z4812 u8 8) u22 22) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1229,(R (R Z6624 u55 55) u119 119),Z1229,Z1229⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z7565 u128 128),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3382⟩,⟨⟨Z577,(R (R Z5117 u78 78) u100 100),Z577,Z577⟩,⟨(R u91 Z1423 91),(R Z6877 u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2558,Z3633⟩,⟨⟨Z772,Z5747,Z772,Z772⟩,⟨Z1620,Z7079,Z1620,Z1620⟩,Z2804,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),Z6190,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z7296,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u121 Z3132 121),(R Z4586 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4646,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,(R (R Z6225 u55 55) u119 119),Z985,Z985⟩,⟨(R u37 Z1962 37),(R Z7306 u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4826 u8 8) u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1245,(R (R Z6701 u55 55) u119 119),Z1245,Z1245⟩,⟨(R u37 Z2291 37),Z7664,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3390⟩,⟨⟨(R u108 Z595 108),(R Z5141 u78 78),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1446,Z6889,Z1446,Z1446⟩,(R u116 Z2571 116),Z3661⟩,⟨⟨Z777,Z5752,Z777,Z777⟩,⟨Z1628,Z7087,Z1628,Z1628⟩,Z2875,(R (R (R Z4010 u8 8) u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4753 u8 8) u22 22) u72 72) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1030 116),(R (R Z6286 u55 55) u119 119),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2059 u72 72) u100 100),(R (R Z7360 u55 55) u119 119),(R (R Z2059 u72 72) u100 100),(R (R Z2059 u72 72) u100 100)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),(R (R Z4857 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1324,Z6732,Z1324,Z1324⟩,⟨(R u110 (R Z2380 u78 78) 110),(R Z7767 u128 128),(R u110 (R Z2380 u78 78) 110),(R u110 (R Z2380 u78 78) 110)⟩,Z3463⟩,⟨⟨Z628,(R (R Z5212 u22 22) u100 100),Z628,Z628⟩,⟨Z1506,Z6941,Z1506,Z1506⟩,(R u116 (R u99 Z2630 99) 116),Z3719⟩,⟨⟨Z813,Z5966,Z813,Z813⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7149,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2935 121),Z4118⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R (R Z4774 u8 8) u72 72) u100 100),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1138,Z6358,Z1138,Z1138⟩,⟨(R u110 (R u108 Z2155 108) 110),Z7431,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3277⟩,⟨⟨(R Z480 u2 2),(R (R Z4887 u8 8) u72 72),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u27 Z1377 27),Z6767,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2432,Z3517⟩,⟨⟨Z676,(R Z5443 u22 22),Z676,Z676⟩,⟨Z1539,(R (R Z7029 u55 55) u119 119),Z1539,Z1539⟩,Z2700,Z3817⟩,⟨⟨Z883,Z6044,Z883,Z883⟩,⟨(R u99 (R Z1817 u97 97) 99),Z7188,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u121 Z2973 121),Z4310⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R (R Z4800 u8 8) u22 22) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R Z6526 u55 55) u119 119),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u108 Z2252 108),(R (R Z7510 u55 55) u119 119),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3341⟩,⟨⟨(R u27 Z520 27),(R Z5072 u78 78),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1394,Z6821,Z1394,Z1394⟩,(R u110 (R u108 Z2474 108) 110),Z3589⟩,⟨⟨Z753,(R Z5504 u22 22),Z753,Z753⟩,⟨(R u91 Z1585 91),Z7058,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2784,Z3873⟩,⟨⟨Z931,Z6158,Z931,Z931⟩,⟨(R u101 Z1901 101),Z7249,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4682,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1001,Z6236,Z1001,Z1001⟩,⟨(R u101 Z1988 101),(R (R Z7318 u55 55) u119 119),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z3158⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4836 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1252 u72 72),(R (R (R Z6709 u55 55) u119 119) u128 128),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z7685 u55 55) u119 119),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3417⟩,⟨⟨Z603,(R Z5171 u78 78),Z603,Z603⟩,⟨(R u21 Z1462 21),(R (R Z6899 u55 55) u119 119),(R u21 Z1462 21),(R u21 Z1462 21)⟩,(R u116 Z2578 116),Z3668⟩,⟨⟨Z783,(R Z5773 u100 100),Z783,Z783⟩,⟨Z1635,Z7108,Z1635,Z1635⟩,(R u116 Z2898 116),(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4758 u8 8) u72 72) u78 78) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1035 116),Z6306,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u57 Z2067 57),(R (R Z7375 u55 55) u119 119),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3265⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4864 u8 8) u72 72) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1346,Z6745,Z1346,Z1346⟩,⟨Z2388,(R (R Z7815 u55 55) u119 119),Z2388,Z2388⟩,Z3475⟩,⟨⟨(R Z640 u5 5),Z5264,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1513,Z6954,Z1513,Z1513⟩,(R u116 Z2680 116),Z3756⟩,⟨⟨(R Z826 u78 78),Z5990,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1735 u2 2) u38 38),(R (R Z7165 u55 55) u119 119),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,(R u121 Z2941 121),(R Z4158 u78 78)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4781 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1142 u85 85),(R (R Z6394 u55 55) u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u110 Z2160 110),Z7441,(R u110 Z2160 110),(R u110 Z2160 110)⟩,Z3281⟩,⟨⟨Z488,(R (R Z4898 u8 8) u72 72),Z488,Z488⟩,⟨(R u91 Z1381 91),Z6774,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2443,Z3524⟩,⟨⟨Z683,(R Z5462 u22 22),Z683,Z683⟩,⟨(R Z1550 u78 78),(R (R (R Z7036 u55 55) u119 119) u128 128),(R Z1550 u78 78),(R Z1550 u78 78)⟩,(R u101 Z2734 101),Z3833⟩,⟨⟨(R (R Z904 u2 2) u22 22),Z6070,(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨(R u37 Z1879 37),Z7197,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2979 121),(R Z4342 u22 22)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R (R Z4804 u8 8) u22 22) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1208,(R (R Z6562 u55 55) u119 119),Z1208,Z1208⟩,⟨(R u108 Z2259 108),Z7543,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3359⟩,⟨⟨(R u91 Z544 91),(R (R Z5090 u22 22) u78 78),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),Z6845,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u57 Z2493 57),Z3602⟩,⟨⟨Z759,Z5535,Z759,Z759⟩,⟨(R u91 Z1592 91),(R Z7067 u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2793,Z3880⟩,⟨⟨Z935,(R (R Z6164 u55 55) u119 119),Z935,Z935⟩,⟨(R u101 Z1932 101),Z7269,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R (R Z3077 u44 44) u52 52),Z4526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z6254,Z1018,Z1018⟩,⟨Z2011,Z7340,Z2011,Z2011⟩,(R u110 Z3194 110)⟩,⟨⟨Z346,(R (R Z4845 u8 8) u72 72),Z346,Z346⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6714,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2320 101),(R (R Z7725 u55 55) u119 119),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3436⟩,⟨⟨(R u108 Z607 108),(R Z5177 u78 78),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1494 u85 85),Z6907,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u116 Z2583 116),Z3691⟩,⟨⟨Z790,Z5851,Z790,Z790⟩,⟨Z1646,Z7123,Z1646,Z1646⟩,(R u57 Z2921 57),(R Z4062 u22 22)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4763 u8 8) u72 72) u78 78),Z88,Z88⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z6337,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R Z2112 u97 97),(R (R Z7395 u55 55) u119 119),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3269⟩,⟨⟨Z459,(R (R Z4876 u8 8) u72 72),Z459,Z459⟩,⟨Z1352,Z6749,Z1352,Z1352⟩,⟨Z2401,(R Z7847 u128 128),Z2401,Z2401⟩,Z3495⟩,⟨⟨(R Z665 u78 78),(R Z5319 u22 22),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1524 u22 22),Z6979,(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R u116 Z2688 116),Z3776⟩,⟨⟨Z830,(R (R Z6021 u55 55) u119 119),Z830,Z830⟩,⟨(R (R Z1761 u97 97) u100 100),Z7173,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,(R u57 Z2947 57),(R Z4186 u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z4785 u8 8) u72 72),Z161,Z161⟩,⟨Z1148,Z6475,Z1148,Z1148⟩,⟨(R Z2193 u44 44),(R Z7452 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3317⟩,⟨⟨(R Z507 u78 78),(R Z4904 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1385 91),Z6782,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2457 u44 44) u46 46),Z3550⟩,⟨⟨Z726,(R (R Z5470 u22 22) u100 100),Z726,Z726⟩,⟨(R u27 Z1558 27),Z7042,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2758,Z3858⟩,⟨⟨Z911,(R (R Z6095 u55 55) u119 119),Z911,Z911⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7207,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2998,(R Z4362 u22 22)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4809 u8 8) u22 22) u72 72),Z247,Z247⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z6621 u55 55) u119 119),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u108 Z2268 108),(R (R Z7559 u55 55) u119 119),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3376⟩,⟨⟨Z565,(R (R Z5101 u22 22) u78 78),Z565,Z565⟩,⟨(R u27 Z1404 27),(R Z6862 u128 128),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2537 u97 97),Z3616⟩,⟨⟨Z765,Z5734,Z765,Z765⟩,⟨Z1606,Z7072,Z1606,Z1606⟩,Z2801,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),Z6176,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z7286 u128 128),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R u57 Z3112 57),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4734 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1026,Z6274,Z1026,Z1026⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7351 u55 55) u119 119),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z350 u72 72),(R (R Z4852 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6728,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 Z2376 110),(R (R Z7746 u55 55) u119 119),(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3445⟩,⟨⟨(R u108 Z611 108),(R Z5191 u78 78),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1500,Z6924,Z1500,Z1500⟩,Z2592,Z3708⟩,⟨⟨(R Z801 u8 8),Z5872,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1655 u128 128),Z7132,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 Z2931 121),Z4094⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1134,(R (R Z6343 u55 55) u119 119),Z1134,Z1134⟩,⟨(R u110 (R u108 Z2144 108) 110),Z7406,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,Z3273⟩,⟨⟨Z471,(R (R Z4882 u8 8) u72 72),Z471,Z471⟩,⟨Z1356,Z6761,Z1356,Z1356⟩,Z2418,Z3510⟩,⟨⟨Z670,Z5356,Z670,Z670⟩,⟨Z1530,(R (R Z6999 u55 55) u119 119),Z1530,Z1530⟩,(R u116 (R Z2696 u100 100) 116),Z3810⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6036,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),Z7180,(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,(R u57 Z2953 57),Z4250⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R (R Z4791 u8 8) u72 72),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z1180,Z6494,Z1180,Z1180⟩,⟨(R u108 (R u99 Z2201 99) 108),(R (R Z7481 u55 55) u119 119),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,Z3326⟩,⟨⟨(R Z511 u78 78),(R (R Z4956 u22 22) u100 100),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1390 91),Z6801,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u110 Z2465 110),Z3572⟩,⟨⟨Z739,(R Z5480 u22 22),Z739,Z739⟩,⟨(R u27 Z1566 27),Z7050,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2778 u22 22) u38 38),Z3862⟩,⟨⟨Z924,Z6114,Z924,Z924⟩,⟨(R u101 Z1893 101),Z7235,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4454⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R Z4813 u8 8) u72 72),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨Z1231,(R (R Z6681 u55 55) u119 119),Z1231,Z1231⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R (R Z7566 u55 55) u119 119) u128 128),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3384⟩,⟨⟨(R Z588 u44 44),(R Z5120 u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1424 91),(R (R Z6881 u55 55) u119 119),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2560,Z3635⟩,⟨⟨Z773,Z5748,Z773,Z773⟩,⟨Z1621,(R (R Z7080 u55 55) u119 119),Z1621,Z1621⟩,Z2805,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z6194,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z7297,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u121 Z3136 121),Z4590⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22838 ok22838)
