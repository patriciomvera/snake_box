import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s21293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026926279431553064) (lf 57349) (lf 57349)) (node (lf 792726454291169416) (lf 8190993956846249820172) (lf 792726454291169416) (lf 792726454291169416)) (lf 6376104027) (lf 3277083)) (node (node (lf 106507) (lf 131956832239718) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 666610814203101198) (lf 1482805) (lf 1482805)) (lf 6913024071) (lf 3178857)) (node (node (lf 7895918115861830975622) (lf 999897533902471194) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311917) (lf 7674638249566820237332) (lf 68723839311917) (lf 68723839311917)) (lf 8121131061) (lf 125357413040152)) (node (node (lf 10671546511) (lf 8117197971152999383048) (lf 10671546511) (lf 10671546511)) (node (lf 1679499) (lf 990882084149575716) (lf 1679499) (lf 1679499)) (lf 9445881521099734106302) (lf 15302098972))) (node (node (node (lf 1597579) (lf 9297996777246626889772) (lf 1597579) (lf 1597579)) (node (lf 11812577420) (lf 693631312455745548) (lf 11812577420) (lf 11812577420)) (lf 68725718556701) (lf 3473719)) (node (node (lf 1171471) (lf 98415418064904) (lf 1171471) (lf 1171471)) (node (lf 2023609) (lf 738668408912248846) (lf 2023609) (lf 2023609)) (lf 8389484589) (lf 3252619)) (node (node (lf 10268876937) (lf 2023494) (lf 10268876937) (lf 10268876937)) (node (lf 8523341855) (lf 8191345242015231868948) (lf 8523341855) (lf 8523341855)) (lf 974935) (lf 878307491057238046)) (node (node (lf 105563720745112) (lf 8191020976244990836744) (lf 105563720745112) (lf 105563720745112)) (node (lf 5302181903) (lf 15972810812) (lf 5302181903) (lf 5302181903)) (lf 141304359002361) (lf 105565196386356))) (node (node (node (lf 10000343173) (lf 131953073061934) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176731410598) (lf 114358605185036) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 53332690001951) (lf 3162439)) (node (node (lf 10134659219) (lf 12013633548) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 1071934784022298638) (lf 3825541145) (lf 3825541145)) (lf 1080995317913796782) (lf 3309953)) (node (node (lf 15944730714125) (lf 1112511165563125808) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705601592) (lf 8117360110635189665818) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16980599003) (lf 1144021520219095098)) (node (node (lf 125905692565637) (lf 9127378952) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430134419) (lf 140753461313646) (lf 14430134419) (lf 14430134419)) (lf 3162371) (lf 16912449632))) (node (node (node (lf 11208351879) (lf 1135032463308849216) (lf 11208351879) (lf 11208351879)) (node (lf 132503030833321) (lf 990868890010042380) (lf 132503030833321) (lf 132503030833321)) (lf 70925010329681) (lf 3490133)) (node (node (lf 7822230220957885309074) (lf 12013649934) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126004372998078618) (lf 90169885884436) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2056437) (lf 1867915)) (node (node (lf 14832345237) (lf 1112510068198965328) (lf 14832345237) (lf 14832345237)) (node (lf 2654212) (lf 8191345245313766752282) (lf 2654212) (lf 2654212)) (lf 141304224719069) (lf 126456924258400)) (node (node (lf 1384489) (lf 1071931485487415304) (lf 1384489) (lf 1384489)) (node (lf 14967038103) (lf 999920069864292412) (lf 14967038103) (lf 14967038103)) (lf 3244301) (lf 774704904257503260)))) (node (node (node (node (lf 155655) (lf 1035953269895905320) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 6051198665889813790732) (lf 1417261) (lf 1417261)) (lf 14832853203) (lf 3457315)) (node (node (lf 1171595) (lf 1144050660095803512) (lf 1171595) (lf 1171595)) (node (lf 101716973625493) (lf 8191020979543525720078) (lf 101716973625493) (lf 101716973625493)) (lf 135255434215590) (lf 3244397)) (node (node (lf 1261021641035644936) (lf 98417297113124) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 68723570810909) (lf 990873288056471572) (lf 68723570810909) (lf 68723570810909)) (lf 16712114405) (lf 1144021517937393688)) (node (node (lf 14966841503) (lf 5460875831733246869512) (lf 14966841503) (lf 14966841503)) (node (lf 1925259) (lf 9445804912619148918820) (lf 1925259) (lf 1925259)) (lf 2105473) (lf 11275075624))) (node (node (node (lf 7158066364012550996100) (lf 9298023798844391161900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 8191048000041778364428) (lf 26941189316623) (lf 26941189316623)) (lf 12839492372788973043740) (lf 3277117)) (node (node (lf 9961593097067773902854) (lf 999873890375589896) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564839) (lf 114358739402766) (lf 1564839) (lf 1564839)) (lf 200119438622764) (lf 3449251)) (node (node (lf 85232590831888008332066826) (lf 16577691740) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114341567) (lf 9445804903823055896596) (lf 17114341567) (lf 17114341567)) (lf 2023639) (lf 878304193461829676)) (node (node (lf 10699552943005363372067) (lf 693629114103578632) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1712209) (lf 14898937926) (lf 1712209) (lf 1712209)) (lf 141304358969537) (lf 16107651130))) (node (node (node (lf 11074183301) (lf 125356405948468) (lf 11074183301) (lf 11074183301)) (node (lf 26941189365801) (lf 140746884644876) (lf 26941189365801) (lf 26941189365801)) (lf 52232909938719) (lf 3162443)) (node (node (lf 1220629) (lf 135799081762828) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 9445723835731228196878) (lf 12416622745) (lf 12416622745)) (lf 141303419363537) (lf 13087604776)) (node (node (lf 51129237069837) (lf 130853897093180) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575601) (lf 990876586591354906) (lf 12953575601) (lf 12953575601)) (lf 17114816699) (lf 1116999922857476160)) (node (node (lf 8412526037914533249156) (lf 130851011411976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6241820693) (lf 999895880608301104) (lf 6241820693) (lf 6241820693)) (lf 3318163) (lf 16913301628))) (node (node (node (lf 1188972292462395396) (lf 139653279187070) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8855301943827497320616) (lf 8117504218126684389388) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1585337444088905808) (lf 3490135)) (node (node (lf 2080579607) (lf 1071955127135223822) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026781) (lf 8117306064141126238228) (lf 35738222026781) (lf 35738222026781)) (lf 2056439) (lf 16644595832)) (node (node (lf 1302559) (lf 1153035862406725683) (lf 1302559) (lf 1302559)) (node (lf 1468229558850871302) (lf 9445732849527552720922) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 139105000128732) (lf 139651063988320)) (node (node (lf 3825541157) (lf 8781587002582412951560) (lf 3825541157) (lf 3825541157)) (node (lf 16711868617) (lf 999913472794427462) (lf 16711868617) (lf 16711868617)) (lf 3211535) (lf 7084360458003596869660)))) (node (node (node (node (lf 1138821) (lf 1080990365681238056) (lf 1138821) (lf 1138821)) (node (lf 4094042157) (lf 666609715362562060) (lf 4094042157) (lf 4094042157)) (lf 14967070875) (lf 3440943)) (node (node (lf 1206988890263601156) (lf 1112466082901360648) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 516153) (lf 6493947546356924235790) (lf 516153) (lf 516153)) (lf 24160174120) (lf 3162479)) (node (node (lf 10268893333) (lf 1071955128611618852) (lf 10268893333) (lf 10268893333)) (node (lf 4362592315) (lf 990873288056553492) (lf 4362592315) (lf 4362592315)) (lf 16980549845) (lf 878304192388087836)) (node (node (lf 122606218043535) (lf 8190993954647226564616) (lf 122606218043535) (lf 122606218043535)) (node (lf 14832738445) (lf 120958090969136) (lf 14832738445) (lf 14832738445)) (lf 70927023808609) (lf 102266124582956))) (node (node (node (lf 2483101701) (lf 1035953270164340780) (lf 2483101701) (lf 2483101701)) (node (lf 97318524477583) (lf 738667309400621068) (lf 97318524477583) (lf 97318524477583)) (lf 995415378645057692) (lf 3522881)) (node (node (lf 96217938911367) (lf 1153019920025387016) (lf 96217938911367) (lf 96217938911367)) (node (lf 2023591) (lf 140747018862606) (lf 2023591) (lf 2023591)) (lf 13503584176538450182222) (lf 3219847)) (node (node (lf 102815008792731) (lf 15973376110) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 96767358402586) (lf 12819226783) (lf 12819226783)) (lf 17249018041) (lf 1144021519279570988)) (node (node (lf 10773096719422698307588) (lf 9445426594857286320136) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 184724396580942) (lf 122059750096976) (lf 184724396580942) (lf 184724396580942)) (lf 141304224686273) (lf 138551351017536))) (node (node (node (lf 4764803079) (lf 1080969476167958586) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474381414440) (lf 8191147079233580695564) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 140202699579551) (lf 3293515)) (node (node (lf 83418980732527781374738436) (lf 990890333708189708) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711688377) (lf 84672327663636) (lf 16711688377) (lf 16711688377)) (lf 140753663541456) (lf 13087703092)) (node (node (lf 51131384569877) (lf 122057803939910) (lf 51131384569877) (lf 51131384569877)) (node (lf 141300197695665) (lf 990876586591436826) (lf 141300197695665) (lf 141300197695665)) (lf 2072701) (lf 1117009268907638868)) (node (node (lf 6912598055) (lf 8117360100739585015816) (lf 6912598055) (lf 6912598055)) (node (lf 121510330785941) (lf 8191345257408394657840) (lf 121510330785941) (lf 121510330785941)) (lf 3383707) (lf 774702705234247704))) (node (node (node (lf 110512261111943) (lf 136354743648352) (lf 110512261111943) (lf 110512261111943)) (node (lf 434227) (lf 8191345237617185357836) (lf 434227) (lf 434227)) (lf 8634112179769926238370) (lf 3277149)) (node (node (lf 5838725143) (lf 1112485874916261908) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860085) (lf 9932603412) (lf 68723570860085) (lf 68723570860085)) (lf 2056371) (lf 878288798956634136)) (node (node (lf 52228882882575) (lf 1153057310265835630) (lf 52228882882575) (lf 52228882882575)) (node (lf 745551) (lf 11006427172) (lf 745551) (lf 745551)) (lf 115457138711704186634747998) (lf 138554572824700)) (node (node (lf 97318121824421) (lf 8781650052977196253192) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295834777) (lf 1071978764487606342) (lf 14295834777) (lf 14295834777)) (lf 3227925) (lf 125354795335708)))) (node (node (node (node (lf 1204359) (lf 6862999537914772619308) (lf 1204359) (lf 1204359)) (node (lf 4094009357) (lf 8781316788803793485836) (lf 4094009357) (lf 4094009357)) (lf 68725718605909) (lf 3326257)) (node (node (lf 918820095354028164) (lf 12013600776) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1515699) (lf 8781343811501069385742) (lf 1515699) (lf 1515699)) (lf 1007723) (lf 3309935)) (node (node (lf 10268876937) (lf 16577331248) (lf 10268876937) (lf 10268876937)) (node (lf 4228341791) (lf 8117504222524730900500) (lf 4228341791) (lf 4228341791)) (lf 16443416757) (lf 1144021518205829148)) (node (node (lf 12953313433) (lf 666607515668217864) (lf 12953313433) (lf 12953313433)) (node (lf 7449747535) (lf 573500) (lf 7449747535) (lf 7449747535)) (lf 70926889590849) (lf 139649520484396))) (node (node (node (lf 2483200005) (lf 9298276000423524368428) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221903) (lf 9445471633052583362572) (lf 131403519221903) (lf 131403519221903)) (lf 1826911) (lf 3227973)) (node (node (lf 783713206178758790) (lf 1112470481216372748) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825639449) (lf 999877188910546958) (lf 3825639449) (lf 3825639449)) (lf 132507192090799) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 17181892736) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356260913) (lf 120956614574106) (lf 35738356260913) (lf 35738356260913)) (lf 8389615675) (lf 107214464090164)) (node (node (lf 95119098552453) (lf 8117306057544056471560) (lf 95119098552453) (lf 95119098552453)) (node (lf 16107839688) (lf 130856648556636) (lf 16107839688) (lf 16107839688)) (lf 1157564759124410560) (lf 1966280))) (node (node (node (lf 9597689991) (lf 125357748912192) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783081) (lf 990868890009960460) (lf 106114751783081) (lf 106114751783081)) (lf 139652943757470) (lf 3244369)) (node (node (lf 117110136316053) (lf 1071955127001006092) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 7674539170375017906196) (lf 1531963) (lf 1531963)) (lf 140753663295664) (lf 14228676692)) (node (node (lf 14832345243) (lf 140749501890630) (lf 14832345243) (lf 14832345243)) (node (lf 1728707) (lf 8117504225823265783834) (lf 1728707) (lf 1728707)) (lf 8389566557) (lf 1117010368419266646)) (node (node (lf 15503532199) (lf 1071931485487333384) (lf 15503532199) (lf 15503532199)) (node (lf 1098999269653364884) (lf 120952453644348) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293449) (lf 1026913084486516764))) (node (node (node (lf 900812293645844612) (lf 139654083887200) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482931) (lf 9445732841830971326476) (lf 1482931) (lf 1482931)) (lf 134155788370084) (lf 3440993)) (node (node (lf 14429642899) (lf 1153057304226037780) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977645) (lf 122055723565076) (lf 35738221977645) (lf 35738221977645)) (lf 9224480056518695862450) (lf 878304192119652376)) (node (node (lf 10671579287) (lf 76974940848136) (lf 10671579287) (lf 10671579287)) (node (lf 1486246157188972554) (lf 130852890460196) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 141304358887647) (lf 16107372568)) (node (node (lf 97318121808009) (lf 6493893502061884063756) (lf 97318121808009) (lf 97318121808009)) (node (lf 136353804877976) (lf 8781650092559614853200) (lf 136353804877976) (lf 136353804877976)) (lf 3490073) (lf 1026916383826755624))))) (node (node (node (node (node (lf 90117) (lf 1080981569588084776) (lf 90117) (lf 90117)) (node (lf 828755251310133384) (lf 8781289767206029213708) (lf 828755251310133384) (lf 828755251310133384)) (lf 6241869851) (lf 3326235)) (node (node (lf 122891) (lf 136355549839480) (lf 122891) (lf 122891)) (node (lf 33538661720085) (lf 666610814874189838) (lf 33538661720085) (lf 33538661720085)) (lf 7449927751) (lf 3309929)) (node (node (lf 1253401) (lf 1112511164086730778) (lf 1253401) (lf 1253401)) (node (lf 68723839311901) (lf 8191147083631627206676) (lf 68723839311901) (lf 68723839311901)) (lf 8389566549) (lf 1035935126880305176)) (node (node (lf 14966579351) (lf 8190984947447971807240) (lf 14966579351) (lf 14966579351)) (node (lf 1794243) (lf 8191291207615796346916) (lf 1794243) (lf 1794243)) (lf 9445881521099733975230) (lf 138548935098396))) (node (node (node (lf 1335443) (lf 1026926279699988524) (lf 1335443) (lf 1335443)) (node (lf 11611177100) (lf 693631313126834188) (lf 11611177100) (lf 11611177100)) (lf 12839492374438441861204) (lf 3391803)) (node (node (lf 25840603750407) (lf 135798813409288) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564851) (lf 96766553096206) (lf 1564851) (lf 1564851)) (lf 24428642410) (lf 3375481)) (node (node (lf 12416393353) (lf 13960110160) (lf 12416393353) (lf 12416393353)) (node (lf 12953575611) (lf 9445723839029763080212) (lf 12953575611) (lf 12953575611)) (lf 2040055) (lf 963877533244899358)) (node (node (lf 12886196380) (lf 8781316786604770230280) (lf 12886196380) (lf 12886196380)) (node (lf 7449862223) (lf 17180917820) (lf 7449862223) (lf 7449862223)) (lf 141304359002353) (lf 15302295604))) (node (node (node (lf 11074084997) (lf 7084387492795500675124) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715618958) (lf 120955675049996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 53332689936415) (lf 3211591)) (node (node (lf 10403094675) (lf 9396215820) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 1152999578522927118) (lf 8120639513) (lf 8120639513)) (lf 1144046262788374702) (lf 13087473688)) (node (node (lf 33537051025429) (lf 12013060156) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664705601584) (lf 8191147086930162090010) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16980598971) (lf 954870336271843392)) (node (node (lf 6641602578041397330052) (lf 114358336749576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1744981) (lf 96761721356336) (lf 1744981) (lf 1744981)) (lf 3195139) (lf 15436906598))) (node (node (node (lf 1122313) (lf 16107765856) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 999876089399001100) (lf 132504104607917) (lf 132504104607917)) (lf 70925010313297) (lf 3359063)) (node (node (lf 7822230218758660702340) (lf 98415820718094) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 137451504287898) (lf 6493992585651732906004) (lf 137451504287898) (lf 137451504287898)) (lf 2007267) (lf 1867971)) (node (node (lf 14832345229) (lf 999913472794427443) (lf 14832345229) (lf 14832345229)) (node (lf 21743960068) (lf 8781641055673546145818) (lf 21743960068) (lf 21743960068)) (lf 1153060609606975708) (lf 16107724896)) (node (node (lf 26940786663433) (lf 1152996279988043784) (lf 26940786663433) (lf 26940786663433)) (node (lf 1108007568553951382) (lf 1071977664975962172) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293453) (lf 1026915283509805084)))) (node (node (node (node (lf 286727) (lf 131956697530408) (lf 286727) (lf 286727)) (node (lf 33538393350181) (lf 81373255860236) (lf 33538393350181) (lf 33538393350181)) (lf 16846135515) (lf 3309861)) (node (node (lf 1269899) (lf 1144052859119059068) (lf 1269899) (lf 1269899)) (node (lf 828761849185206420) (lf 8781316789903305113614) (lf 828761849185206420) (lf 828761849185206420)) (lf 135255904018598) (lf 3260781)) (node (node (lf 1261038683667218452) (lf 135800692457508) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570745373) (lf 999880487445430292) (lf 68723570745373) (lf 68723570745373)) (lf 16712114389) (lf 878288799225069596)) (node (node (lf 87421577519247) (lf 6051171642093026263048) (lf 87421577519247) (lf 87421577519247)) (node (lf 1053962173263921290) (lf 11811651632) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 70927023841401) (lf 15302197288))) (node (node (node (lf 1089541) (lf 9371810775139363586092) (lf 1089541) (lf 1089541)) (node (lf 61026184060943) (lf 8781343810401557757964) (lf 61026184060943) (lf 61026184060943)) (lf 139103053766813) (lf 3350935)) (node (node (lf 9961593105863866925062) (lf 999897532694511624) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564823) (lf 120955809267726) (lf 1564823) (lf 1564823)) (lf 24428642348) (lf 3506553)) (node (node (lf 85232590957989897477251082) (lf 14899634270) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325103) (lf 90170288537626) (lf 12819325103) (lf 12819325103)) (lf 2039929) (lf 963877534184423468)) (node (node (lf 1351717) (lf 7674539163777948139528) (lf 1351717) (lf 1351717)) (node (lf 184724396580942) (lf 15972810822) (lf 184724396580942) (lf 184724396580942)) (lf 141304358904001) (lf 12885688384))) (node (node (node (lf 1105927) (lf 131956697628724) (lf 1105927) (lf 1105927)) (node (lf 11215908654132681343016) (lf 792710504929165324) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 69825364451359) (lf 3195211)) (node (node (lf 29139004497941) (lf 98415686500364) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 8781650056275731136526) (lf 16711622837) (lf 16711622837)) (lf 141303419363505) (lf 11543863340)) (node (node (lf 51131384569883) (lf 135805658841148) (lf 51131384569883) (lf 51131384569883)) (node (lf 141300197744817) (lf 999883785980313626) (lf 141300197744817) (lf 141300197744817)) (lf 16846250171) (lf 15302459587)) (node (node (lf 8412526040113556504708) (lf 140746616209416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12544308438262509879316) (lf 8117504237917893689392) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3326211) (lf 16913399932))) (node (node (node (lf 9740061028098481635332) (lf 125358553432148) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1080969475564880044) (lf 8191291194421656813580) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 6913024035) (lf 3539287)) (node (node (lf 5838675991) (lf 806234503185203220) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 8191093040436098662420) (lf 68723839311931) (lf 68723839311931)) (lf 2023603) (lf 16912572540)) (node (node (lf 17044242358287) (lf 1153035862407045200) (lf 17044242358287) (lf 17044242358287)) (node (lf 12027736550504854511622) (lf 9445804907121590779930) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 140754468896988) (lf 136354744262776)) (node (node (lf 2751766537) (lf 9445669789237164769288) (lf 2751766537) (lf 2751766537)) (node (lf 14430052505) (lf 1071971067906097222) (lf 14430052505) (lf 14430052505)) (lf 3244303) (lf 7084387479601361141788)))) (node (node (node (node (lf 1204357) (lf 1144046258022760488) (lf 1204357) (lf 1204357)) (node (lf 3288702989) (lf 7674512144379207122956) (lf 3288702989) (lf 3288702989)) (lf 16846119067) (lf 3178801)) (node (node (lf 1206988891270258698) (lf 806222407751811080) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 466967) (lf 693632412638461966) (lf 466967) (lf 466967)) (lf 1925227) (lf 3211631)) (node (node (lf 84122774184073) (lf 11811577904) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 999880487445512212) (lf 4362592303) (lf 4362592303)) (lf 16980549813) (lf 878307490923020316)) (node (node (lf 8191210140077751713934) (lf 6051198663690790535176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 120960239378572) (lf 122057602613296) (lf 120960239378572) (lf 120960239378572)) (lf 70927023808577) (lf 15302230060))) (node (node (node (lf 73733) (lf 1117018063457157164) (lf 73733) (lf 73733)) (node (lf 131403519221927) (lf 7674584201973245181964) (lf 131403519221927) (lf 131403519221927)) (lf 1135028616763703452) (lf 3547567)) (node (node (lf 86871016292486) (lf 806222408020246540) (lf 86871016292486) (lf 86871016292486)) (node (lf 2023575) (lf 792711604440793102) (lf 2023575) (lf 2023575)) (lf 13503516619794991923246) (lf 3391869)) (node (node (lf 120407194837147) (lf 15972884590) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 10335256602) (lf 17114325167) (lf 17114325167)) (lf 1153058410315284664) (lf 954870335063883822)) (node (node (lf 10773132750418941878276) (lf 90169080578056) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 22549364817) (lf 130855843250256) (lf 22549364817) (lf 22549364817)) (lf 141303956250817) (lf 139650862661696))) (node (node (node (lf 4764852231) (lf 9298023806540972556346) (lf 4764852231) (lf 4764852231)) (node (lf 97318524526761) (lf 8781442889593360089100) (lf 97318524526761) (lf 97318524526761)) (lf 139652943790294) (lf 3342667)) (node (node (lf 83418980840616371454885892) (lf 1112510063635562508) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416524441) (lf 6493947549655459119124) (lf 12416524441) (lf 12416524441)) (lf 140753663541424) (lf 13087752250)) (node (node (lf 51131384569869) (lf 122053777408070) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559289) (lf 999883785980395546) (lf 17248559289) (lf 17248559289)) (lf 8658067549) (lf 1135023667417153620)) (node (node (lf 11342766243) (lf 74771488800776) (lf 11342766243) (lf 11342766243)) (node (lf 16443482325) (lf 8781641067768174051376) (lf 16443482325) (lf 16443482325)) (lf 3178761) (lf 1080981568514342936))) (node (node (node (lf 110512261243017) (lf 138553766936672) (lf 110512261243017) (lf 110512261243017)) (node (lf 483379) (lf 8781641047976964751372) (lf 483379) (lf 483379)) (lf 16376439010) (lf 3293533)) (node (node (lf 10671562903) (lf 98416223289364) (lf 10671562903) (lf 10671562903)) (node (lf 33539064438813) (lf 9932685332) (lf 33539064438813) (lf 33539064438813)) (lf 1859795) (lf 878296495538143256)) (node (node (lf 52231030431759) (lf 5239505895649074839560) (lf 52231030431759) (lf 52231030431759)) (node (lf 876623) (lf 114360215797796) (lf 876623) (lf 876623)) (lf 115457138711704186634747966) (lf 139654084452478)) (node (node (lf 92919941079177) (lf 5460875833932270125068) (lf 92919941079177) (lf 92919941079177)) (node (lf 16711852185) (lf 8191345275000580702288) (lf 16711852185) (lf 16711852185)) (lf 3277077) (lf 1135032460892930076)))) (node (node (node (node (lf 1335431) (lf 7084360466799689891884) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 6051225687487578062860) (lf 97318390243469) (lf 97318390243469)) (lf 68725987057749) (lf 3391797)) (node (node (lf 918828891447050372) (lf 16577003528) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564857) (lf 9445426598155821203470) (lf 1564857) (lf 1564857)) (lf 16040943843) (lf 3482023)) (node (node (lf 12416393365) (lf 1466428) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 8191291198819703324692) (lf 8523341883) (lf 8523341883)) (lf 991351) (lf 878297595452440606)) (node (node (lf 12953297049) (lf 666607516339306504) (lf 12953297049) (lf 12953297049)) (node (lf 5436465167) (lf 13959299132) (lf 5436465167) (lf 5436465167)) (lf 70926889394241) (lf 126455514972206))) (node (node (node (lf 172037) (lf 9372062976718496792620) (lf 172037) (lf 172037)) (node (lf 131403384938639) (lf 96766418878476) (lf 131403384938639) (lf 131403384938639)) (lf 53332690034775) (lf 3260741)) (node (node (lf 1204243) (lf 806234502648332300) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 1071934784022216718) (lf 8120639541) (lf 8120639541)) (lf 140203907735783) (lf 3441023)) (node (node (lf 8043618171440365453450) (lf 98418102419504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222010417) (lf 122056126218266) (lf 35738222010417) (lf 35738222010417)) (lf 8523833403) (lf 1135014320561684532)) (node (node (lf 125905692598437) (lf 8191093033839028895752) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839167571) (lf 140752253354076) (lf 5839167571) (lf 5839167571)) (lf 1157564759124345024) (lf 16913072252))) (node (node (node (lf 10134560903) (lf 125357211254848) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849705) (lf 999876089398919180) (lf 132503030849705) (lf 132503030849705)) (lf 1144036915530088606) (lf 3260753)) (node (node (lf 117110136348821) (lf 1112519959240359948) (lf 117110136348821) (lf 117110136348821)) (node (lf 11585104751533025091634) (lf 8117261028144852451348) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1007699) (lf 14362894422)) (node (node (lf 121506572230805) (lf 990906273405468723) (lf 121506572230805) (lf 121506572230805)) (node (lf 1859779) (lf 8191291202118238208026) (lf 1859779) (lf 1859779)) (lf 8389369917) (lf 1135024766928781398)) (node (node (lf 15503515811) (lf 936823494653034504) (lf 15503515811) (lf 15503515811)) (node (lf 1761367) (lf 122052099489852) (lf 1761367) (lf 1761367)) (lf 3326217) (lf 6641602571436743295004))) (node (node (node (lf 7379454317793297612932) (lf 1135043453861691488) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1532083) (lf 9445804899425009385484) (lf 1532083) (lf 1532083)) (lf 134155788370084) (lf 3490145)) (node (node (lf 10671546503) (lf 12013748250) (lf 10671546503) (lf 10671546503)) (node (lf 35738221977629) (lf 130851816718356) (lf 35738221977629) (lf 35738221977629)) (lf 2007157) (lf 878307490654584856)) (node (node (lf 10671579279) (lf 630578718649188360) (lf 10671579279) (lf 10671579279)) (node (lf 1679555) (lf 140748495257636) (lf 1679555) (lf 1679555)) (lf 141304358756543) (lf 94568469331996)) (node (node (lf 101716168319113) (lf 639588117598289932) (lf 101716168319113) (lf 101716168319113)) (node (lf 136353804779672) (lf 8781650099156684619868) (lf 136353804779672) (lf 136353804779672)) (lf 3522841) (lf 1080959579355201576))))) (node (node (node (node (node (lf 155653) (lf 125355600642088) (lf 155653) (lf 155653)) (node (lf 828759099802173576) (lf 9445372553860781031436) (lf 828759099802173576) (lf 828759099802173576)) (lf 6376087579) (lf 3440927)) (node (node (lf 221195) (lf 138554573095036) (lf 221195) (lf 221195)) (node (lf 93091568025198314593337380) (lf 7674512145478718750734) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 135255904018658) (lf 3178861)) (node (node (lf 13745439023113) (lf 12013830180) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538661785629) (lf 8781442893991406600212) (lf 33538661785629) (lf 33538661785629)) (lf 8389566517) (lf 1116999920173121560)) (node (node (lf 12819095695) (lf 8781280757807751200776) (lf 12819095695) (lf 12819095695)) (node (lf 1925315) (lf 9445669804630327558180) (lf 1925315) (lf 1925315)) (lf 9445881518900173848766) (lf 98967321215016))) (node (node (node (lf 1597587) (lf 1080969475228434476) (lf 1597587) (lf 1597587)) (node (lf 96768634421388) (lf 7674539165976971395084) (lf 96768634421388) (lf 96768634421388)) (lf 12839366271999406669852) (lf 3440955)) (node (node (lf 43433863667727) (lf 936847137911209992) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466535) (lf 9529950222) (lf 1466535) (lf 1466535)) (lf 24428494892) (lf 3408249)) (node (node (lf 1253513) (lf 16577593424) (lf 1253513) (lf 1253513)) (node (lf 12953575599) (lf 8781650059574266019860) (lf 12953575599) (lf 12953575599)) (lf 2089207) (lf 1116999920575774750)) (node (node (lf 12886196376) (lf 9445399573259522048008) (lf 12886196376) (lf 12886196376)) (node (lf 6375989263) (lf 13959299142) (lf 6375989263) (lf 6375989263)) (lf 141304359002305) (lf 105565599039546))) (node (node (node (lf 10000375941) (lf 9297996781644673400884) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 122055186694156) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 69825498701855) (lf 3227975)) (node (node (lf 14161191059) (lf 16577036300) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 8191345238716696985614) (lf 12953526453) (lf 12953526453)) (lf 1144046262788341934) (lf 13087506460)) (node (node (lf 51129237069845) (lf 16576462908) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806492703664705568816) (lf 8781442897289941483546) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 17114816747) (lf 963877535526600768)) (node (node (lf 8412526040113757855906) (lf 120955406614536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6241820755) (lf 936845484885590064) (lf 6241820755) (lf 6241820755)) (lf 3227907) (lf 1966308))) (node (node (node (lf 9740061028098481635332) (lf 126459139653734) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 132504104607913) (lf 1071933684510670860) (lf 132504104607913) (lf 132504104607913)) (lf 1585337444088922204) (lf 3408215)) (node (node (lf 7822230220957683957892) (lf 135799216062478) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738222026805) (lf 738671707447132180) (lf 35738222026805) (lf 35738222026805)) (lf 2007251) (lf 15436636262)) (node (node (lf 121506572181645) (lf 999913474472263760) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468229559387799623) (lf 9445723842328297963546) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 140754468946164) (lf 136352529055840)) (node (node (lf 26940786647049) (lf 8117504215927661133832) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430150857) (lf 1071978764487606332) (lf 14430150857) (lf 14430150857)) (lf 3326221) (lf 9297933718055750565916)))) (node (node (node (node (lf 9518673074317735018500) (lf 1117018063188721704) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 3288703013) (lf 6493920523659648335884) (lf 3288703013) (lf 3288703013)) (lf 14832853147) (lf 3506473)) (node (node (lf 1155085) (lf 1144046262183510118) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319140) (lf 9445399576558056931342) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8121016361) (lf 3309933)) (node (node (lf 1261038683667218440) (lf 1112503468176310308) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 95509714830349899919622172) (lf 1071938082557100052) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16712114357) (lf 878296495806578716)) (node (node (lf 105014032031887) (lf 78074452492296) (lf 105014032031887) (lf 105014032031887)) (node (lf 14832771277) (lf 11811733552) (lf 14832771277) (lf 14832771277)) (lf 70927023841377) (lf 138549740404776))) (node (node (node (lf 872488965) (lf 125357748748332) (lf 872488965) (lf 872488965)) (node (lf 11142112670088899641358) (lf 90169349013516) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 139103053717661) (lf 3408193)) (node (node (lf 9961593105864873598986) (lf 999873892053663752) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2023615) (lf 122055320911886) (lf 2023615) (lf 2023615)) (lf 1957999) (lf 3539321)) (node (node (lf 85232590957988797898440714) (lf 16577708126) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819325087) (lf 8191093043734633545754) (lf 12819325087) (lf 12819325087)) (lf 13872528070710259515448) (lf 107213927219244)) (node (node (lf 29139809902627) (lf 8191047997842755108872) (lf 29139809902627) (lf 29139809902627)) (node (lf 184724396580942) (lf 17180917830) (lf 184724396580942) (lf 184724396580942)) (lf 141304224751857) (lf 15302393920))) (node (node (node (lf 1006706695) (lf 1117018063994028084) (lf 1006706695) (lf 1006706695)) (node (lf 1369121227842879528) (lf 7674638245168773726220) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 69825364418591) (lf 3244363)) (node (node (lf 46732801155093) (lf 135799081844748) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 9445732842930482954254) (lf 12953526441) (lf 12953526441)) (lf 132507191877809) (lf 13087637548)) (node (node (lf 33537050976269) (lf 114361222430790) (lf 33537050976269) (lf 33537050976269)) (node (lf 17248559295) (lf 1071941381091983386) (lf 17248559295) (lf 17248559295)) (lf 16846119099) (lf 16107765955)) (node (node (lf 8412526040113757855876) (lf 792708305905909768) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14832804051) (lf 8191291214212866113584) (lf 14832804051) (lf 14832804051)) (lf 3514795) (lf 17047617662))) (node (node (node (lf 1188972293469052934) (lf 1135032464651026516) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1080969475564880040) (lf 8781587004781436207116) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 15504023779) (lf 3178845)) (node (node (lf 2080563219) (lf 12013699092) (lf 2080563219) (lf 2080563219)) (node (lf 33539064504365) (lf 8781388850795878055956) (lf 33539064504365) (lf 33539064504365)) (lf 2056419) (lf 16913031292)) (node (node (lf 34636696870927) (lf 1153057308252569680) (lf 34636696870927) (lf 34636696870927)) (node (lf 14027399305) (lf 96768029491236) (lf 14027399305) (lf 14027399305)) (lf 2089087) (lf 138553767518332)) (node (node (lf 3288670217) (lf 8781641045777941495816) (lf 3288670217) (lf 3288670217)) (node (lf 16711868569) (lf 1071977664975962182) (lf 16711868569) (lf 16711868569)) (lf 3293455) (lf 1026937273742688284)))) (node (node (node (node (lf 1335429) (lf 6862972516317008347180) (lf 1335429) (lf 1335429)) (node (lf 4094009381) (lf 8117234002149041668108) (lf 4094009381) (lf 4094009381)) (lf 9224371956933029675162) (lf 3211569)) (node (node (lf 9887652997285959254020) (lf 806225706286743560) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 516119) (lf 8117261024846317568014) (lf 516119) (lf 516119)) (lf 909419) (lf 3244399)) (node (node (lf 10268893321) (lf 12013928496) (lf 10268893321) (lf 10268893321)) (node (lf 4362592287) (lf 1071938082557181972) (lf 4362592287) (lf 4362592287)) (lf 16443547861) (lf 954870333855924252)) (node (node (lf 10671595673) (lf 81372987424776) (lf 10671595673) (lf 10671595673)) (node (lf 5436465223) (lf 130853695766576) (lf 5436465223) (lf 5436465223)) (lf 70927023611969) (lf 16107536428))) (node (node (node (lf 1409392645) (lf 1144039661221429292) (lf 1409392645) (lf 1409392645)) (node (lf 105015240155279) (lf 8191093036038052151308) (lf 105015240155279) (lf 105015240155279)) (lf 1135028616763637916) (lf 3178821)) (node (node (lf 95667109314694) (lf 666609714087493644) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361316282518) (lf 8781442890692871716878) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 13503584176538449985582) (lf 3416479)) (node (node (lf 6862900449933387776138) (lf 16577839214) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325151) (lf 10335338522) (lf 17114325151) (lf 17114325151)) (lf 2056315) (lf 107214061436974)) (node (node (lf 95119098552483) (lf 6493992579054663139336) (lf 95119098552483) (lf 95119098552483)) (node (lf 14027423944) (lf 140751448047696) (lf 14027423944) (lf 14027423944)) (lf 1157564759124410608) (lf 1638496))) (node (node (node (lf 4764917767) (lf 125357748863034) (lf 4764917767) (lf 4764917767)) (node (lf 106114751783085) (lf 9445525676248111906828) (lf 106114751783085) (lf 106114751783085)) (lf 122610177982622) (lf 3178833)) (node (node (lf 99516339658901) (lf 999897532962947084) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622825) (lf 693635710502256660) (lf 16711622825) (lf 16711622825)) (lf 132507124760752) (lf 13087801408)) (node (node (lf 10537361557) (lf 130853897093190) (lf 10537361557) (lf 10537361557)) (node (lf 17248559281) (lf 1071941381092065306) (lf 17248559281) (lf 17248559281)) (lf 8658067517) (lf 117660831187030)) (node (node (lf 11745435815) (lf 990866690986704904) (lf 11745435815) (lf 11745435815)) (node (lf 14832803989) (lf 8781650074967428808752) (lf 14832803989) (lf 14832803989)) (lf 3211529) (lf 131956697399320))) (node (node (node (lf 756688309476966532) (lf 139653278580832) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 417827) (lf 9445723834631716569100) (lf 417827) (lf 417827)) (lf 134155788370084) (lf 3318163)) (node (node (lf 14429659287) (lf 936847138716516372) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860077) (lf 114359142055956) (lf 68723570860077) (lf 68723570860077)) (lf 1859763) (lf 878297595049787416)) (node (node (lf 10551960982613777399830) (lf 5460866824533992112136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 647179) (lf 120957285662756) (lf 647179) (lf 647179)) (lf 115457138711704186634616894) (lf 1144050657881211000)) (node (node (lf 97318121824393) (lf 5682236762817187397644) (lf 97318121824393) (lf 97318121824393)) (node (lf 16711753881) (lf 8781641085360360095824) (lf 16711753881) (lf 16711753881)) (lf 3375385) (lf 1135039057962696732)))) (node (node (node (node (lf 1597575) (lf 9297969755648862617644) (lf 1597575) (lf 1597575)) (node (lf 11812577444) (lf 84671790792716) (lf 11812577444) (lf 11812577444)) (lf 53332555767837) (lf 3359031)) (node (node (lf 918828892453707914) (lf 1112485874110955528) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1515687) (lf 90169483231246) (lf 1515687) (lf 1515687)) (lf 16846282987) (lf 3391859)) (node (node (lf 1253525) (lf 2023484) (lf 1253525) (lf 1253525)) (node (lf 4228243487) (lf 8781587009179482718228) (lf 4228243487) (lf 4228243487)) (lf 1040503) (lf 878300893987373086)) (node (node (lf 105563720745112) (lf 7674512142180183867400) (lf 105563720745112) (lf 105563720745112)) (node (lf 6375989319) (lf 14764703804) (lf 6375989319) (lf 6375989319)) (lf 70926620958785) (lf 16107552814))) (node (node (node (lf 303109) (lf 9372080991117006307372) (lf 303109) (lf 303109)) (node (lf 131404458745999) (lf 9395732492) (lf 131404458745999) (lf 131404458745999)) (lf 53332690034719) (lf 3293509)) (node (node (lf 1812111379) (lf 1112479277309526028) (lf 1812111379) (lf 1812111379)) (node (lf 4362543129) (lf 990869989521670158) (lf 4362543129) (lf 4362543129)) (lf 140203907735727) (lf 3506559)) (node (node (lf 8043618172539877081226) (lf 936847140595564592) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 70922862567473) (lf 130852219371546) (lf 70922862567473) (lf 70922862567473)) (lf 17114833147) (lf 1144021519816441908)) (node (node (lf 125906229469349) (lf 96766150443016) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430150867) (lf 130856782774366) (lf 14430150867) (lf 14430150867)) (lf 1157564758855909568) (lf 1966176))) (node (node (node (lf 11208302727) (lf 1116998268757999680) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607919) (lf 1071933684510588940) (lf 132504104607919) (lf 132504104607919)) (lf 53332690051153) (lf 3293521)) (node (node (lf 6641530511650192507012) (lf 1153019920293822476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 104466155454618) (lf 8191048004439824875540) (lf 104466155454618) (lf 104466155454618)) (lf 111830139851395718072385586) (lf 1138784)) (node (node (lf 121506572230797) (lf 990906279244038224) (lf 121506572230797) (lf 121506572230797)) (node (lf 2654292) (lf 8781587012478017601562) (lf 2654292) (lf 2654292)) (lf 114852675792889672658288700) (lf 1144031966183538774)) (node (node (lf 15503581351) (lf 990866690986786824) (lf 15503581351) (lf 15503581351)) (node (lf 12618104422856248672278) (lf 130849266253884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178765) (lf 6862963500321660567580))) (node (node (node (lf 900812294652502150) (lf 1144050653250650208) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466531) (lf 81373390077966) (lf 1466531) (lf 1466531)) (lf 16376438948) (lf 3514795)) (node (node (lf 14429708439) (lf 16577151002) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311925) (lf 140747421515796) (lf 68723839311925) (lf 68723839311925)) (lf 8389599349) (lf 963877532842246168)) (node (node (lf 12819095707) (lf 630578719320277000) (lf 12819095707) (lf 12819095707)) (node (lf 1794253) (lf 792723699068698660) (lf 1794253) (lf 1794253)) (lf 140204578824415) (lf 98966515908636)) (node (node (lf 101716705222793) (lf 7674485122781442850828) (lf 101716705222793) (lf 101716705222793)) (node (lf 136353670561944) (lf 9445732885811436437596) (lf 136353670561944) (lf 136353670561944)) (lf 3162395) (lf 1026919682361688104))))) (node (node (node (node (node (lf 90119) (lf 1116985074618466344) (lf 90119) (lf 90119)) (node (lf 828759099802157192) (lf 5682263784414951669772) (lf 828759099802157192) (lf 828759099802157192)) (lf 14967087323) (lf 3522847)) (node (node (lf 1155211) (lf 1135043460841046136) (lf 1155211) (lf 1155211)) (node (lf 93091568007182266614972436) (lf 8117234003248553295886) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1108016365720846502) (lf 3195245)) (node (node (lf 31337759285257) (lf 98417297031204) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570810925) (lf 81368558567444) (lf 68723570810925) (lf 68723570810925)) (lf 16980582645) (lf 1135014318682636312)) (node (node (lf 14966579343) (lf 9445363544462503018504) (lf 14966579343) (lf 14966579343)) (node (lf 1925339) (lf 8781641061171104284708) (lf 1925339) (lf 1925339)) (lf 9408965512754617893054) (lf 102265856147496))) (node (node (node (lf 1597603) (lf 9150449846254446313516) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 8117261023746805940236) (lf 1433647) (lf 1433647)) (lf 12839492374438441861148) (lf 3522875)) (node (node (lf 9961448981879698046982) (lf 1112503466297262088) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466519) (lf 9530032142) (lf 1466519) (lf 1466519)) (lf 200119438622764) (lf 3424633)) (node (node (lf 1515673) (lf 14765416540) (lf 1515673) (lf 1515673)) (node (lf 12953575583) (lf 9445732846229017837588) (lf 12953575583) (lf 12953575583)) (lf 2023655) (lf 1144021518340046878)) (node (node (lf 12886179992) (lf 84671522357256) (lf 12886179992) (lf 12886179992)) (node (lf 7449731087) (lf 14764703814) (lf 7449731087) (lf 7449731087)) (lf 141304358969585) (lf 15302344762))) (node (node (node (lf 11074117765) (lf 9298023803242437673012) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 130851279847436) (lf 1450033) (lf 1450033)) (lf 69825364451415) (lf 3293511)) (node (node (lf 10403111059) (lf 98415686418444) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 8781641049076476379150) (lf 12416622761) (lf 12416622761)) (lf 1144045712696983726) (lf 13087522846)) (node (node (lf 33537051025421) (lf 122057803939900) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664571351088) (lf 84667093450778) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 17114816731) (lf 107215269396544)) (node (node (lf 8412490009117514285188) (lf 122054918258696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7852499029) (lf 990888681219342384) (lf 7852499029) (lf 7852499029)) (lf 3252619) (lf 16644866168))) (node (node (node (lf 1188963496369373188) (lf 16107995336) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 864788446912544936) (lf 1152998479011299340) (lf 864788446912544936) (lf 864788446912544936)) (lf 1585337444088922192) (lf 3424599)) (node (node (lf 7822230220957885309060) (lf 999897533097164814) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026797) (lf 7674584206371291693076) (lf 35738222026797) (lf 35738222026797)) (lf 2007219) (lf 1966275)) (node (node (lf 990878240020267148) (lf 1112511167710609488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1468220762757849094) (lf 8781650062872800903194) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 140754468946140) (lf 138551552344160)) (node (node (lf 3288670245) (lf 8191291192222633558024) (lf 3288670245) (lf 3288670245)) (node (lf 16711868629) (lf 990906273405468742) (lf 16711868629) (lf 16711868629)) (lf 3162383) (lf 6862999529118679597084)))) (node (node (node (node (lf 1106053) (lf 1144039660952993832) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 666609714691473420) (lf 33538393350157) (lf 33538393350157)) (lf 16846151899) (lf 3408175)) (node (node (lf 1206980094170578948) (lf 806221308240166920) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1098979476296319124) (lf 84671925010446) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 24160026664) (lf 3342701)) (node (node (lf 1261038683667202056) (lf 990890335318802468) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 95509714830349899516968988) (lf 936830091722801172) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16980549861) (lf 878297595318222876)) (node (node (lf 122606218076303) (lf 639585918575034376) (lf 122606218076303) (lf 122606218076303)) (node (lf 14027432077) (lf 114361021104176) (lf 14027432077) (lf 14027432077)) (lf 70927023841345) (lf 95669054717996))) (node (node (node (lf 1409359877) (lf 131952938844204) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567662002214) (lf 738667308729532428) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1135028616763703500) (lf 3440961)) (node (node (lf 81605370723245044522893318) (lf 1071955126732570632) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1368215) (lf 130851414065166) (lf 1368215) (lf 1368215)) (lf 69826438291503) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 15972810803) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114325179) (lf 8781388854094412939290) (lf 17114325179) (lf 17114325179)) (lf 17249018101) (lf 125357413204012)) (node (node (lf 29140078370853) (lf 8781343808202534502408) (lf 29140078370853) (lf 29140078370853)) (node (lf 22549241934) (lf 120960238452816) (lf 22549241934) (lf 22549241934)) (lf 141304224751809) (lf 136352327729216))) (node (node (node (lf 1543577607) (lf 1144039661758300212) (lf 1543577607) (lf 1543577607)) (node (lf 1369129474381430828) (lf 8117360102938608271372) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 140202699612319) (lf 3260747)) (node (node (lf 83417800140907063963435012) (lf 936847138179645452) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526425) (lf 6051225691885624573972) (lf 12953526425) (lf 12953526425)) (lf 141303419117745) (lf 13087653934)) (node (node (lf 51129237020685) (lf 120958292295750) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526449) (lf 936833390257684506) (lf 12953526449) (lf 12953526449)) (lf 9372081034554964132026) (lf 138551888470140)) (node (node (lf 3154452519) (lf 7674638242969750470664) (lf 3154452519) (lf 3154452519)) (node (lf 14295916693) (lf 8781587024572645507120) (lf 14295916693) (lf 14295916693)) (lf 3547567) (lf 6346382606463792283672))) (node (node (node (lf 1188972293469052932) (lf 16107995232) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1080969475564863656) (lf 9445669791436188024844) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 15504007331) (lf 3195229)) (node (node (lf 5838659603) (lf 16577101844) (lf 5838659603) (lf 5838659603)) (node (lf 33539064504349) (lf 96766955749396) (lf 33539064504349) (lf 33539064504349)) (lf 2056403) (lf 17047249022)) (node (node (lf 52228882915343) (lf 1153052358504087662) (lf 52228882915343) (lf 52228882915343)) (node (lf 13960290440) (lf 11006345252) (lf 13960290440) (lf 13960290440)) (lf 70927023726687) (lf 136355549569144)) (node (node (lf 89462576903014139050622984) (lf 9445723832432693313544) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 16711852233) (lf 1153042459476590662) (lf 16711852233) (lf 16711852233)) (lf 3326223) (lf 9298113862040845713436)))) (node (node (node (node (lf 1597573) (lf 1026916384095191084) (lf 1597573) (lf 1597573)) (node (lf 3020201997) (lf 8191020978444014092300) (lf 3020201997) (lf 3020201997)) (lf 1810525) (lf 3309873)) (node (node (lf 774704907278172292) (lf 806234502379896840) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123072213014) (lf 8191048001141289992206) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 876643) (lf 3285391)) (node (node (lf 1253527) (lf 11812134960) (lf 1253527) (lf 1253527)) (node (lf 8523358271) (lf 1153002877057810452) (lf 8523358271) (lf 8523358271)) (lf 16443547829) (lf 963877533110681628)) (node (node (lf 12953313437) (lf 6493920521460625080328) (lf 12953313437) (lf 12953313437)) (node (lf 6376005711) (lf 140749300564016) (lf 6376005711) (lf 6376005711)) (lf 70926889590881) (lf 138550008840236))) (node (node (node (lf 106501) (lf 1135039059036438572) (lf 106501) (lf 106501)) (node (lf 131404458762415) (lf 8781388846397831544844) (lf 131404458762415) (lf 131404458762415)) (lf 1135028616360984732) (lf 3195205)) (node (node (lf 95668115988618) (lf 806225706555179020) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362543157) (lf 78070023684110) (lf 4362543157) (lf 4362543157)) (lf 140203907735787) (lf 3359103)) (node (node (lf 8043492070650799079562) (lf 17181335680) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 114359544709146) (lf 1581121) (lf 1581121)) (lf 8523849851) (lf 963877534721294388)) (node (node (lf 99517413531813) (lf 7674584199774221926408) (lf 99517413531813) (lf 99517413531813)) (node (lf 16107839692) (lf 122060555403356) (lf 16107839692) (lf 16107839692)) (lf 9482770506747171700928) (lf 1867976))) (node (node (node (lf 4765048839) (lf 131956697677882) (lf 4765048839) (lf 4765048839)) (node (lf 132503030849709) (lf 76970512056332) (lf 132503030849709) (lf 132503030849709)) (lf 139652943790238) (lf 3211601)) (node (node (lf 117108525703317) (lf 1112511163147206668) (lf 117108525703317) (lf 117108525703317)) (node (lf 9150449853405299277976) (lf 693635711173345300) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1153054011731607728) (lf 1638595)) (node (node (lf 10537361549) (lf 135805658841158) (lf 10537361549) (lf 10537361549)) (node (lf 1153027620231119024) (lf 1153006175592693786) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 70926889361469) (lf 125358688460886)) (node (node (lf 11342766215) (lf 999873890375663624) (lf 11342766215) (lf 11342766215)) (node (lf 16443416725) (lf 114354578571324) (lf 16443416725) (lf 16443416725)) (lf 3227913) (lf 1144046256949018648))) (node (node (node (lf 900803497552822404) (lf 131956831207520) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 417811) (lf 8781650055176219508748) (lf 417811) (lf 417811)) (lf 15369781412) (lf 3375457)) (node (node (lf 10671546515) (lf 1112503467102568468) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860061) (lf 120956211920916) (lf 68723570860061) (lf 68723570860061)) (lf 1728691) (lf 878300893584719896)) (node (node (lf 10551960982613777367054) (lf 5682227753418909384712) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 876635) (lf 122056797306916) (lf 876635) (lf 876635)) (lf 141304358985951) (lf 10201333784)) (node (node (lf 101716705222821) (lf 78074720927756) (lf 101716705222821) (lf 101716705222821)) (node (lf 117661972889752) (lf 9445723872015111913552) (lf 117661972889752) (lf 117661972889752)) (lf 3424537) (lf 1026915284315111464)))) (node (node (node (node (lf 1204363) (lf 7084387488397454164012) (lf 1204363) (lf 1204363)) (node (lf 96768634421388) (lf 6493947545257412608012) (lf 96768634421388) (lf 96768634421388)) (lf 68725987057693) (lf 3424567)) (node (node (lf 7527046286980775231620) (lf 98415417982984) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515671) (lf 6493992582353198022670) (lf 1515671) (lf 1515671)) (lf 137454927306978) (lf 3506547)) (node (node (lf 101715094446217) (lf 1466438) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341871) (lf 9445669795834234535956) (lf 8523341871) (lf 8523341871)) (lf 974951) (lf 878304192522305566)) (node (node (lf 10604478616) (lf 8117233999950018412552) (lf 10604478616) (lf 10604478616)) (node (lf 7449731143) (lf 14898937916) (lf 7449731143) (lf 7449731143)) (lf 14167680482238421467232) (lf 102266661453876))) (node (node (node (lf 9463472261) (lf 125357748764718) (lf 9463472261) (lf 9463472261)) (node (lf 855780697969049742) (lf 9395814412) (lf 855780697969049742) (lf 855780697969049742)) (lf 69825498701911) (lf 3342661)) (node (node (lf 1812127763) (lf 9395658764) (lf 1812127763) (lf 1812127763)) (node (lf 8120705081) (lf 999877188910628878) (lf 8120705081) (lf 8120705081)) (lf 1144046262788374758) (lf 3539327)) (node (node (lf 1286173) (lf 999897535378866224) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241712) (lf 792718201510559770) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16980599019) (lf 963877535123947578)) (node (node (lf 125906229502117) (lf 9127297032) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698586323) (lf 140752387571806) (lf 14698586323) (lf 14698586323)) (lf 1157563659344281792) (lf 16643981408))) (node (node (node (lf 10134610055) (lf 1144019866924875840) (lf 10134610055) (lf 10134610055)) (node (lf 106114751766697) (lf 936825693676290060) (lf 106114751766697) (lf 106114751766697)) (lf 70925010329693) (lf 3342673)) (node (node (lf 7822122132367603810436) (lf 1153057303689166860) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 137451705688242) (lf 9445426601454356086804) (lf 137451705688242) (lf 137451705688242)) (lf 2023669) (lf 1597536)) (node (node (lf 10537312397) (lf 990906275217506384) (lf 10537312397) (lf 10537312397)) (node (lf 21743960068) (lf 9445669799132769419290) (lf 21743960068) (lf 21743960068)) (lf 141304224768221) (lf 15302418528)) (node (node (lf 8486285992611741450374) (lf 999873890375745544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14967038163) (lf 140746078863420) (lf 14967038163) (lf 14967038163)) (lf 3195149) (lf 7084324429206577840156))) (node (node (node (lf 900812294652502148) (lf 1144052852273938528) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1466515) (lf 6493920524759159963662) (lf 1466515) (lf 1466515)) (lf 1892455) (lf 3539297)) (node (node (lf 14429642887) (lf 98416625942554) (lf 14429642887) (lf 14429642887)) (node (lf 35738221912093) (lf 792714902975676436) (lf 35738221912093) (lf 35738221912093)) (lf 8121131093) (lf 107212585041944)) (node (node (lf 14966579355) (lf 7674476113383164837896) (lf 14966579355) (lf 14966579355)) (node (lf 1925325) (lf 8117360116132747804708) (lf 1925325) (lf 1925325)) (lf 140203773386943) (lf 102265050841116)) (node (node (lf 828759099802173604) (lf 8117206980551277395980) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794139) (lf 9445804943405474496604) (lf 1794139) (lf 1794139)) (lf 3195163) (lf 1026922980896620584))))))
set_option maxRecDepth 524288 in
private def p21293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c00d8ce491430e6c1cc8cf1072e0dcc64088a115822afc5618ab719ee15e42538abd0d0e1a2435886a10c2a18e422c83e111ca238c1ba8373197a27ec617898f007e04940d283371976094402e88a383c201d2450c39919e232041cb808911422f6c5ef8bdd128a250c66d8cf719a92286044839919e232041cb8cdf12ae277c4f088a11146278c67c857919ab115c22c840f016602dc030805f047a32ec1f64957811233c41cb8d0312ae335434386b10c2a02dc682c2271861340e1cc839719e2320468183a9048e159c26c87ca92af0e641cb8cf11902340c0448d05016602dc030805f044e255c2bc823d08ae1164207852907da247c65d43ed8a5206941f681270b720ad4273856892af0dd41b9837112ae255465d84a7034a068c34286870d12040c09f815f02ae1abc35886a1162a2d542fe86150be202f401780cf049e0b940964d0599ce28fa681ccfd19fe340467b8ce714c534066738a6699ff339c5324cfd8112336400780b299f7101c22b4cdd8d62185466e4cf993be27844f18cf7880e3312678c211173132062c4839707320e6c6408cf115822afc67a8abd19df159c6774cf58722058c2038457086210d42be8cf38a221592671c08719c533c6640808706e6129c34386b10c2a162405980b7001e089c66c824f0ace0cf45ec8cef88c61f02676c1ed04a132061b984a70d1a19d42f1839b06ea32044fd8ab71982024c65e8147006a04fc55e8a93150633ae0458ce899030dcc253868d0cea178c1ba80891902337c4be89d31982024c65e8147006a04fc4ee89a9133633a6061856a99bf02246714c8181120dcc253868b0d2e18a434386b10c2a0e5c1cc824719ce299452b8a63067a094412781e103ca089c51880b90032003c00d806100be339409f8c8114c2052c66f8a22990304fc46688cb080e15ac22b8a230afe050c15a8a11024e3202673c02d1981339618782810442070a671c059016533860618cdf882204da66ec24f044e02da66dcbdf0af22f7266ac37319aa2f6a66cc3910112335e0b1809899ab08442534cd38d0e0dcc2534cd1805a0242660c3731981333e294852508b533361be8ccb8a5214942294487854a13d424346838d060d82664c00900d1331e1c080b28c0b00b403446018d2e1802095c18702fe2a52076c12b025a03b43028176998b15e422b4cc3847e131a648c6850d1a1abc33a85fd0bc63242660ccb5012132fe1cb8ba8997b156c10c81531817129c60580928ce7329c3394cbb869a0d4c15a4cb986f60e0465bc27f04fa00a265acc0b094d30d601681ed186932ce29784f8996319d430b4caf830e1152644c037191132b60c08185056932ae01a80951953302c2524ca78cea1a322c1c38708a912de25b838a859314942c140d584f20354164828e994b06fc10e42dd84f60b72651c4c9076d179e2f386af0ba5328608e81a685370a7c14d81928ca7194c1bc4c9f8c6e195a633c5e50c56197a16ec32d05b9175e35085d68d6f319c35b4c9d8d621a1a64dc3fb07ee169c64cc50b0a651ae635c86b6992f10140b78128992b02f40944c9399060242648c08f000a04a2647c5e90c6f1ac431b4c8d98860d82645c129181a1772644cc85011d321e1ea8430990b0d7c641c5e50c5618fa640c3d501bd31fe32286a10bd507660908076803f07642444011803e004408e80de84b30c940ea8259047d31f6092807698f70e0463cc36d076931de09281a098eb0db41024c73879a13e2638c333097a07541224c6f82c210c262ec52305aa3172636c2a905360812635c2cd065209941ab45338a460b542994c3d8a4614ca06cc0d90861198e633866282eb05d4302c297187a1812634c151144d319e35c86a298cb0b141ab462f8c5e1a9e35486a698c709e4162828e98c3186c3524ad587aa0392318cad502922c222e7c5cf0c6117de35485f688db148c284846d053a14ca62fc5230a1a0b2c29945d18cc617442fa810a88db11b4244461b8d6a186a30ec5d10c3a0a5a60cc10b052e30642fa4c5d8a0e14ca2fcc4f1056917362e685f898b709ec292854909f10a3613c828c98b32db410b8a3a8a7308645c542db8a7209ce13982da98af1ae43314c558a7a1602629c11d18a305840d345f38d2e17ca2b5c40d026d0a2e13c828a8acf15ac2708566989f09ec16e447d8a2215a223bc47709c611f2626c29b0552080a55cca01158a054c55c4c4b8a2a11ca624c04718110d460af8087008a02621a5c35106960ad2341c63d091e17262e48682988f1294622cc2f18871a24620c6a10c7130fe1c8804502ca026261ec6a90c3d30ee16682d3034930e610d809a840f0764245420184020a741034c37811202d261ac091049a30ce2ef86b10c2930260438c08986307b41264c2f80660d82616c0910b8f17842e3863906c130ae34b8670985300f41b04c2782320372612c63d0c1719d43054c23879210a2610c22b015502460408090983f00f40f28c1d80a201a2055c0830155306e1ee84dd0cca1ad434e46418d5e190260cc6b90c39305e0fc8078982b014c0554c138bba304635785e6981f045415a4c0d8d5e17f22ffc5ff0d6217a2605c68d0cea178a604c38f0135301e1bf83b48cf719f433d4c0587760f72601c32f0a920b821a2c315068930061f180f507f906e615b82e5067d06d60da81b90051) (ReplayFast.packedGroup 6 0x15541c68551076e344420689e1095a13246728a67028e32fa4f0c40d158627841d18cd295870e346558ac3192934461c685550aa20dd41b98435027e058468c838d0aa210d40b0813f076e132464a8cab86ea0dcc68a83a31956298a676c381071a00142a88407086a058c6768005070208441c68551080e10d4217855502b205841e1813f06ea345c0b483b71a2213246898d15074e32244fd4d17880e0e342a884350aaa058409f837506e6345c68cca6719562c5a68bc37506e633146898d15074e32ac4fd4d1586ea0dcc6558a649a272a0c1d38b149a232d5c58b803b16a60d7c687c5fd0d5e18d2681cc4306bd199e35486669a0307541204cf987ca1152676c381000a154466ec38d080e10bc203818708aa0f940524cc184f60b7a65fc3750126178c450c6750d1a22821c0c381174932461c8808702c632421c0c00507022afa30bc6750c2e33b255fc55b174d0e061cb839b0702021c0028551048e0e440b18bed157e32466818cd897db101c21a4ac1893a126c27c4381800a0dd41b98381158232f45d34bd7830e33125aac089016d2b062ad8a60870300141c08ac1197e2e92561c16107aa10da560c2110aa20dd41b88407086a10bc09f816102b20f0c5608a5f161e2fb45a74ac1880e08441ba839b07322d544fd8ac115262a0c2aa80931586177466286af02d22f5a5aac399042215545aa4bed812600d405e85dd0bc21abc35085fd0be232425aac18719be101c21c837506e22fb467c8093005a17742f086af0d4217f42f88b5519ee2c5c6608b5696ab0dd41b88b1516aa330605e8c91825a0bc4069438184220e046608c9114bd33061088373072e32a4531438184220dcc1c08a5f195300dc5f84c91806e0dcc5f8cca901210e061cc839b06fa0844002837506e60dc42aa838113f62b045618cc502d205fc5498147192212921c0c0050aaa0e641be8381030e02cc5f6801917d604fc0a3814d033e04dc08e8ad697db299c6628a6497d70dcc10883751952024a5f4caf317d60e8c5f44af387320e5c5f848a186e61292002cb9904220012052c38d076900164508cc1071e0edc66088a1000a3374680838f06a20e9c5f684c90ace1e5c043824706e608740238099027e055c25386850d0e1abc35885fd0c2a343c0528af316a62cd2687c24f067a2eb25f6c37306e22fb458a84a702a2341e34586970ce2308a680c38f010e091c0b18d0499bb0e3c1a8837306e22a0c25386890d161a8434b86390ce2337455e8151184533761c7808702c602640158360914322845d24cc1800a228466e8d0119820e9c683457f8afe115a686c4e309da15a2683c2470442341c3cb85890ace34261c68c789a0f091c1108795175613245d644b989720e2a660ccc113f5340651f8ce7138133fe2bc84c299e3141c2b44cdd9982297a66dc13b026e10d41968cd58a860b7a664c35b09f12f5e2fe8b52819f055c067809893a7117c2134945859a0d5a451ccbb0349001604488a1048e25140028bd7071e3424002894511422f5c1c78351160e0dcc451816902f62d1c5a98cf10c06129c315868e914702241b980b3001e302410484a70d0e1ac430a89d2800b251404488a1048e001409f8d071145325658a83a31625228e04488a302f62d3c0a5814317ce30fc58748a3827e022467e80b317ce0064007814b01322d3c067c37d026d00161088373094e25144508211019e05a40c3817b174a0e3c1a880890d0e1ac430a89db000a016401f8c370132089c0ca88a30499276e1c780890b120cf41278227016a003c66c80990ace065c3d840058d0a1abc2fe80050746276c5a98ce5076d2d4e1ba83711929276e1db8957962a132458b40058d0e1ac42ea86850d5e17f41ba837116a6277c4ed8129000a3322067c8a1128a0844044837319c633f405980b7001e089c067838f0132057c4ab84a693b707b44ef495786e21a1c34586b10d2e1854338824d03da266c61189dc819f338c108837506e60dc466a89db094e0cdc34286890d5e1a842fe85f1034606940af815702062c3c5a780bd005e04b417280ce928b251452b821319812516108894512ae05ec66d8cc11445336e0a38a3e99a729940a38b5493c3298c0a38b5292af08444a2813f0112334c3588615016e068c1138337049d2516108837312ae05a40bd84a706ea1a344a286751446178c049495792ae33fc450821119ba336c66f833d1a1a0e8c1db89e1099234044f1495799fe22841088cdd048e0e34687816902f60dd41b989569a1f337c68683a313c208843ca87970992159a686ca6319ce277a67fc21101120dd41b9818719a602dc66f86b1044e185412684a70d1a19d42f1809303da25f24f0ccff13c1342e04481870166006405b837d071a115c199811d02ce04f413d854905bd342609f8d049a0f0e3c682c0991a070274023821c99cb2d542648b5699ab08441b98cd5094d330601b8cc099bb0dd41b98c0b14bd336e108808906e6334c3588615049e094411380b9001e006c02c84a703c2084412383750d161a3434b86750c52178c049897d03ca339451849d38112338c05b8d0513a533560448cdd0d0d30c630a8c30990318ac2f248a191420e6c55348a191420e5c0c38ba897bf016461b4b518c2a093a4abc4a7128a288c65e8b50928b0dd41b88c91147d19be358866e91cb)) (q (ReplayFast.packedGroup 6 0x5340a98b67164a2fec0bd8ce8850302240c380b7033e068c19282cf05020edc1da85ab061d0a061be845708aa16ac1f583b8849f0194002824f073a0e7c1408375048e0dcc10883ed071e0d444b18157194626ac25386850d0e1abc35885fd0c2a1a3402c8ce3007e2f7c0b48195044e1e5403a833d19a51a361c78ca3048e258c0ab835101121a3405b816913b61e522a3c54705911e565b48b53164d1a361138bbf067a092c0f689c687db08441ce839f05020dd41b98a4507da2edc2ad84a68c73340c2534629805a07b40488c3304a10dd61c683b70992091c648837304220dd42aa84a707da29121baccbf14f10a061ba837306e208441408bfb0ab6129c345868d0d2e19d433885e3085218a453b8037012918a61c7835107922c92140c211192a27c465f8a77007e3362127c0650112061c05b80b3044e003c140838f18120edc1da8209049e12f422c83eb061b069419b837316a21292127c065050202240c380b3001e185c03080b719be01946048209044e00141cf8373061a156c25386870d6218541278065071e0ed412383370c3306941208333061f0fac22c430d86e61862140c065048e0a04110830d0112061c05b823d05b20b3c30b80b3001e00644ae84bd06fa104422c83b502ce0f9408e81a518ca038a186c2110f290b665eb837d19450a0614080650c2e00141cf8247042218e426986170ace088441b428180ca185c0448187016e089c66f8005073e0dcc108828105b20ed4186855b094e1a1c3588615061e092c31481ed130918a667389c8861f0cdc0d181a507d6047422a841102cd0c365398c3513d90b660c3837d08ae16ac4f442818422019430b8089030e02cc0078019000a0e7c1b983b707720df422a8cf913ce156c253868b0d2e18a44f5830d061e0b64140813d07d6067c589c0e302cd27ae0c383b7066e27a60d18d0b0349279e65f8a728c2f02240c380b7071a101c66e83b708ae333c4ae83330c2d26ae2aa855b17f925ae02c8969808201d24b2ccd5086912e604484b885c309ec19682e092c70e3c0438d048f6713b424e8489098d1ebe1c783b68f571ecc3d585910f5d257605b84bd08ad12e605980b7003a12e2472c27b05c1233e2aa855b15911e7e2ad8bb88f23084c65f46398aaa156c5ff4619988e27b230bc5a318a917c61b984a707db1a3433a85e316250196002839500ca2e6a19dc1ed04950ce62be845280cb00141d0839500ca2aa2076c1250349033e67b8cf480cb00141ce839501da00141ce839519be2ec44e18005072a0e7c5d980cf000a0e54108808900ca02dc1138cfd06e6093c30a86b10d0e129c04480b300be01842aa855b12c225745fb8cbb0675033e04480650166003c00c80cf016e08f410883388677022405b823d0166017c030857917ae116420783ec8673313c113824706e60ce419d84a68bcb049c0d2433b8d0e1ac4618433985d60bf43c8879f194a1e9a032c005073a0e5403280ed830e2ec2032c00513d202241ce839519be019409f833901da25fc0a3814d135633a44ce433986722fcc0a98a6a867304fc19c8a69029605445128ce114250ce609f8147029a054c65540ed81da04fc044833914d6051c0a68b5b19d22c6a19cc089080e33dc667857f067208441b98555094e339c347833b0c561862167c1a3033e0b3c1ab433b919e04fc1088089048e093c128822703c2079405c8a330032003c00d806100be04dc15a8a250442050c0e1828914250ce609f8a6f028e053458f40ed99be0cf4076897f13ce27ac0a98cf713c903b6181833d04220ce40768ce714d229bc0a58bd70822289219ccce714d503b667b8ce714dd019666f8005072a27a4108839d06ea0dcc032897f13ce0ce466f837506e633dc4f5855518150196002806501da0e541088089048e0dcc19d839519c903b61ca8211073a0dd40768a6b0126185c2f140ed93d233dc1ca82110112091c1b980ed0677339c25386870d161ac434b86150c52093c128822703c2079405c88e5146503b61ca82110aaa29bc0168c2c80cb337c002839513d20844044837506e60194076897f067332f44f240ed800a02244f4821119be01940768373188a129a0f1c6a10c7230ba076c55b072a0dd4534802d0126177c35885d519d9019619e839d072a01944f38cf713d5019619c833b066e0e741ca83750bca29ac673802d0126154417585dd0bbe178435786b10d4217f42ea85f100ca2d6c0ac840d086615ac0d083c30176030c08180d1163501961ca839d12ca258c02883a106ea0dc4076812d03c602f40328d1116351796028833906760cf41d0839d072a0dd41b8840719ee29bc4b5896919ce00b4049855105d617942ee85df0c561abc358863f0bfa17541af80690786078c21980ed02b22d7a4f4c373072a0e7c1088a6d073a2fe40c38cdf13d200b45f84d11820605840d04ced83da307234ec69d09b933962ad8bae99a707841254cab96b2338458c4c9586e6311a646c01b038d2c7e58f8ce916bd2d4634386b116a12c4e1ba8092957f00dc6164005800a2e624f0c01d0715255e337865687031a1c3588656800b00141c08abe80df022c0bf8ce080db01bc000806c87030e040028ced13c208441c683b7010e30fc2aa8b130746255c1b98c8c96270dcc5898c8d80762b0e64684a493c300141088ced0702) (q (ReplayFast.packedGroup 6 0x2b1e023821b012d2b162bc8452957302f40a28128953303dc07d8028952b304405446a18d4204ea543c553095512861e4803b094210a416789ac94b7006403b4a29870e3312501c67106c12806092807c93ff003c05949f5881201d24f8c04d184127ae1aa81a493d3120c259436b898e116423f83db06d51afe1aa84cb04d9189e31386be93cf053c01a809493b7055436049d7882233124d6c3c906c5045608a86a88d17012434549ab8c3212ca096c403017a04b24c8c48306d125a602181f900e9259606181368be30d242f84963805a023a4a3c11912d1251611c8c368d1b10143464903809a02a2480c21319a10446088811b0569239e11c8b548afb15f466047b3809a02aa360c0c301bd1ad60d482968d6715241978cc08d6305bc33a800901511abe24a822b09691aa60fa81fd056917961a785e48d4309ec4b2469f89d21eca34ec08119111a6e2948c008d1b00d43464691872a0eba33ec211061d19d60428c968c67021c61c43dd8a420f722bac521180914b628d852c8a3b14742ba45718a3a15c22b9c51d0ae504be042812e825b02140964129810a04a2056c08301590a161388284850f09c414340a78106029a057c083015d02a604180a883730c440dc408f8102023a049c0810125025604080948c5709ec66a40b7816e0e5457946278c66189a303c6330c0d17ee31985fa8b871aa42e145cb8c56172a301c62b0c0517be31585ee8c431ac4310400d8d620032334c67d0cd1198633e866083531a6c0d446518d6a1a72327c6b50d65188e35a86228c9b19d436045c58d421712322c6a10c89182635786088b831abc2e0464b8d5e1a4226ec69f09b90de632783788c9319341bc46218c960de230fc65106f118263248378852f188414b45c38c3e0a5a0d4c609035100362e1800c8b97172c00645c58b8a00322e0c5c10019233e0ab809906fa04da3cac3a10106305200fc527003d1e462928c548b0f16ac635456b811615aa103c527040d04e604581388277022c09d413d811604f205cc08901710b8e13d82e28b0b14942c345818a4a160209bc08b026d0276043809c813f021c04f4097810e025a275c5250b090a3e13c828e8913149c24444858a4e1212245c527091511c61ad847081670224059409b810e026a04cc08701310f8e29483e2890f13ac24346998b5a317234bc087187d1a360408141017a322c04a468b856a046c343c28901b919c631b85d48257102c095463984620ad230cc6750d3117f62b784b48673046419c45f1869e10222efc049038d176e04185d50bd2019c0548103097305a40cf440980b61022209c349046e09b2204c05d05690ce619c80de877f021c1c88cd686e3101c22a4339803201d216fc0870722058c01f8098850318ac2ed407f842e2dba03ec07d001e01fa11dc38d076d07360288604838b073400a81c4816b0224030823b016904d61df84148257102427c40b797d20e741cf8bf880df16ec67885bc800b01bc00283a1154a01bc0328005073e0e741238089025604fc140894717ca258c52d830f06722f840a4814f16962c2c0bd80c3016e04dc09a823d05bd0ce609f838d19460edc19c8b0b02822d2c0bd840d09710ce61238c9513ae337c08c8185034e25144b54281825604fc032824705010c3e1098a3c825701bc002812b073a2e7a186c5d5049f1ac42ef412b811201bc032800502560e3c1278187076e0ed405b80b3044e12f4007845918120fac104830c849f0e3c044839f048e0edc0c380b70166018402f84d3071e0ed44a58949048e32ec30c412b80de1e4451e40cf805a33b2037c065000a0e841ce8247049e01bc067813f12c604fc4738a011572051c0a6838d152e2a24045840d0186336a067c211073a0e841cf8acb019e2b142ad85f114020e3c1a883b519460dc2067c211073a0e841b9838d17d628040438163013200fc623899080df019412380cf027e258c067813f049e0194002839f07420c3c19c812b02a6052c0a889f500de27ca095c13f13fe051c0a6812b152a2a1c0458ce086730e3420380a517da10c4651851107ca0ce42b2437584f6300a187c13f1406051c0a6815315322a2c563808b02fe33a2167c6710d2e18ea067c065000a0e841cf824f059e0dd41c783b7076a328c1a883730422033c0b4830f094e1a1435785fd08260dc40958b53150d104e043840702c60264218801707ca12dc229430f919e058c18740cf871e0ed465183510742033c555837186e608441d088cf094e1a2c34b867106e210a41b683c9188e26221f6c40708610dd600283a1049e2fac4fb430f8aa22fb446742cf86e608445f58a03071e0d4454582cf158e101c0b18bed086200ec2a883c30c710b3e1b983710ab6341c253424f80ca00141cf839d048e093c09f828106ea0c3c4b182cf02f602241b9821107da02d402c8413188e260a209c211028e26b45b4855519cd0fb6108817b027e089c11d8a45028e05341f6890112062b7408c896b195a0b340d343ed828e30d44d642cf827e022405b823d059d0b7e20982de861f04fc044830f14ee0e3c1a88099164a003c0a180b302f62d9a1bac13f0112091c1ba896319460df41c683ed02f604dc00c80b287db0fb4538814b14510fb60a3815316c10dd609f808906e608441878a77071e026401f8c4713e10c3e09f8089028e) (ReplayFast.packedGroup 6 0x4a23efc9f104560932309c3a50fbd0936309824c9b7b13e4560835b1a6536ee1c783509b7301841204db78b62069a25ac4b5015536d602989909a371ecc0e7804d015200b403380e9063a346a646c12100f917b60078c8c896b17b430c84b498ab00c462a4db3873e36826d8c1030349342e1cd804d075e342c03441cd8d22342c0e64c1d807e30222e9c0510ba630720bcc39102ba30ca063c0c702f204da6d7c1f904dd0ec622e8397076136b62ad8495196936ae01986571b5318dc1b04da7827e30e26adc3a11ab535e66bc836097f3014c608864117f202aa6d2c38f0c65356e3208c1100a6356c0548da387b635aa6d0c05106d1367e10980909b3b02cc0d2805f00c232ea149c4e307b1043e07885748213043c14981089b370aec2964d99815602a40348d9101d20c740e78d1b85823062630c1471a8d2b560a386b09207346c03348218cbe0ec21e5c3bb07950a1e6308286903f0e846ad481d87360eb240dc0bd0ce91f7e0b789028fbb053404747db8722058c04e430589fe14b217fc33509d50bce17f830505e6210a177c7dd05d21f6c17287de85d31f7417482ef1035206613c827f15a90c2613c83091042207417b87da8fbb1f7440c82fb103d208618482f105de1f92184c27b04f2208440c83090fb931665178c589b2f365410a8219145936566ca8829103a0b944104d959b2a207c178881a9b2b0bac17e88189b2708441068b6e9b2300cc0334d8f806e02426c6c1e710151ac66068c11074a1ac26c5c24f0cae0eba0d9c1e7050606ca641cc83012936266878128984b0d8461281b29b0f0134029897c8ce319c460e40f981f200a26c2c3871b07149c29284c6814f01340534d81887e15d20e0c1c108ed35fe02983a1015d35f61078c929af70e6c1d74d79993e0eba517c213041a08445174c93806e324c1af4d7787362aca6bac3871ae7149c29284be9ae3014c02689cc986301340344b4b80662d2a4fccabf13f1215e05e81431861212e442885705e2212a618cc310bff17fc33a407b881201ea6b7c013001e04026b6c4950732182254aca950bb935ae0b484549ad300fc03b4d678cae359631b89ac9ac710041cb86209ac30d5409281a6886f014c1b4443388660df421b40fb871e0262079c0fb01e601da6afc013013132d665a80949abb05642b54d5b80a60d9a6acc41102fe11526abc12d01a60bc42144d558ab610a255cc4031571354e16784289aa306240d2411b82360d3c0d34d4f859e10925dfc11900820d241a78c01081203045df4d4d82f602ca66fc17b19bd352e02883669a93327c1af4d47806e023a6a2c1d503fd350e2fd867e8273104409c454181d2043229fc53f0a820e2a6a0c31f0ae534fe007801b039508f611e8d3d830a2d5269dc39102c610c206ac51301a918be18a83418b320afc296862f068134e66178c4718820dcc32c83ae9a6f0e6c1d7865f015534d629e82c893a710044e94ce9810605bc2028ce9015134ce203838a9a630e641d74d2f80a234b669489909a57123c2e486469a53340c3484d278436027a692c3350b0934660ab8d189a4710c421b83ff0aa2333e3048685094d18ce02386328b07160c22983350b01259666789649a43061c0d24d1f82b210342184d1d808a059404f4d1b9a160eb208bc127022e0ad268cc17f033d345e0aa817f12c92ff62088bfc8b8b17142f04d15830e02ca689c17f034534461aa826e8cbf17bc32f4cdb9322125466d4d0b8502197a683c57908b134161aa81a697870e6c5e14d038c8a196267ec94500c233c2633c02d0d222f76633809097b7100c3104603817a180a5e1c395072e0e645ee8bc3156e2f6c67cc18711cd33d60c3845699e3239c11c8cad069e07dc1334ced806a0242309cc110c2533a62f78652837f145c0df4a038066280a673c54311c93396090896a836330940d84c1f850201a20c8c1910165280e5018c1e8c3f329c30f4ce1807a0d8a66ec053074202a266dc6450c91335e62f83f899ab101c0b28c86837f06fc14640ad845602b262ec13b18ba04da610c3a71841334e11587950bd619144c8454987860d7a197c549065e1602667c32d027526b601d89ac86f330ac1bc45d38ba633163208990997f327465e411f856a047c4b54cbd892a1292655c3a30c1118e60598639186d32960908c9780b225a231cc3310c71305e0218059182d32560ad80c30275322e203842e9913175412789628cc3101409444dd8cc21372360c15b0d8131ae02083d50242037a62ec32d0c5531560f58c1c987f01340334c39806e171e2e3808e8847117c2114c33807e0262601cc030f2930c61d2816f0159146606e851901bd30b60c38cde982b02d4607ccad19bd302e1cf848306c930160928968980717a412780909803037406f851905192ff60bf813697f30da45f9c22708fe13025f8c5c909212b2e1cf8aca97d70a040354bd7874a2f5a2efc5df051d039e1b48c7f0f290386073801301c12fa609381a697cb0cac3154be1829e0f2434e4bd782de02a25dfc6a900e92d862df85bd0a7a16125afc32f0a9216124c8c39f13212d4e059805f056927c61d389f096a301442e5863f06bd2d2e0f680690ce20d7a593c04300b207e458fc12500e9180e20286530c0604a2585c123181d2bce1b3835f15bb190431a4acb86c2120c31a864106d1)))) (q (q (ReplayFast.packedGroup 6 0xec432b86550c6e30a4715812303e6000c49a860a800712542b9800306c1182e4988c0e84970e5459c8bb9010a101412589aa86232edc5de8b3b13560214201824b8002336a097c059024a00fc03a88cf05be02d46718169119204bc15081ff12520ec432b88fd1c1a23bc72a815f0786025c0d9c1b701c104be464803f119e0b7c0978b390762195c31b8c29135a2cac47d8de115a104be671816900b20b7c01f812f19720d444768e0d124d04be464840519c606040b48bdf044e016411e8125007e01d40f082df1c5a30541668819025e0ec470686570c6e30a4570412f95ee2dd405e8c29041a18f431a8ca71962182c2e48c0d0956092c0d98491025e0c441a048c999c605a401f88cf05be30b45db892b1676383449688b980b2049401f8075185a30541668af91033057c0d3466b880a188434940b9817228ea2fdcdc71851156623183b280db19ac2fd8c1e809f058406f400988c638940198c2f03da34e431e863b092201a40368211194e17cc1618009009e128c2ac841f083614b435286ab0c36173414280d3021518562ad814b084d02e66d580b883f716943c840b9817225e2091c043024637f205cc0b90c2a04946168005103207ec46988c911ae1174108855b07560e061c084aa83f70164021807503f607cc607481989ce13c427a8e1b118e38d446840b9817218561128a2f08ee1e4a060c52307f502e60928c2d0086001405c816118d60f5440c80c1018a39a41f1852307f102e602c8125008601d40fd8a1701720004001803b117222dc5088e69182a056450c8a07080a336a05cce4b0422010c46280b909ce13d423982211c2d02e602c8125008601d40fd81f303c232b405c81a5044e0cdc1258da90c29285e61688d7142e298c46a803b182a26ac53b4e4b80b20494021807503f6295c46488c71cd230540b08a5d1c96283a735c325048139a60218059024a067c03a8185030238b233fc361188612a2303c4950ae505de2a88432817f26b431d8c2b0be618d460683c9028a02f42018e0d025a03442128429017e0c642a9817708ce181c33f4c1b892a0e7c30443c7878e0f1460d4b4197a234fc5a04dbd8abe15846de4e678c6a30ba732c0331af1398e1ef84f885c7152c1714e61885e0f9c2da4e5f872e35e272ec2091a7138ae5bb8b7916560e5c7154e319cba17526d5cdab1c6139261ef8ac489bb021472443cb877613741e54e5d8c6e30a24cfc9991346267c72dc2110ab6396624a84a69caf26b44e24e558c6e0d72729c3951af139466d586908b6f15a42db4e4f892a2eca726c21d012d392e01d89ab890612541b08ac30d0618f412489aa9c93100c6b64e3f892a38fa723c5551c8b18f4721cca70955180e042860296172c2c6144e419a7e2cc271fc03d041a2b0a71ec27904fa072271dc3f1085d38e61ca8397179138de24a8b949c6b11cc2b4855b0ed937ee01d83c91bf5389e1d786570c6e389a719c5790b7938c600283ae9c5f09e413e84e709ea11cc0e441138082044c06080de993f1a4464f8c289c5b07ec0f982b49c57125469f4e29807a35e2330c13f0cc1389e01d83609c4b00f41068d7906e62b0a711c4951585388622885b89bff063c6ff813c999f12546674e1f994e12a269fc0851a7d387610684a4825710d421983d3025532562068c949c37022402c8043196d386611a8b55064e09aa70bc27904fa072a0c8c05f0321116e2928529030e116a70ac36f0dad384e03086389a9f0f246a789ac9c23321404a4e0f846a061405c4e0d935a343c55c4e0b87320e5c5fd4bdd97ba0eba704c45107f134fe2028608838b071469f825b186d381e02889909c0b09fc13d813a9c0718ac09d4e0188c20eb22b5c15902f615ac6ffc019016537f60fd80749bf70d7c64f83b29bf3061c5aa4df78a2e0a325a9ccad16a537d629480fd056917f61d185fc911b120c2b7888c92d7044c4b54df386c236b664f83b0836300f40d84ce9843236b20d9c03903652d461d28ce892bb00cc5a842f381122572174c2f305d118be27e862e9be300f456544a186ee12823eec03b0fb914e6109853880ff086403f4def899e08ea0d4c275035110de1d084369b9f0c6c6e74cd5872233524ebc17f13ad04b60a2812c9a3b0e4468e4ded873635e22efc5df038937ae20681590869351e1b08c9f1a61276e020811913b5171613b8275006e17146a34de98c6a0d826f3c17d0692068a675c15b19d536460288d909bcb0e546d04b0b993e0eaa08acb0b00ee045403c4b0b80ba016c58586a900f9334e0298cd298fb016463e4de380820ce26f0c11912d607ec60a4ddf809a176a664c213157d189e1ac8cc8861b07b43138c2e819f00b4067830d1b3d345e200839d0c1132ae2088d16836306c41b04c1f935a042a313cc1f0c7d15ce2008caa8a7701644a24273863614ec13986270ae53776220810e860b0b0c1824ddb8a7609ca6eccad3029228326ebc2c51bab144c1464dd396de085c51e4d9b8a02366a6e8c5370a390cae19584c2896b0e9c25a434189fa0d026e7c53b0a393226016804d191201a26e6c2cb051d372e165850d05192fe61d08bf89b93133411d4dc79882192236ec6df0dba00a2467c17b02ae233c04c8019198d076602081d89b8b15ec0c484569b8714242994dc18d22356c32a4dbf82f6338a05fc0bf01d2) (ReplayFast.packedGroup 6 0xd3c1a4803706c2310432c8d7b173618f46538635009202042ed8c151292252c4ec811903f227d260ac19d0aa2307a2edc03706c218dc5d0804d074e176a053c03706c2310432c8d7b173618fc14086350c7a329c5d18da7182202040538c15183e276408c81a6983f190424a83a7033a18242a983ff0c0a36d45ec4c158aa2159c0ce894113b118161c68434833b1254251410380fe2afa053c04d187e181408181e1033a029c13344c58a4a13125b6c4cd076d2d0625084a2950b154c3e54a2f8aaa1f2a345c0c30d1526ae0098e02926b101c6ad433982c20ce2428ce4518510dce29185250b7906861b981a107570db4607437386e6132c1d5885104322a745cd4851806e21447278ac290a30e6c5ee43ab942e0dcc26580371c462aba1b9c85106e62afc10b8a9d16e50dce4288935006e0d8431f8c8103420d5404a8373027e069c08c8a85029a2e6a1b9c03706c218fc6408095027e310432c863d194e0d5456184ab06e615441d5841f034e2db4555485183420d5401b8daf0412214454e8b9b06c218fc6408095027e05340d3811915e921461aa81a103f236bc10480371c460d8431e863f194e320404a84ab154a2abc17b8303082626ac428492d892a32a2134c219173506865178b4104d2133c4e1803706c218fc1408635182201340338c39020604fc02684cb099e0d540d08169125a02a2134ca2f06aa307c60a8c51041209a4635c219137d314601b83610c7e3204668809513ce04fc1aa81a7023a265260ac03706c218f42e48ca706aa31ac104821904de09a40f08c51182a2762635c03706c218fc640863d194e334462884a5092a08ec4f64c51933e271260fcb41145e0d5455f8209138609a601b83610c7e0a0431a8c11009a019c61c8069020604fc0f081a1014e09a25b6cb6d0865305624a8491094614ac2a885be981f133c1dc4b75892a311a5b6c3f30b7d2d0601b8ded145d2a7601b8dec945f0ecc31f8c811b1e285e10c8aa493ff35241d749ab8c561acc2dd499f871a328a4a0c11918a124fe0a98ce8926b085c54e492d874e2eca053c169044e029a494c37b076d0f4e1e98c7291fb0e34645412380b2048c60a43b3806e0d82001c00307662e3a467c3c908023552464c3d50865013e08e83d5009d226e1ce8d3e8ba707b42e9486384f2038a1f0c3e11add1a1e09083d507f9000e00183b308862e32338c0371af1110e01b8e52876733240014289808631f2097c3b3119d02fe1d18d3e800b101c2bf4003851227fc0028671119e000c59b4005851227fc05f867100062e6c43184030ab62e3c5cd8085000a084449440bf8ce233641448003014202cc0258687175e226c01d80bf1c1a04bc4d68441088618d4320836717491a1e33882890166017c00c80b5047a338c66c800301422ebc49289231386045c15a803311461a1c5da8af5017e117c097428980060a240bd8b36851305a433880030512011447e88c88a9318d42a448c980062ebc6488670851305a4338800319b20a245d78e0d080602140c38b9b0ab623240af8097041202140c380b71253333c5d948c996022c6c58e82110746333a144c1690ce2000c4318e0d0512226e57a815f1c990a260b488631c1a226c4928288913709fc4644289913600cc4318403016a06140b48cad022e23f40af82890d0e03845cd80bb0786052c6c4835e91fb383457a48c984f223d445cc11d114f057c06e468782be1a1a44dc86302d2383405a889b0162270c09280751246249465682cd10322bd244dc0b5030a2f7c61b88a5114e267400c811702be037446981a690c733645d74673874634fc73346718006290205cc033185e07b433840098ce612aa001c0b90012000a2fdc4950bf51a0631a8c28891f057c04b412f935a0b3c0974425843a1f6a1d9c00f1a99002600483b2849730a410a824a876739445c640099c4a00240078047008a34540c08425076611746fd8ae0876738945bb41819cba1f6a004c181185e18f431f8c410b920a0432c83af07660dcc00444258066397c5db418199b239445d3412f88060f240a28424800702e400189bd0172000c0978059185a049401f82df119e01d40f0818083e711dc3e241819c7238dc0f9848f03022f22247c3b11c8219520c0cb4317aa13740c041f3978e2f4c5a0818189061a04247412f937a08f402c8c2d024a00fc16f8ce300ea060471c812f172211740f98657075507ce31b8c29123224547168b6c825f338c0b48dbf05be30b44a0893f17a22d0c70688b8800707cc09789c1185a0b7c5d48ba70762195c32a863700062eaa097c12f10c6003c0238d15138e324447e486399b204bc05a823d10c6226c4e34863825e336421c886283e707cc4648929008e272471f89b292530e544678cd91252271c4e283b10caa272426e89a69253061c68a8df9009601841208333064a11640d283db023a0d9c3218c9d0c6e395c4cf48fd938a0ec432b8637185226ca477c5290a4a1162469c0b5047a09e41628b529193324405a823d03e6218c44dc9c50762195c31b89ad113622644ca8b53022e057c1ae83c31852038414489b290c70dbc4e289c7016a08f40c381911136226408b81a5197613644e5846310c507ce02c8125007e01d409781f28c170844188c55b0955092e2ad8e4483e700fc46782df185a01641ca83110496)) (q (ReplayFast.packedGroup 6 0x5d61cd8e28820b0c7416081cf020a05d2650c39b1cc9325e0af8ac692070e544814c918786348a056c3a7015908c624a8c9d0c6e1884118819c991b154c2ad8ba2927300ec49c4a5b8026296a643cc7f103d320e1d98213190531f66648bc698e70df46bf8da3103d12ce2418495073e12ca637c4bd06661602633c32506620692510c3310485233e1988df4851304941b6807d05120a7c16a83fd07f60ef44678c2d07c5233e1b6812500fa0ee412d81d5119e08fa3f5c0371c210a26092836d00fa0ee412d81d5119e1fac144823e919f0c9419880ec849b093405547eb84b635123f4cc5302c22f046eb88c88fcf054446746bf84721afa237c4c7098215e426c43df98223082177c407158a15e41ef8dbd1cc1076e0ed846f09110ba617782e90fd61f9c17387e88fd70be417687ea941f2964507814514411ec62c587b098a3057c61949ab808e349a0aec15d081a0e441df84351bce26aa60fc37d076d30666948de49783058408e8bc0982f01046134bc187aa0382453c27904fe011445348b984f209fc02288b8839309f413c804903912256019803b11292efe0f3878a973301640014b4182ae30ca593c1e7112d2386498822b11c11e960f389088f4309ec13c87a10f4a0bc43d84a1b89ea139c13e82790436011c23981ca9413086c485c1f9173122f615282a305320a9c5d5466b8af216ea090c3d50241191e2088dfe82430104090866a800f001c6b64639806e02542fec5e3194e32f226ec4dd0ca917ee7118cbd00023314342453b9682191a20cc05113222b7461742b38aa6067208fc48303d634ac6d9405980b2329402c811f008233940af8bdf04a6025a118c41906b9047e29d807f148e016429d8bdf0462122c23b8235044e01fc15988bd117628c408f848304b62202159c495185218f451f86190bf9016659385fb00b214ec5bc405980b2242c1598ac70c66325c0ca8cc6856717ec57085fb121600ec01f8059163e18e40fa81fd00b2383c15382b316a5242e5938c2d0bf601fc5048a35092a00ec66f8a1b017e37a234ac6930d2a18dc32283610002264231ccbdf007e01640f081fd04a6026c65c86390d06120c48545fb8a7617ec61682df025e2efc614863b18562bec5d08bb9177a2cf40a288ce977f17ec0978c2d185218d45df8495042a2e7c05f8b328bf714ec03f8a47185a01fc66f8a45143a0e8c04284050bf52efe01e8e229757231446082b49733010c2db4b71807a351a5a4c8310fee12344194adb82822d224f5c12513d525ae29483f88c6318c40a3815315b5047e4b5811e9683186425845f989d217e259ac56509c6127a1e8c13d02cd03161e880c501bd27a66088655075d07c60fb81f1056925c61b687b692df0e342068c86927326b431d85f30792383405e81691b620342496c395075924761b683b88f6714cc1fe47ab858201343d980a9039e1eaa431c0c302aa04ea3dfc40718dd176e08c85db177d0ce602083388f5703a418e8c1884d30ca42614233846609a2335c27f10c516de13c827d038513b61b68c8c84d308dc15a4103878623f2053c56d0f56164c2ca87be80ff029c03f8b270205061626f84e90a4a16da03fc0a7011a061411c80b5047a37e403f84cd16da0dfc26084c31ae6122427a84ed16a60b244f486bf03ee088a03fc0a7030a01fc265891d157d01fe053818500fe09a44e58bad18ce2ed2134c0b50412085c5bd8937127233c20c2c07f014e00dc134892d0cd62cd46fc8c3716aa01840bd818506c218fc6408095027e25bc1aa8c0f099e2d841fa81a692df04fc4b7897116d62d4c0a0834f19422ca259ac269125a19ac0538235014e01fc01b83610c7e320404a813f17820d5460784cf0346069c0c383f516c119ae335892d84d224b2595c153028e2d62134c269165519ae4e4866b17652cae10c8ba08cd730bc62086590d222eaa134c219041201fc3358269174627a61aa84cf04d509a610c8269137d19ae24a8219006e089c1b0863d0c322e642fec39f13d109a601b83611882196431a86411a62381c5d2407f8bfa01fc053826906da305a134c0a70bfa2f7c1138cdf0a7630b401b866b125a09a2335c081042e2d045bb8b2b092a19aa2fec0a700fe16242fe8239016a08f42668df916da0dfc26084c30912248627682c8923b08f405a823904120864135834f123a246c5a945fd806e17f449082688d1705543454921925a17f610c8ba10432029c01b849506c218f431a86190c8217f461b8df916aa012c0bd8991166a02fc5d445fd844e17f44908ba91c0e271a490cd15009626445cc466b874619ac2fe426986c218f465384ab0aaa2e8203fcabf04d22afc0538921024a325c03f4921842e08242c480a708860dbc3dc84d1016a248448f8cf116e130566fc8235030e23bc68a8061022e2d4c1a78d209683085c5bc486190e6221c2ce8860950b154c72c4a1798be07224ecce430bc5252e00d801500ed029e0538abe834339141b040a7814e068401b80810432285c5d183610c7a18d46208ca70cb235ec5cd8af112962e741c68dc9174212541d3819d0c1215441ff842f0c0a1a761e1813f0d39252e2a9814f1681029e0538abe9293154430240a78206068401b82090432285c5d18361188219646bd8b9b014e133411d8567150a2e722edc5f112d1029e5d180a71b4e) (q (ReplayFast.packedGroup 6 0x10541848495026601fc0e4441582660c245048cbd0d0a1a243208c410f0e36d46148908861301c449842e99b2a246a126c02d0ba504ce09982e9061222f44938085049a0a8c03882a504822f7c48a84031262226448f86eb12010c2617482a500e20934151824117be155c099891504f6226448f88c111f6249c48080810c8e177468b892a85d309341518071054a09043c284f109ea127c044838d1102103447d8133049a0a8c03882a504821e145aa84f109ea127c044838d110210542038bdf122a0ba426985b104420c2448d42e98aae09ec13c822105d2227c4638b9f1286240444d85dc882b1034203816904f609e42158161032e08846ca88c7173e23fc34688f282671e14126808900e213d427882a505460e3c120849f186e22040078cd9049a1e141518071054a09045aa8c37001e03ec09984f109ee061c20a45fd9112202a126c91500e21e2c3c6824d0bfa238415282a3048624c41d3868f010e00fc34987971c5e1e92349c4830f351a3e65e86850d1e192c1ef8c810966000404888ca8bfb01c447188e100e223a42598cbf0d250936038878f0bfa0934457888f0f27125425286850d1e30446408c2100020242126c1ed009a093446c88e1186917f64748893116617f4668478f80e21e2c15282a3048613d4273878f08e6324a3c7c07109ce13d423a8b2711c21fe23c6c071090d1e2e3c28299054a08141b6807105320a940ff82a304861edc48a81bb00e223843c747878bf6238a126c22b074e093213fc27904fe305a3c2c07109a91bae60d85dc8aaf125449840718532139c2ab84cb187a01c427a84f11436159423a827b04f21e8c3d387930f921f1c13182f10dd61eb22abc557113201c42ab891505320a9410281ed09ea139c3c284750f151e1613d878704f21e1427884e7008e0efc2b487bb0f191bae2cc8ba28aaf13d4273855708e625c22abc6eb00e2155c3e186eb09ea0a94038848909ce0a6449e84cb141230f423a87a08f871f0c50489148f8709ec27a84e704f211d434886570f461e9c64e84ab0f770bc448d47a18f861e4c3e38261091a1e2a2abc4f509e2139c49d84cb1412256423a82df129e158c4a185570f911bae03886eb00ca248c45c8d79007623b23cbc6cf049a012c65b46eb8992139c12384f105460a641ab856512361e8449b407180e2248c3758797117a1eec348891e8f7709e413f8657049e367c0498ced005604fc61388ec8f2f0a941518299054e2eac03889230dd62264480802d0bc622845ee46eb922a18a603f88c080e3133448a86290992133403881e1100e2afc0f388ba80e301c449b8d090dd6178c01b8d9e8dd7329c543892680e3342446e829909ce13c4152827f0ac623442a986eb0f1a1bb43cb81ff036a01c43dd4807808638ba314c4c9099a355414c82a5040a226414c84e7187a07b449b88c1120218a42f18ca7095616642cd88069aab133448a4d49843e1e4a45bc1ed113109ce4068805101e164413941c989ea139c2398ac3007600f445b88bb03f20722593c1ed164d324e0238e3c8f430cf43d041778bc6324c65383c302ee12aa438c451066a03f416484ef07c50c7618e80e90c39216e42d859910e1351e2a7862698d3084c5c84a558aa6295256dc145143d1fce01f80968fdb0e6c713441d883a1fb2095c47102551fc61588e128fdb1fcc3f6841b0fe121ce22283211ba10c3e1878b8a90d7011c04c46b78d6e373a20ec86b083a107c436486b90d610844394a15973605440a58ad8941f2e2c0a9814b143d281e1be845691070474318c883140e18c40a78ada940f220c507410f889a043a445c5230a4a16d2444c5910b2e222a443c3551745220e4418887140e052c50a4887828631a2441c14d0c61202e44488870b1a21c23f7c80b11051f9610c855b0fc9018603080b283af156c0a883c90fdd074e0eb81d29a3700cc1d28c8917c2346c0474d45808e03ea68dc5e10bae17746088d1a9a071a44681881e9a7736b44d64d21897a09024e9c55313a506c60f581b0925b020c608860901520ffc6b5490380a634844c843c58412128409f809c80db0e540198051125a240c32b86550cb218dc32085d706be352c03483c501d60b0403683dc940308242554939873618d46208c110c8219641d6ccdd103e11041d646a980fe28f212dc07305a6096c10241d383a600a21f0c1d5048507f60a2893883eb049450081fd03ea0f840c481831bea030435443e19402049447781a50be20d2403b83e10d5134ae26783b693c3133c3d7488193c230da405c80b091a2202694c04d061b00cc1864d27871e31e266bccdd0cbe24b23dfc3d50f7d0b1626184bf03ba1222089c161058903165e083d502c2044c06283e319ad0b1608e8bc118a6067c162832706ad34866818d7a99d30e1c5fc4ce58c6e377a671c38f076931be7188c30919f115422c840f18dd145628a83d909e6312a422c2c71ba90d1e0ea88ce863309e416382b485b70c6416d4343836e372a148c34705220d0a421c30705ea210a17cc2e706020be442247b18b261ec2357c3a70d5d2596061896499bf0c6c6ed400583120012464c1611191336e1448bde999f15141c54cc782ae03ea662c04d1695206608e88189973101c69d4ca988822e7a073c0530af2130c25f822708fe039a652c0b5047a2d4a5f4c35317d1) (ReplayFast.packedGroup 6 0x1a4c2048077008635a40d2826518b20494079836d077201f40d28265187601c40608693081201dc6b4804308ee3522079c36d077201c4092807d0182074c1fb862d07f61a3c1e1850b0b5a16cc60781a7027e03cc0be81ff055201746b48c5901fe07d20bec1d306da049403e862d07720fec3478c0f01e6198c2d981a70992081c2d683f70a16326c0388c0712960304716868d02fa153c10f847109f20f341e78318843f0db409283b900e201f40e9862d07f61a3c60780f3018238b434685b3034e04fc2d683f7078606f40dd8c1d03b236540fac7eb03a60db41dc812500fa1a3c2648a3f0bf629720ecc30f0a72084451d40f3855e19a407940ff834e01f47168409051a35a411280ff1b2d074e07e81d309ca07641b683b900e207d41f141d981fa074c272836d024a030403e83b900e2076423b83b5071e0a24603821f18b2029427183e3003e05fc22884c709a614bc1fe83d70c62059c3f141d981fa38b40c483e283a70db41dc82e101fa303c0e983e70b5a16cc0ec866305ce0ef61c6842e85cf04941b6807d14b6336c1de804113b6038c6dd81931b9606f40db868d105a0b9c18743bd824a069c1b683b900e201f406083bd02fa055c716822118b211dc41643bd86da0c666718166812b00dc04a85e118820eca0ecc12505c20db41dc81d30b66069c29880710cc6030467180a502fe371420481d902cd074e1b682e1181e0ee42c480fd00e2198c092807d14b603041448c7b0752018c1fe83bd014a0ed41ec837b071e0f8c0648041087205fc6e2845103a638b465d85b919ce089423e853518b20c643cc851d1b9e0c7c40a43198d761af42fb867b0212119c3e842e181fa0db41dc8071024a01f452d80c1051231ec29983fd077a02941da887107c60f641bd838f03ea05fc0c4804103b238b40e9840909a60c64166869f0ac60b841128d9718b22e8c2c986288d27198c15482a3055a0aac0d288a306521a3c34984e5077a1eca349c45707c51a3e1fb8c9907f51a36191832d01d9030629480c08cd3010c0ff466386fa0ed2004c403029608540048426828305340a08b328cbf1254304453b8ade0e8c241853b1c0d194e6cf8c131841053e0a781411671194643e887f0b32217a316c2d305aa0fea2c9c5931052162c41345938b26163c41c4629907a20ac2cc883a8c4718ec615863d194e05442ad842906ee128a211c4010aa6108a2f3c513051d177e05e8403079226b431a863b181a17cc6158d56868314fc679409f8722027a07ac0f507c50c4e189834085cf216441682e710a9174e1df823b0fb616de0078257186d16062a9800913a5155e109879283cb08340f287de8a0b337432f869089ff16a42c0447583da342a215cd5b0c6910566b383ae8623327418843bb809a30c42f38c20867f156c428410f89fe043c331852c86430b4461e431b89fe0eec32842858a0a0bf41424309859614342ef8dca85d3103c229410d81d6043216ec44d0642043c6e886690d7909f62868dcc81ff04c416e40f981fe03e2139c3550cd5085e24a83a70ca5073648a807f039a2302101c04d16a1073627a84e7122a286c23d88b904f2241448d88ed05061e8a0e2c9150c5213c4273803f077e15a427a81c508f601c413d82791096246a0e4c0711239071648a81f9100d04ce608861280df15e40374071826601c4108891a8267245409980711182086448d4133826613340388209183a36940e28911112e106448441c5826601c41048da509ce13d423a8299183a133c61e82a309e213342c08279038a07ac0d788b1109e21242c8884c838b01c410a81330412369427384f508ea0a9414c8c1d0406133c61e82a309e213342c08487048e09ec13c880d0ffe1ff4404880f100a0aec1398cdf063612bc2c886230ff218b412e833f100104ce0998071038a139c27a8475041213c427b87db11720f642b481c9042a246a0e4c90711d6243c2ad83c910d90716099890500e2085c4604133839a248c09981c5001e00ac023894500fe37b445941c580e2082415282a305320a9c0e24133839a248c0e48133008e01fc46c413380e208242db8a1b03c204cc46c41cd80e208244858898839301c410484f509ce09f413c8923073211cc0e5802b1af107162db8a1b03c22eac099c1cd123d01c603881c5075204cc0e480590829071609981c500fe232a0e2c133038a095c0e48c3700960c2424a89910c863274252407180e2072409981c504ae121c02c830909ea13c427382a308e60dbc6fc858510d22194257883e838b04cc0e48059061201c427884e704f609e40e284d108561f6c1aa856905d110ae24a807f188e223a0e2c4f509ce11cc09981c900b20a9414c8279038a080c2678071090e0a642738c3d16910726184813300e213d427884e705460a6421581c9099e121c2c08c3d0aae242c23a85d3106220d441984af0b26205c12e88228aaf0c242ab855109561a1432087871b6a247a2abc1330392155c27384f508ea0c2426780710ba6098c14c8c3d054613c42c088610bfa216a2e9c5fb12b1155e0998261100e10ae1848495188e04cc215807f111d07260e489228857072420ac415007a388c1844415882a0c240998071092a13446238da5112d10561848133099e2dd445241c98612072420a88b9112a388a20ac133039201fc69c888e8393))))) (q (q (q (ReplayFast.packedGroup 6 0x75461b41fb883607ec33b8464830b061436b41ff86f6005c0cd8098830b03342d982cd036e14dc2c4835b003e01c40138017003a00941b7828b00c61b9437486dd0d860b0c0ff86a30d561ae42e68185055a1b1c3678347021a1b6a155c0cd0b120d6c15586bb0d4e366c37b8701037a145c23c42ab8a6e03342c481850de20ab437a82ab068e12b437e843f0ae10ab62578d40836f033415681b6851701cc1b741b785621bbc06685a718e21b5c1b7807300c6009c00b801d004a1ba436a86dd0d9e1b0c15f831303fe0c0417e86ab0d9a1b442e681b7058e0a2c0648108856301e400e8c3703aa089437742ad8b561bba155c1d5144109fe228835901fa38841f1407980f21bb406686e704e7133c70a81f908ee1b8a03cc6ed019a09cc37480791c2a133c4944079802e007403c42738dda033437382658a560d6c26584850a1101e623e8078835f06ac0d786d11bee1b8a131c71f05e21c7212dc3870b05095613f85da844b0ccc69041fb8b1a08920fac4cb04e5077e02c89be83970c0442141858b1a21ca0bec1d504b5056e1c683ec8203141c0fa40e7865207ea066c551019903961d080e681c700f461240dd8a460612066c4510a6603341c1835901ba0aac1518329064e0c8c15687690e821c9c22b850d07c61cf43ae82f11951037606e853305a20d5a06ec017003a039406e82b10a16097c0cd892900ea0dbc3a640dd819a03943b983490a66056c29980e5070a037412a84c108da009c12f8017142e088a06ec0dd0a66317c0e540dd8a6603341c180251b960c1c35980dd0336065c09e817d07060dec00b802501c50376066837b01ca14cc6e583070d660e0c21a80dd07e5039612381cd069214cc1688523019a0e0c1bd8027002e0074012820704c6097413281c705620c240728563032e0c1c26986b303be04f415a810107ce038e071842f02cd0c1e398873d060e374a2b1c38306f6005c012843518020fcc35987310e320c2c6e943f38706009409d82f70ac503962998207004e098c13283090562005c0e383490332066c299838306f6005c0128137033e10d462783f305ee03942b1cdd30c621c3217bc5630e1a0bdc394456386160bd4388445188a21b52299c0910dd2165c0138017003a009436e448d837611da066c0cd0dda123404842ad870a0e0c15683231a8d0336299856307ea0fbc38383e90ece317c3a9875b0e7610fc07580cd057217442ba45638e9e14ce10380910b1a1d7a228c6ed08a202442cd82070ebd03fe15e835b01d203fc0e786e5003e1b22228c0910b321ba2215c5250a7a01c4313420786b6081a0e5c027002e11440e540dd8122005c01280dd01ca0fcc2154325870a09a619282688a170dec00b809889a70d6c269450987f61b9227fc6310d89139619a879089a712ec24244c78a4a14f43134285856e0a12246c58b0dd10fee1fd86c888fb0fd403a44519b86070a215c42b0ec50f461c18025032a0f42215c7710b2e1dba1fec11d01c50fee24686e885630dec00b809a84a708545bd40b98a4e0ab415885251985024605c8b9701220e141bd835b002e00741fd808d077e0d4404d80990c6608240ab8ba308560dbc0318b1f00b20ff400f825304c21424260805308a237c427f8b2888a317ec5c4442b88ee1d2a1fdc0911c2a0fec05c8b97002e007458f81f9147210ac61443fb81720fea215ca6701722e5c00e86350c8210ac5028059128a261c7038a7a885711445338383127210ac53c445181222ed21fec37b14ce278c16f8b4118a22fbc5ab8b17079e2e8a05cc091048e1364373409181722e5c6648090817301fc048c077002e11f404880b9172e139466383bf181236941048ba308ee114205cc4d3012301dc1bd83b70122005c2668b9707fa36ec66383bf1746159c05c84c68a132a3456483cf153502e60138017003a009436c86dd0dda106c05c8bee87af07b41dd4091812201dc1bd835b002e11f41eb8b9716da312c2728cc7077e30241048ba308a3114471184ff96d60f3c5ff44e594ce261c271c41914f5134e123837b09a60eda263c9a513620f3c4f7447d806600ec4c38dbb13490f5e5d1809100ee0d6c62583d707fa114600b8dbb077e2c8c2b38c8d0ed90f5e04883c300ee005c1fe83bf07ae188c4d643fd94ce02e44c343d797de27bc0288b4a879f050c1e740918d3a02445d143cf8076177a1e6c50f08e50c8601b8c8281231b141c18025029a051c0a983cd06420f3c09b816907ae2fbc02983a101220fee03f8b96812300dc1078a9501210f5e0128383029a051c0a983cf027638141bd80170c0a150c21885110c4e013c47c43cf802e00945b2804f15bd0f360a9814707060dec00e8d4d16ca10c41e1807f1afa2e5a190c38306f600945648a8d15362594350431983d631ba18ac211171d0b9e23282e19a86042209cc17f02710aa6539888d14c10a561cb8e00851b204c21f8802851316b42b34225887e1ae462b8dd1052a36020a7c14f15b6293a10fc5430ad1081e284847281d303a418a861c83ff13f42cb852c83eb16bc19041dd885a11f20edc131065a339a0e9cd8b012505f6285832081ff147c07f415b89fe138419040ff83a20c72079c4bf03ba130a060c57909962b141f485bc8053076c244835b005101f60ad896e80ef04941b680c100fa03cc61d83b900e2) (ReplayFast.packedGroup 6 0x2442af80790da20bec066c0e700e21b9a03cc0730042157c2b0835b06b209e427c82a10bce01e41ea80998a4625aa03cc38306f6035406c4029935a0f24311402180e6005c1bd80290132007c1c1802706b2007401286d50dba1b9c14485670dd216242d1851b00f21b4401082711b36150c0ed8be50d46077436384570d9e315c36c8ddd01fe1b6c36183eb0d3501e601486e700e60dec00b80990ace168c377801f0daa0a243748589004e009400e86dd0a26035406d85690d861b6429a813b060900a6039802900f2141c09b80910b5a1b9a03cc027004a005c00e86dd003e1b5412380730dd2167404880790da209e428984c70b7a09cc1324079803e1b5437482bf0b3a01cc6cd86ad0b9e0d140dc86c70da6076c36282fb052100a637381010122035c03985ad0b4604c40148079003e01cc1c183590042076c0d28457019a03d437486ef0d8e1b6407e86da8043009c00b801d004a1b7437486ef0da6008436886b71b3501e60398845037a1b8a014c22100e60d6c01380170052144c03c8473038d01e6039851302fa01e2014c221004e005c0e180730052143c03c40fd857e043a03ccc590e5d00a606b8101044200a403c809100e6168c2d681670556087c06b8167070600941e8813d01fa0fe203cc017004a0ff2014c09100e616b400f85110052033406482d700f105f61ad847a80f31ba436686d10d9206bc03c40db81b600a209dc3170d461ae4010851c8203007c09d86d502021b7a09dc0730a0e04de08586de81af007c06b81a68263007c36a410b803e1b5403985950dce10ac37741018b3a1ba206bc0730706009462e80d681cf009c0128017003a1b74039838306b60d6426384f90dde332c0108b9e81af220c36240cd81ae1444014c359085a0f6200fc01f00e600a407380cd0dcd03ae28386e8819b01cc29e852503c20d6c1ac8071097613e4372850707f500a637780290dbe0244039859102021ba2014c0730b621b9a010c0eb0051007e364801f0dce01cc07386ef0b621a6404880210dd1007e3648073003e16c434c80910dd2161c37780218b221b7a00fc6c900420c94039838506b600742d28d351a2a096400f407380e6005c00e8b1f0dce0d6c37680cd1c2a132424286e500e60fec10386e281d710e421f80fd0db501e62808078805311143634021870a005c010801d004a03cc01484be803f007c26040738dce01cc376407985760a1c6cd407386f606141da80cd09920ea403c838301d60b4c1fa817d00e608946368201035638ec1f583f1023a042c2dc838306f6005c0128131032a026409b87130c6204ec6ac8b5e826f1ba40668589057e14b4355867b026e0c4c18186c4826f03342c487350e661c3c210846882630e0c22a8b5f0b0a1384147819902621d143ac81370e6d0666390871b0e4a098c1894131819a162407881990882119c09886790ea21d0c35382bf0a5906663a387650e7204de17e862e826303342c485750cca199c30d867908ce1d1c1428738821703342c48383004a16ac0cc819b03fe04dc31887190e2a1c2c16e871681d70dec0c283b5019a13241d4835b003e01e41c1801d02160b342d985ab069a089414580b308ae0f8413f80eb173e07ec3ae8755088a1c8a075c079030a0dec1da810b059a0e0c06685ab0516115c13f84c9069a007405983e1026216cc11283a906b6007c03881b701d61d5c246872a81d7089406682cd075216240fd80ea836f0dec00b82090a720bd404d8a450df206dc39f427f86b209fa145c07902160334098828b0b560e141c1854f0b660dec0c284c906b6007c038801706b200940cb8099086a0ab466584f90a3213fa156c0cd032e08941a683a901fa088417b8d01061e2e7c39581b70de503f61ac80fd07c50a2e1c18025027a065c09d4131819a042c1a68cc100f20614066810b059a04c42d5837b076a0d6c1ac84e108e60a2c155827f0ead0aae1c1817f08ad0a2e066810b069a313a13fc3e3055e31d2098c0cd030a042c2d98225069a132403c8d01026108961ad84fb09fa11cc3b54131819a061408585ab06b6007c1d485b3026207ee0db8709087e1bfa0dbc1fb019a16240db86a30d561ae433d82250ec21da439a8537055908960668589087e11042348727083e065c38c41fb8eea10fc3b24131803a30dc066810b0b5616cc1668185075216241ad801f00e201e4075c6e901d61c0c38482ab0dfd03ae0758131036f0b0c29641318d461aac35c8c570cf60f7423384db0ec21da41568734821703340c284c907520d6c038807906b200740d281310b72149419a810b087234542bb817f07c213e427d88e5019a16240fd82250dd214b4355867b08ce1b7a085c079030a0ea406684c9026216e40d2827f0db60d6c5af8d2509c214d423981b703f6089408584fd0ed5089616182bd0e91042e0fd80cd0b12042c29686e8821703ac0d2827f019a162403c801706b21a94355864f0b9a19ec08580c907f20f6420b83bf08d21574110874706021cb20fdc6fb0e0a1be437a82eb062506de0ea822482630614066807100f20e141c1835b06b2148c2d381310a9e32ca098c1a5034e0cb409888e505aa0dec1da838306da0fa41028453055e0a2a0c2c0cd0b12009c00b801d004a06dc2b681850dae16e41f783e90dba1b6436d843f03f50a2e00e85f90326)) (q (ReplayFast.packedGroup 6 0x1c0db8247095a009c1ca8083036619bc05586211486230c45f8123092e126422e83b1050a197432a84230aa6193460886411a6e306466e881f03a205cc226822f0b3e0c6c3074123800e06dc26581b30106009c52183b11ac6195405dc49317f1003605d800d141501d60db8247039a09dc003802711ce05ec03a828508c20a5432b866f1486287413d8a3c80eb02d447384cb06aa0dcc35f81f7195900960138277036e01d40128247039a0e5413a804303f22c7c00c804f02460ebc32a8c110c82337440f816907b603b41b888d70be1048e02c8e2713e502ae091881d0caa30443208cdd0892207a012c43900ea06dc123800704ee06ac05580a100a609d402181f9024a2c7c02d824904fe118414a8d370f121ddc32a81cf058219040f7881f004a1832124c4cb13d6358420981590325048e21e843b04e502ae03a81b704ee009c1ca8275008601640fc8b1f1c4e006402789f280eb048c0298249036e091c0e6800704ee0e5413a804303f2049403a82891a6e370411383871b0a1a442f8865501da113c055427f836e09dc02181f9024a01d412381cd004e237c13f4289804e291213fc5f10a0a05a40764123849206dc003802704fe009c13b8007036e091c0e6812284ff25cc67c8982849306dc12381cd04ee001c0138249036619bc348865504fe0a1452189790846274c69d81f9078604fc6f18a0a850b009c524427f836e009c6088cdd02d227ac4bc4249824625e2072c4cb01c906de013828504fe09240db8a51050f101c6e041b784920a1413f802700a60e543488655182233745eb81691c4e06da124c27f19420a1413f86910caa304466e81690c82207c1ed8371004e0ea41438125148a1a4432a8641103e304466e865d0b92195c31b80531a6e020c01383950892188424c84970a420f6c20b8e2706ba0f0c1fc852b0922092407385510a06232445a83ca850f260c1b784410f69048e09189f6850b009c52180271476009c1ca83af0cae32743058a3c82472314091427b88061852003c027148e0a14003802704ee34b4697827a800f01640138d2d1a5e012c68a800713050a16481827f8752000c01389f684f7012c0298c0512e509e66b2864284ef327c2218027145909d6013897884e7321c66e40078d221954320865d0c320e5424184951a5a302c2588447000d06ce1ca85e90c86195c1d640e586aa15e407285bd070e127424d852f1cc62b12080c0bd020105f612381cd182905e60b08255128103665148cfe8157014c6088641015605f466e4027804e03640bc8272801b147c041802f187e0244006810708d61ad207fc157158d009e07f8273004e055c3f9820903660e543488e270cae0c44578427383660e5471383951cca26520f4c0591555036606c8027072218cc0f440d981b206cc1ca8e27193e2b3a0f4c1e901b22cc2132c3910c65098e1d481ae844b126c1e940d981b20e5471340d9804e058c16f81e9072206cc1ca822500a634b434885050cb2340c0b4816f0bae0f6c1318c5504ca26ac58280d91605089601381e903660ea413981b30722058c4d5822484e7000c53f40d982c60e440438cb901b209c600b8bec84cb0dc4575426386e22682080c143020107a601382df1ca207a212cc555177501be0dc806e843f180432d8690804f009c07fc3951c4e087a013c3951c4e009c0d98ad0804f0e547328259008e06cc1d480270436265407f8b9914f903fe0fc8053163e006c2f681c30a2e318c07f8266804f06cc1ca83a90006009c53f8a81030b156c10880e6804f009c02980fd03660e541d486911a6e195c32a8227030a1904249836908fe2be42378afa84b30e5471381b3044b327c570421f83662bda103ca9b182a2da2080c053020107f61e7888703f907fe1e78b8a83f72a2454b83cf173d06ce34b81b283d3091c1d481bd134e014c34886551822190466e8bd7103e05a44e383db06e107860ab8bfc83b709540d341b38752076c0d98b9903c22aaa0d9c1db02be1fcc10481e903660f0c1ca83af1caa195a0f4c39508ee1a4407387810cae108472a41e183b6057c08c81e0836704640d98de283c30e540cf816913d233720eec1df1319076e1d481db192e06ba0edc1db1ca20ea40de41db87520dbc1ca83af0cae340c31b83db06ba0f0c08e83f6838f031c34541bd800626320dcc40f093a043a0dbca1f19d628320dac391010e04da0d7c47706de1eda0cdc51f0a420d920cccd75199506160428bda82fb05a4113836a802f005c1a0413d802e2a6207cc01701f104ee00b853e826f005c6994131802e12da087c0170715043600b81b480f30cd422780788217354c1ae41018bfe2f5a07fc2271a6d03f626e8d3081eb08ac69b40eb8ab6039e1c083ae804f05bc01340db8802117421340d980a2101c67b8ac502d20f6c0548c7f1a95035e29384c481ab00c418c40cd87120dfc177409184ea09dc2e040098ab6002203cc0170a8e333c164407383d2170a013c45d19ad00962e6810c804308ac00fc037180500766708c431c39005e00f86d5004e005c00e80250dba0084039810b0b3a03aa010c02100e6035421686d906b60d6404885610abe01e436882b7019a0b94369827b03b6316c27c86c70dde14a429186db021e1ba2066c0730042157c2b080cc81ab0084039838306f61b142188511026e) (q (ReplayFast.packedGroup 6 0x1045cd82110aaa007c0f789d90125007e0378b9b0aaa007c2c482e5024a05fc0134041803e0104037858917360cf41088555009e04843df88c91782333428985650a7a0ba467d818918ca029c412834307d201ea027c12d00dd007e00f80c51736013c0648a2514d6040452f40c99736013c050810d03de08da027cb1b1426013c56c40c5829a2ebc5208159042605da00fc14d00de16240628a69006e2f9c4ad895f0192049403182131b3e007c3bc85e30bba08a40848cb1182217d466e80e9063a0b0412840c580820494062414d80de154c20b812d8b120b9207acc8d0f9501be07a82e300dd03e61158bb881eb004c616806f025a0b7c0a680f5024a34640038a93157a2a0c1e78ab681eb004c09682df029a01bc0928d1901ea001c5e38b3f03fe2bfa07ac06f0736004c096814d024a00fc61680f9033208ac07a879d0096319c1f08b1e8333001c7138b1481f3049468c843900c615e41cd87bd0ef21f341d786570c6e03e43d48dcf0d761af42fb867b021226b4232412d83320afc03740d1880602f455c812d0852034406982db057218942fb85408333004c0378199185a001c6648a110fda27ea0ccc199002601bc0038c2d14962a7455941998332004c21c81190192018c3bc82e70f7906660098cab00de06640038a57082e084c003828700ca074a0ccc55b082e0b4a037cb8f00de2ed20c1c14b0f0501be03782df002605345d7812517360b7c21c8063030634341e6802910de0b843ea41839736060c0148b0e8307222c0928d19173606642dd85bf03060dd413e81cb041217ea0ccc03f069a0d4c01488f50422156c4fa8851106e22140dd8ae6830706943358169163a38345ae414d824a00fc04388a706a2057c66680cd812e03dc10e406f80de03345268bcf178a14e42fd40cd80de004c61680cd13fa297c6698a6c819b2e6c1078abe80df004c616819900de2ed44918579175e0014066827681b33924560406f80262ed44eb80d90192105c0b382211736036420b801300de29bc2b3818280df30b42bc823f070e392424e838913ae03e41108b9b0192105c0a68199072601bc1a981d7158214bc2da85e7055508fe13b826904e631da0ebcb9b0192105c27383d90ad2075a06ccaf5082e0362105c149187103660098bb5072632ac02081250872018c1058b9b0442036418a82ea81b306640928c2d01b2319c11f82a5053a07544fa40d981b233fc0cb838900dd0bae3f087cf05c30b842334237846e1772171c00717590b5e4d682d195ba36d2009c01305872e3c15fc007171906f601d8143017a0d84687867482ef05dc6c7410d842633b204fc40502de0afa027cad50bba3182009c01305ae0b44086804f03e6011c0b1809f041234e40de404f856e0b5c00982d1021a07cc1cb8163008e027c1048d29009e0bb20dbc003000e2a9a086c2d705be0b42073c1430d61013e464855101cd007624a801c8027004c00182e31551004e5da82d705be000c0098cc913f9004e16b81f300860b7c15b82c3024a0b7c031841708d219e42fb80131992297c509803b06c218d46088641036e3372009c0c902c2013c46483d50212004400983f90fa6168421f87d681ef04945f4819f034e0d3420489f5021a03dc71642d785d60b5c177c007174d0bb6713899485d70b5c15b845d0f790b962b387ca859f1f9c16789ac85c734a44e142dd82a2048a16bcbaf1736156c169c7cb1a1a0f343e242d185163324163428b99922902056c0ad05150b360aa819e815b1abc22580ac858f001c51f41c792ca071a161c67d044220ba06dc0db0761004e0118012856f0adc5d842bf815a0af62f782168577001c52542b7800e2ea2158c14712c50abe1428b9e855b2fec59283cf16cd0aae3be877f05da1dea13fcbad000e2ed207cc2e304fd004e00980f883270a940c942918102171203cc087071e04c426484bd00f22d52145c0830cbd0a2629083c681d30af407442178106085a0c9c2af0fe1060e0a987e4827b04f40c94117822e060c0d2428794ae2d1c0a48bd880f709f4165811900f503e61e080f907c509a61348276850b2cec5db83cf15f105360a68b9a84ff1acc1958c4e84f719443d8887b0b1e217213bc0f3047e130a053c0a70f99082e1058b9a84e70cd419884c2829b05345348151142505360a9814d1631082e595820b14d1072e1398d950396211c176885284eb30e453a4273866e0be46ca4237846e2cda06dc95701b509265f885d8846f2aa43588bb0845f08dc1a4826a843f117c2008d4e8417052c51241ef8282051c56c40c38186055460041d1831215fa0dbc441103d06ce59b83cf15e905ce27784e107b105c61058b7282470f2408540e5937a083c4df40b582a62e7a003c443000d02ae0fc807587aa0ce2036c125004f05640cf402593b62cc2006c08b081a043a003c075000e003401382871489001e03a800d004a06dc12381cd000e009c52188c5148a0394524846300d901d600681b7000e009c4fb8cf91489003603a802500a209dc0d58027015606cc34886550cb2304432085d70f2a33745eb843703a205a40b88173143a33ac0068d5c8157009c4fb8007036e251400c8075001e013c473816900be15ac11e80b5048e073401388c5143a2eac5058117017a0d3c0d3821f0cc101d601380ab00ea27da055c02500a2) (ReplayFast.packedGroup 6 0x25820f9c005173507be0028a6c83b700144a641d7800a25fa0eac0051449074e002896c838b00144b341c3800a2f3a0dec005179506ee0028a68836f00145fb41b3800a29aa0d7c00515e906b60028b1a8343001458e4199800a26720c4c0051425061600288f6830300145804179800a2fd20bbc005179905d6002892482e3001456c414f800a2cda0a6c00516b504f60028b58826f00145a7412d800a270a092c005175d04860028ba4823300145544117800a2eca08ac00514bd04360028be681eb00145e240ed800a2792075c005139d036e0028b82818300145c240af800a26da051c00516e501d60028ae680d70014519405d800a243202dc0051499015e10a8e22809f1254617863d0c6a329c304819d07fe2522025c005148101262728452804f1a54259839f09061254258831f1be2014c02b822c804b07ac124806a800b00946648004804b001401b807f004d001e5c58555172d001600282c7000e045a00dc2150792054403d4007804a012401f82df07522e6402581f9158e086c07f8c97027e001c0928969003617b40e18517051e0a6c4f58ba3052a195c337863713a60d8401d8b08800f001c57b8aab037a2ce2025c049007e012c08c815f01d2013c12f81a6809f012408c89470032046c600404b804a0e5c02482df00962dbc0278b0a809701241cb82df07522e640258af708ba2c2c570404b80920b7c01d82cf06c2310432c829515562eec0de8d6102ae2ce2012c049173e0b7c01280ff192e0a12012c049173e0b7c012804b01d208245bb833f176d012e575824b164100960148bb6800f156c06d4005822e00141638007192e016c024821b0c6607e401f8247038a016421c80ff024a2c7c666801b009601742f685f10386145407682670a2e09f40b48e09044e03d4239810d1a1a00940a6846304f500960128463174600a457e405b992e012410d863303f200fc12381c500b2049458f8ccd0036012c2f685f103861454076826704fa05a411383f907b62aac1cd80af0bd217ac31b864506c20d9c01d8b10800f0b1c003805b0496091c5e18e2880b72dbc014805b01d22b8202dc04916de00a42ad8125041212ac3448c4106ba0f0c04c8ae102be076a003c04900b200140038abd02ea2e02021c333140d001602d8005080e332c1d48049003e091c0e28075008604540fc817905be30b458f85f1018203b435481691492155405181a10076282a051c2090146099c51f8a0b044e00ec6bf8c8f06c101d6090805b80920ea400f80eb03f2010c16f8c2d163e017402d807509a2049407a826d069e0d245d54075809203ac16f8a470752012400f8c2d05be07e403a8043163e0d5402e89eb0312091413382090bf6388c01d8a1081d7012416f80ea82430484096812100920ea400f82df0d5221442a8855503ea2922060c355018104b602482df0752007c10a86a88243012416f8a2c822f0ea400f8048820315bc06fc4d5002502b660880ac812f07b401783ba8093001c4e08033012e11d4080402382b2288a008c16118a60f5408e87e90092004406f819f0d82008c193813c8203025c1d48247036d009e1d48003004e35e207bc161023a36da04bc097057d036611a8d3c812f03dc0c08096802f0e440b18bed197214442038087026e332c06c801681fb07ac10a828301c5025e07b81010752073407e81af0c66086c1bf809681fb073407b8101182a045c09780fd158e325c09f82af08ba10041d88d4f0cae19bc213855b15e103f60e680f70202305408b812f024200cc6f98b9f055a03f45b88b2c822f00cc7058d78821b132c1aa8e3301ba3444117826b0a62075408b823282033284086810101ee04b40a7803302e203fc72f81fa82e300cc1b08df3188219642ac81f309962b320a7c1cd01ee04040868ca1025a10e413180ff0c660df40a784cb06aa03043dc414f829a3234677414d840e07f4546412d81ee048672e80e8821b3284555410199420404557410982ae344a080c3991cc903de03f82c681eb319c12240eb800e29945b88a3081d3011424740d3806200bc57440cd842a2e72064c417029e3762049c54b0125031620886470d6633d2051c21913ed025e67e82391b05024e2a6810e80f7156c67080650c7a0ddc70f40659aa63382027c45d1739007e5cc801e804f0e546bb402587362084057401f809e00940138007003e0b7c525401f804e2e2c013804f000e2f1c0278027004a0aec0038029003e2bfa012c04f004e2e2c01b8aa3073635ec4ff86570786093c3ee808f15de051c012404f971e009e0278cc9004e0b7c163404f9992009c16f8a40808302f404280d3025206b405185ca804f000c01382ef009e007c0138065082a001c0c28b06803f0d441bf801f09aa02e4020406f9886182a027c02705de009c0038065009e19c452b404f8422019407540278006009a020c01f09b200fc043807102be0332013c027003e135426c828b00e2013c0208157175e06cc5cd4041807e021c0208c32809f00fc043835102be01061bf8097017203da013cb9b02e22dcc19f8bae803f009c16f806f003e001c2c4856701ea1f2c2aa8bd8804f007c01382bb003e2a745cc80071565009e66482c7003f2e3c00f806f05be16245cd8567145d007e00f8b991551007e020806f173608442aa801f142600ec0d0401f80de)))) (q (q (ReplayFast.packedGroup 6 0xe9c0108035185e18dc6d38dde8187125429d40158042020c006807f01860e3400a8b95074e30e409f804e802b005401040c380fe2f84006827700fe2f8420c8c7c804301fc01040a984f22642010c021017a26f2010c0a9017a008407280bd80fe022a05dc2d1076502e61e781f28153011403b806d801a045a022c00d1391005e03f804a801b005c022800d00da133403b80ba801b0034022811d076630e431a813f182212e466e406d808a01fc66480b901d5005e03680450152005c05dccc90172273200bccc9076618d46088641002e02ec66e881f08922e4a054c06d011701dc00f406d80fe0116022808b0019011602284cd00d9026e0b083d502b501b604d8045001a01dc6dd8b6d12f201b451f409b801a026c045c04500ee36ec04589788137003402284cd076e01dc60f8dbb013609a41bf8d73048e0734054815510c6031c08d86b3047d026e02284cd076e0dfc03b8c1f001a091c0e68dbb013602a61bf8979143a28fc1d08a4502de30bc31a8c110c82098c6bf409b9ae6071c43186b301e50116022801f04e204b2022c00d023a012c022815f077e34140f98567013606dc0928183029d026e022811d02be325c08d80c280d733742f58645086d005e6748d5a802b07b46628c890786347c0a0400d802e003400a806b01ce02f404d80c9071e328c01980a915ee34a45cb8c2f01aa154c31e8ae3194e280462440c99a52283205ecb6d099a0944508806d80da30ba04dcd2915fd005e0d78015802e01ac00a807f1a5230e45f081410136091200bc06b002a01fc1384015802a003403580171a5202f41288029171502f661786350c8234a405e8a4b103e0f6c6ac8a1f0192100c706812302d2341c52a40bd985e18d4320863716da13341078a3e802f34a40e680bd04a2005c5c840bd985e18d432086371a5228ec6e48b6d099a083c53040918aa6097c1e284aa802b01ac0068091002a045469480f5020a04dc05e81fc820b10440bf815703a2115c2be8138817b26b431e8ca70aa6097c25584a1028a053a048c091020a0452048c1250073101c6ad8e66802b26b431a8641103e0f6c1d0819b0c7e0a0431d85f3006601340418091181a30441e484391ab633743ca8d911862005449683ff02da05ac0e78107017a051424b8039052e06a44ae410583b6005c08640a9880e32e46ad854880db18d431b8641041d005666e8795187e0414618400d80da2be40368015001a01ac05480e780fe02e661782290c7d02a657b80a91a5228341c78c2f194618f431d8b97194e30ac2a989d3095604fc0fc40a9899a0edc1c78a0a80db0034035806d01522f8403f8d2917a102a6036806b015234a45c940a9802a01b426683b7071e2912036c00d00da2f8403f824480db0054006806b00da02a41e4838f194626b4167863b1856108c5d140a984a234a45c8406d801a01b4521408b9a5228ea036c2cf147900560d782b7001a049416781f2801b01ac03680151a5207346e488f116060034045401580d634a403680150136050461c409b9b92073448c800c80db00540358d2900fe05dc1d28c2f187218dc09f8232802b01ac6948014804b058c6a2401580d6005403680251b922bfa012cdc914960e34026806302c60efc65187db10d607045cb820916fa08040f580e310a21f6440280cb0b2e0092036c1af00d60b0c025826503e603f4051401580d60054036408b985e04cc56940159b920e341d081cd0066028451d808702c60efc3ed8015038208245618361092618f431a810f194e190420584ab1b42154423f843308e202e41e9400d871a022c6f58d1f001a04ec112406d835e012c16182b702ba09940f980a31852053c073863480d701b4664806d00d601fc4de406d80d62704054806b025601ac01d806d138a00a44df406d813601ac4e0806d015201ac095c249132d01b603681b300d604ac4e3838f138a26b41e48ca30c76272c6158422825706cc054806d00d604ac0b183bf0fb635140e08201177e26ca095c03b071e245444e83610c7a18d46538641086e11fc0b183bf0fb6351400a81c1041226d425288510926154409541b380d625e2054c06d00d609444bc409b926a37a2036c12d00d701dc035807f003d01ae03b801f00d606bc0f98029024901ae0d7827b0076091c0e684770dc201ac2038ccb009600fc1c881b5013606e4249849b04120f4c64585510cfd01ae13d82df00d604540d983a100a630a431a8c1101522f5c0b4806d03a909ee132804a826704cc31a427799922f4a139c01b035d06de2aa855b036d09c669482c281770e8404180bb0c1103ae00f80ea84d331342094229990208a2107c37f0742083c131cbf31b41097e2a984a284a313343d742499a522652122cc69157d08fe07982b4815b192c05642378d2e03b2119c02d1bbd03466d2899280830514068403980720102012c031004902b61d380ac845f00f402b407b842a01ea0c9c29d032508b624a8a46838f05540e342298a72334210cc053009a266a107c5e90c8631ca103c9f10259008601089c0820712541088c4680e700cc1eb4055993a18dc02a819c8003125456184a500020f7c342405586ba15440814027807a120c1cf84950d2a009c2598df10d0612c4308831f039e015403941fb84e2056a0fcc209013901260248454800b001450a41f5800a) (q (ReplayFast.packedGroup 6 0x4c00e80470176025c056800503ca047c5e34097801a00145e980771a5227b2023c02f0026008c00e800d000a011c04b8bd3198e2f8c5b180f910ad025e0178013003a00140568097172102ee006800516fe2e1c03b8097137100be0118013003a00340028da5017600bc5c380c988322e02017c02f001a001402b80fd17c5015e002811f00ae2f6205dc013015b01dc0644013802600740f9814f074a00340b781430c06007e24a81168027008c21c800d0176034404584d70586004c00f83911bd6154405681f2803f0034002801e81a302d4011401f82f203b424a801e817710e40118589001a02d406f40ad801a084408b8e59015a1a1205ac00502ba0492057cd1f1bd60f0c2a8836318860672011c023013501ce029806780762b2a011c0bb002a008c0028a4280cb12540334023803a005403283ab00e625e424a8673074a0054041804f0832008a039c015075600344c2838d181e30bc31a8c0d00e6341409f8159103628aa032c00d002a01945234073801a00541f88d1f1456206c0a18a5c80cb007403b80650ade12541d2801500e6019c4be407380ee019400a80c300ba155452b4065802a261c017806480cf120c34a84b080cb005453380531595007605a81af003a03440328077015e038406a8998803b10e4006824701b600740d084950202019a00ec0d1001a01cc01287db003a2bb2039c07301b7091c06d808b0331036e06882df004a1f6c4c9801d8412007205ac015141502be1c8800d016a009457682df015d02d60c0863300e90076006801d00ee02d44d1401d81b60e441d28083092a058c648801c81c3085401885fb133500c610a80311c45036e0068015031201dc50c8975023e2842068c00515ed032600289c4818f001400a8a42817b001409240bb802a28ec05d8cd3015502e60068049880e0e3c1da87af02c632e45f683e507e236dc02440af932610645724065801a2bea014c25b08a6103c2a2810e800b02bc00280b900ca00a424a808300ba30bc2ad86350ae62e7a002c0b900ca00146dd8029001a34a405e8ba1001a01940028da508ee36ec57d80c19b4a054403d81570f0102f65ea8b8b059e2c1205cc065000a36ec00689c913820b5c4ca40b594062c52057c0770009019603280ab802a28fa032c0bb0742020c05a405d988a0672020c0151489007e2b78066800b026c0f98029000a01b424a83a70106017400f855b035a01d42008040803f156c002806d092a007c1d3808301d2057c08e82091a0a0adc200857300821a1454280c0800b01b41d3801f092a325c07f81f30ab600140418065080618240d7866d1845019600f81f301fe325c03683a7010605c401a80290299017600d80db006b100424a80348083187c02e401f83e60b0c00f806d1cb600f63428c11040d00d61bc87e68053010401482c30052003401a814f015600a401e8819035d017610a84a8807b02ac03283a70052105c041834f06aa00f41e1805d023a057c07480e10ace06fc20e405d815600a40d7403d880602e41af8033007a06bc64b815f015e017412a40b98cbe18d2055c02901710196014806c806b05fc0ab8035027200841978a06808334a4123808b025a00a6006807701560e3c01080291a5201941e4803b135a18d431d8c0d0be630ac05e8041135d02f64d686350c8202a46da89a8815326b431d8c2b0be618d4606803b079201061e7804080cb36ec4d18cd3133500a66dd802900ca08644d18997133637c40684065935a18f431a8ca70c82019405489e11b6a0acc4f140a99ae202a44e64065871e00840324029871e008401480bd00cb01940ff8b4480cb0f246d289e100f62d345b78c8d08060514032407b87920f3c0a8807b165d02f66dd8b051b4a2c341258aec80530e9c04184950052100c0f1864880530e3c0108dbb0052106456b4029871e008420c8029168d02ee0068015148d02ae055800d0872005404180bb125e29941d08c2f0c6a3034320881f1b420f6c2408d591456100c304849914ba100c2ad814b02160a2407880ef025102ee0558419002a30bc31e8ca7033a156c52b40b59b6a08c432140ab80ee00544bc409b802a012a033c04d045612d201ac355021100860ab8d5f03c100560108015013600d2016c13b1669005600a80bb0241008600a8021009a00b4329802100fe02ac00a83a70106244c48b8066815701fc5c8403580fe00d2033c23101c90056006801515f602ac05e80671772082c6558b3c815701b404dc0bd0136019a047c0ab0fd100d600a8aef0aae003401a406989da0db41ea86870772198c34c83bc80cf01fc03480671662023c03480c901d601a406380b500fe00b449f8b8a819301fc06440eb80fa2e42064c06901910396016804d002a17542f48d9880d302d407280c680cf031c05a80670c26101415e4067818e2e7c0a380eb0bba178460886410bae031c016804d016a0e9c00a829100d2019c6da89530f5503ae1588b9e81cb00b41eb40c9802a2bba047c08f029e0adc06386130bd2093c63081f2811f0adc0478015035e05642068c9511922594315408f824a07cc06380b502a61004016808f1902085a063c9c1017602d600680b51772003401a80a1002102d602280b5001a24bc4998d1b02a62e8205ac0b5187100d657d8015802a0034010804d006a01fc18681c2806b) (ReplayFast.packedGroup 6 0x1fc02b825100a9004600c80110052001c00a805713c2016a00ac0290022001c6648019071a34ac00a802d00a5005601b8b8b015e00540a38072805b00a41c68ca3002100a600380048023001c0028007002200c402b839102c607ec00c401180fe001c04d8011011a0884365401180320e341da802900320e34203810f092607ec09f83e5085e1544008402980320e34203802908a604c41db402980320e341da8407005100660038022802300dc03f85391969001e0be802d1bf20064003818700e2010c008406180662bca00cc18711de0064016861700c206440138d9d1976068c03e8dc5022201c44f080c502cd01f61f5866280e337e40c38061000e0902016c17d000500660be8d15030e11642bd80071b7237e2003c07d00e210441ff837d005a3454007801919f230b40c382d9076e0ed46fc88ef119e0fac1f28227034a029419b8dbb1812082400380ab00660d8431e8cb1067502ae0558c8d138902ae255868918820d8401d8994800f001c5c58b9105ba2bba038c02d1a2a003c00c818708b601c403e82f30f5e03140138ca5024e02960cf81a511a62c4a03eccf9000501c667c818708aa0f94001818705e60ee2016ccf90c2e000a013c071076e07341c780271992015a013c2a505320724123820509ce13d4013847306fa122403887ef10ce0fa46574027854a0a640e6824700ee0814016802700e213d427884e705460edc1bf83b908e6122416282c900e21fbc1fa85a9034e04fc190402d85460a9414c82a7175601c43d74027839a01c448e87af004e255445780cf11b1009e15282470546090424382a309e21614038802d00e2009c3d78bdf00fa2354455824d12a101f60138bdf09ee0a9c1f182a309e216141528299048e081403888b7051900b643b8879095e2102013c24705460a94121802709e21614038829900ee00b4243820503da204c40884af0ff501566d284771b76000403e80c100a9021e4f3803c80db0004027406980fe015a02dc0250849013646f88d7119a030c448404992f6297420c8a568063021c0448056805f008c000c001005e0124081806c805f028401a4001814200bc0008215006217ec0344031805e00c4000c02f0142000408f804c805f3694050805b083200ba050c0770045027e279829280df01bc617409b84260122000c00103b9025e00089f8811f00045444083800229fa03ec001157501d60008a8e80e70004548406d80022a92035c001150501a6000898e80cf000454f405b8002262a02bc00113ed01560008a8a80a7000455a404f80022aba026c001156d01260008aa2808f000453e404580022ab2020c001159900f6000898880730004558403580022632017c001154100b60008892804f000447440238002046200ec3a30069005629c863880272714045800103d22712008c187076e0ed46fc8061119e090473583eb1aa100363d78a70800b2aac000c0131a5200140068001002227b44ee8cd3002500460008013001a0014008817919a60432008cd27018e00060008013001a005400881ef19a60452008c001001a00545238011008e0004055401180020044020400180020034024801d00020e4400982df02c62fb42a88023042207ca011c013092a00f4253401d801a045c0098d29001a349c4e44001802200345de8011173e004c10880010027009c0118011008a004c0178391092a0e9c041802d1606059400e8d1c805b009c0088023005e01cc5e440278026011416f80270046004415b4027802601140178da5004e00cc3ed82091c45009e0118011115a008c0178011137622a401389de8047004c016802300a600e4017402d8586004c02282650046014c022801319aa00bc016806700e900b601181f3042a17ec01740238046004c20380450722021c006812113c20294014c10f00520f9401688fc805300a4087402381ea008c022404780a600e2022c09b002200545228013071a00bc00a8c791b0e02ac01cc99100aa190a017c013001a00540178a65002a00340088a7703de0e3463c8039130900be008800d177a01b4011c0b9002700340028015002605e45e98a731b4a349c5c380d513d9004e0638023017a0014693801313a1008e05e8063005e004e6dd8da5000a004c069800500ae0322009c00513aa08bc4dc4011804634a402280130872003400280150142011c0088a72808f011c009811d092a013402280230872001400a80a10022289c52c815500ba34146238555061609d2026c04500460134009800d000a005402d8a4f14a601f424a8b51143d01160098dbb000a01140de804f016a04f2027c00d000a05e40b7810d090601aa023c4950406008a022c6970025008e0118005024a004c34b80448047008c022c045074a00340028015008e013c5278a7313020eac53a856f00ca2982027c013008e003400a807d009e26144bb84951b0e2d42027c0690025011e0228013000a00540dd81d7011e016a022c013001a00540228047018e01f403b8985013e25da023c045048e005404581d6808b004c0028023046e091c04540239b76004a00ec3d50412348a009c0450046004c00e8025008e00345bc4045808a007401183bf0056058c1d28ce51851011e00980450106008c00e8163074a013a022c01d00461f6c10483bf0056388c16f8044805f00145c8401d805e))) (q (ReplayFast.packedGroup 6 0x4c1c78401079201441ce80610036087c6a78027088210fc6518e0d00ca006201bcbe10011006e0a2801a800b00140ec4031800a016a017c005011500b60028112805700145074029800a2e2a013c005172d00062b58000800700040028002804700145a14021800a2cfa00fc005172100760028a4e803700145984019800a2d1200ac0050439004e00282c2801f0014577400d800a0802005c00514a1002651d800580fe001400080090046008412381cd000e064c00580590022003426784eb001e097412b8015071e36ec6d285d3003600c400c80130066159c09f819501322d4c00e801f173e00a45b780cd043e2bc200fc4770aaa072c3e082cb0bf900766d28ba304a600b200ac001001e0024010822d044e008c00684cf000e01640088027185e18f431a8619003a298c2598a76801f00040048023001a133c0108247039a001c02c8011186e003c02f8037005e0984604802b003e07c400a8215009100de000800916aa133c0118021048e0734003819300b20d3c0cb8b53003600aa017c0010012001c0118021001a133c02c801104ce082400f85d3003600cc09f802d1c462ee42c08bbc805b000402c80111b4a36ec019800b17462bf4711807b1771007e000800900460034267802100b2004402480270002016400880090042001c2aa801f148e125472c801d0d0900ae02688da80470364000400d80120edc00080090042091c0e6819300b200441c7800d16a6233420c88da801b00241c7800d00020d3c150829f0012008412381cd000e064c02c8011005a179401180b105aa09b2006c001001202cc150829f0042091c0e680070326003401682fe801b0004004838f00420a8414f8247039a001c0c98059009200b4006855b005d008e27580a7004d00860008247039a133411c80d7128a08f4652805f069e2db41c7802a803f017453b401d8002002c02c8011003a288c0618a2a803b226c05f8a64802b28d451b8a39018628c2009c00102e6027c09a849f0025002600e80a3024200540258001000e002c0a782b7003e045c265894504fe003c66c812503e6117c004401f8002016408f8010803b012c00081930436099412381cd0016001c64b81f302ea33c4092814f010a0adc0d7801d022d005612381cd0096001c00f8265158e086c64b813f004200540e98185038a087c0fa40158002064c10d8e1916a60a7c1a78014804300040c98e1906aa037468881f716a5007e005814f0002012c00f8cd9004204940f98273014500860258001003e3364092800102be007c66c81f30296156c08e8d050ace1fd200fc0070002003c4a2800b016e0adc0a780a30d02007c69f401782f60002005c0350016005a00ac0010436386400a400b801637bc26787af004100360008193091608ec01b807f05520032005c00b006a00e403f800100b2004401a80270aaa008a01cc00100b201fc024403780fe29d201ac12f000100c600080b316aa003c12b8c08805f000402c801100fe008a013c4e314cd008e02e8a468017133400540218002001c01380230042064c2678031005e00b2018c4df09d215a4445400b80020edc1bf8021032608e4261800b16aa12240c78920805f000426783b706fe009c0118021032608e46b9834b005500b615a834b0a622d82015c26d04d607c411140299c462e82011c00100be062c0594021800208d40c68b54803700041c780fb0b6e0272005c001047213342604005811200060118001000a36ec03440058046001402b8dbb0001001604d8abe8003001c011800100ee0042000c0210002015c03f8be1001601aa000c0210002001404789ad0c7a329c011838f194602440204005808e0f2401d835f0c7630ac011838f19460f2421180388003000400280a10035008600080048017033c04140018002002c6e4802280170004011807f0041000601180290002020c01d802b00ae0b7c0b180250022019c23b8201185e07ac0d880e30c7e1f6400580cb17d500ae0008029011a025a000ccc900ae00a4011838d00020efc16f8163004a00ac008804f19460ed423b820103da20141b0863d194e12ac2a8843307de20342cb8038805308243ed809b00ad0086036805680370084008804f0036015c04086071ccd00860038044803700bc0274011802231ac55f40198126239200ac1f104dd00460088978802702240874011802226f401a80110032006c0968da51b76004c00a89b2803700d42e9812c8033077c5c5401180220e4400c816310d5006600c89b2802300d4096838f06a204bc00889c480330064614863d0b9200d41238003035611dc100820d0036267c4e581e71b1a214424880790aa222242c5887480372714096820d185238fc31e8ca7150e272c3d784c91391006671f89c8802b006c4ca4011934e02a44ca4007805200540038019004201cc008802d00ae36ec0ff8082805b00a400a800700220084039809b005900860088015000e00a465580210106015c1e4803b006232144f34031800e008402b8015013500a600380290042015c6558019002201dc10980310c7e32044808086806330bc4d6803c804300641c78020805300a400380748053001c00c80291b76015c1098011005b052404a4029805200440a284030032001c66480570f5e0004091804f09923232014c007008d005600c8011000e) (q (ReplayFast.packedGroup 3 0x28f45248e47185d00061c7800b000a0004012803306c22b0c31e8495194e12ac0048ca3191a09645ce40098f3e2e82000c00b001a00040f68477000a00543fb4005800600141048c09189200246c98000801b018c006400b805e0042004c03f0021001e03780018026001c6dd8000800f001c00440018002003a003c001001e001c08e80170016007a00bc0170599002e046802b0066171a003c013047600b407b88c88003002c0038001003a0ecc31f8c810fba00a2000c00b000200240a080050129002e003801f0062004a003c00700322f8400580350036008a00cc037006a0064010801b879e00a200cc037006a) (ReplayFast.packedGroup 1 0x6002c00380010009001e073800a800b001c01980051c45001e5238007148600144cf8008800f001c51e40098016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21293 : (runProg 6 (evenMask 217) (s21293,get4 s21293 0) p21293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h52 h54 h56 h72 h80 h85 h94 h98 h99 h103 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u54 (R u52 (R u34 Z2553 34) 52) 54)
  have u116 := (R u52 Z2647 52)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s21293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5367 u50 50),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1038 u116 116),Z6896,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u37 Z2278 37),Z3446⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z5853 u50 50) u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1307,(R Z7042 u94 94),Z1307,Z1307⟩,(R u52 Z2597 52),Z3793⟩,⟨⟨Z560,Z6274,Z560,Z560⟩,⟨Z1515,Z7230,Z1515,Z1515⟩,(R u57 Z2950 57),(R Z4100 u50 50)⟩,⟨⟨(R u80 Z755 80),Z6725,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u101 Z1893 101),(R Z7533 u99 99),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z3259,(R (R (R Z4762 u8 8) u50 50) u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5452,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1145 u85 85) u94 94) u118 118),(R Z6921 u94 94),(R (R (R Z1145 u85 85) u94 94) u118 118),(R (R (R Z1145 u85 85) u94 94) u118 118)⟩,Z2348,Z3577⟩,⟨⟨Z300,(R Z5994 u99 99),Z300,Z300⟩,⟨(R u91 Z1382 91),(R Z7086 u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u54 Z2762 54),Z3854⟩,⟨⟨(R u108 Z606 108),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1572 27),Z7278,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u57 (R u27 Z3015 27) 57),Z4212⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z6759,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u37 Z1971 37),(R (R (R Z7586 u21 21) u85 85) u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3291,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5568 u56 56) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1196 u85 85),(R (R Z6963 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2389,Z3642⟩,⟨⟨(R u65 Z434 65),(R (R Z6050 u21 21) u85 85),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1402 27),(R Z7143 u99 99),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2855 u103 103),Z3891⟩,⟨⟨Z676,Z6476,Z676,Z676⟩,⟨(R Z1629 u16 16),Z7337,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u121 Z3137 121),Z4512⟩,⟨⟨Z928,(R (R (R Z6809 u21 21) u85 85) u99 99),Z928,Z928⟩,⟨(R u121 Z2106 121),(R (R Z7632 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3317,(R (R (R Z4887 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5741 u50 50),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1240,(R Z7003 u99 99),Z1240,Z1240⟩,Z2443,Z3713⟩,⟨⟨Z508,(R (R Z6118 u21 21) u85 85),Z508,Z508⟩,⟨(R Z1496 u94 94),(R (R Z7202 u21 21) u85 85),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 Z2931 121),(R (R (R Z4026 u8 8) u50 50) u72 72)⟩,⟨⟨(R u80 Z710 80),Z6608,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38) u50 50),Z7383,(R (R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38) u50 50),(R (R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38) u50 50)⟩,Z3196,(R Z4656 u112 112)⟩,⟨⟨Z989,(R Z6854 u99 99),Z989,Z989⟩,⟨(R u108 Z2203 108),(R Z7718 u94 94),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3375,(R Z5095 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5403 u50 50),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,Z6903,Z1095,Z1095⟩,(R u101 Z2307 101),Z3483⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5861 u50 50),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1347,Z7048,Z1347,Z1347⟩,(R (R Z2644 u99 99) u116 116),Z3813⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z6366 u99 99),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1519,(R Z7242 u94 94),Z1519,Z1519⟩,(R u121 Z2974 121),Z4120⟩,⟨⟨(R u80 Z760 80),Z6731,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1903 101),Z7566,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3264,(R (R (R Z4792 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5462,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,Z6927,Z1154,Z1154⟩,(R Z2354 u38 38),Z3602⟩,⟨⟨(R Z322 u8 8),Z6009,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1387 91),(R (R Z7099 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u54 (R (R Z2778 u38 38) u50 50) 54),Z3861⟩,⟨⟨Z640,(R (R Z6428 u21 21) u85 85),Z640,Z640⟩,⟨(R u91 Z1586 91),Z7292,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 (R u91 Z3041 91) 121),Z4324⟩,⟨⟨(R Z852 u21 21),(R Z6770 u99 99),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z2011,(R (R (R Z7600 u21 21) u85 85) u99 99),Z2011,Z2011⟩,Z3297,(R (R (R Z4845 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5632 u50 50) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1202,(R (R Z6970 u21 21) u85 85),Z1202,Z1202⟩,Z2395,Z3661⟩,⟨⟨Z459,(R Z6060 u94 94),Z459,Z459⟩,⟨(R u91 Z1423 91),Z7162,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2893,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z680,(R Z6526 u94 94),Z680,Z680⟩,⟨(R u80 Z1640 80),(R Z7347 u94 94),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u121 Z3144 121),Z4544⟩,⟨⟨Z933,(R (R Z6816 u21 21) u85 85),Z933,Z933⟩,⟨(R u34 Z2135 34),(R Z7655 u99 99),(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z3326,(R (R (R Z4892 u8 8) u50 50) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z5778 u36 36) u50 50),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1249,Z7010,Z1249,Z1249⟩,(R (R Z2461 u16 16) u44 44),Z3722⟩,⟨⟨(R u27 Z518 27),Z6162,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1503,Z7209,Z1503,Z1503⟩,(R u121 Z2935 121),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z724,Z6625,Z724,Z724⟩,⟨(R (R Z1788 u33 33) u36 36),Z7391,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R (R Z3209 u94 94) u118 118),(R Z4672 u112 112)⟩,⟨⟨(R u52 Z1004 52),Z6861,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u108 Z2257 108),(R Z7771 u99 99),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3384,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5408 u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u54 Z1110 54),(R Z6908 u99 99),(R u54 Z1110 54),(R u54 Z1110 54)⟩,(R u101 Z2317 101),Z3539⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5956,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1363 27),Z7056,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R (R u52 (R (R Z2673 u36 36) u50 50) 52) u56 56),Z3818⟩,⟨⟨(R u80 Z592 80),Z6394,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1554 27),(R Z7259 u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2978 121),Z4144⟩,⟨⟨Z768,Z6743,Z768,Z768⟩,⟨(R u101 Z1940 101),(R (R Z7572 u21 21) u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z3270,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5494 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1180,(R Z6950 u99 99),Z1180,Z1180⟩,(R Z2377 u112 112),Z3619⟩,⟨⟨Z343,Z6026,Z343,Z343⟩,⟨(R u91 Z1391 91),(R (R Z7106 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2827 u56 56),Z3868⟩,⟨⟨Z647,(R (R Z6442 u21 21) u85 85),Z647,Z647⟩,⟨(R u91 Z1596 91),(R (R Z7320 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u108 Z3097 108),Z4368⟩,⟨⟨(R Z906 u50 50),Z6778,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7607 u21 21) u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z3305,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5659 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6977,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2427,Z3668⟩,⟨⟨Z481,Z6078,Z481,Z481⟩,⟨(R u91 Z1427 91),(R (R Z7175 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2906 u116 116) u118 118),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z690,(R Z6582 u99 99),Z690,Z690⟩,⟨Z1650,(R Z7364 u99 99),Z1650,Z1650⟩,Z3158,Z4612⟩,⟨⟨(R u27 Z954 27),Z6823,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2150,Z7673,Z2150,Z2150⟩,Z3341,(R Z4959 u112 112)⟩⟩,⟨⟨⟨Z177,(R (R Z5840 u50 50) u112 112),Z177,Z177⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7022,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2537,Z3746⟩,⟨⟨(R u27 Z531 27),Z6188,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1507,(R (R (R Z7216 u21 21) u85 85) u94 94),Z1507,Z1507⟩,(R u121 Z2941 121),Z4056⟩,⟨⟨Z742,Z6712,Z742,Z742⟩,⟨(R u37 Z1879 37),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3232,(R Z4716 u56 56)⟩,⟨⟨Z1016,Z6876,Z1016,Z1016⟩,⟨(R u108 Z2264 108),(R Z7789 u99 99),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3415,(R (R Z5172 u50 50) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5431,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u54 Z1115 54),Z6915,(R u54 Z1115 54),(R u54 Z1115 54)⟩,Z2335,Z3551⟩,⟨⟨(R Z295 u72 72),(R (R Z5978 u21 21) u85 85),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u91 Z1378 91),Z7066,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u54 (R u37 Z2708 37) 54),Z3824⟩,⟨⟨(R u80 Z602 80),(R (R Z6404 u21 21) u85 85),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u27 Z1565 27),Z7266,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2982 121),Z4188⟩,⟨⟨(R u80 Z809 80),(R Z6753 u94 94),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 Z1961 37),(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3277,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1184,Z6958,Z1184,Z1184⟩,Z2382,Z3635⟩,⟨⟨(R Z352 u103 103),Z6036,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u27 Z1397 27),(R Z7123 u94 94),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2836,Z3881⟩,⟨⟨Z668,(R (R Z6448 u21 21) u85 85),Z668,Z668⟩,⟨Z1608,(R (R Z7326 u21 21) u85 85),Z1608,Z1608⟩,(R u57 Z3112 57),(R Z4444 u112 112)⟩,⟨⟨Z921,Z6800,Z921,Z921⟩,⟨(R (R (R Z2062 u72 72) u103 103) u112 112),(R (R Z7621 u21 21) u85 85),(R (R (R Z2062 u72 72) u103 103) u112 112),(R (R (R Z2062 u72 72) u103 103) u112 112)⟩,(R Z3313 u112 112),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5711 u36 36) u50 50),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1232,(R Z6986 u94 94),Z1232,Z1232⟩,(R (R Z2433 u103 103) u112 112),Z3691⟩,⟨⟨Z501,Z6094,Z501,Z501⟩,⟨Z1447,Z7180,Z1447,Z1447⟩,(R (R Z2911 u116 116) u118 118),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u80 Z701 80),(R Z6598 u99 99),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7371,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u54 Z3175 54),Z4640⟩,⟨⟨(R u91 Z971 91),(R Z6837 u94 94),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2168 u98 98),(R (R Z7699 u94 94) u99 99),(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3357,(R Z5082 u50 50)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5849 u56 56) u112 112),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7030,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R Z2591 u98 98) u116 116),Z3760⟩,⟨⟨(R u91 Z554 91),Z6232,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1511,(R (R Z7222 u21 21) u85 85),Z1511,Z1511⟩,(R u121 Z2945 121),Z4076⟩,⟨⟨(R u80 Z751 80),(R (R Z6718 u21 21) u85 85),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z7499 u21 21) u85 85),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,Z3245,(R (R (R Z4747 u8 8) u56 56) u72 72)⟩,⟨⟨Z1027,Z6889,Z1027,Z1027⟩,⟨(R (R u108 Z2272 108) u112 112),Z7810,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3437,(R Z5334 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5393 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1039 u116 116),Z6899,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u37 Z2285 37),Z3449⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z5857 u50 50) u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1324,(R Z7044 u99 99),Z1324,Z1324⟩,(R u52 Z2600 52),Z3799⟩,⟨⟨Z565,Z6276,Z565,Z565⟩,⟨Z1516,Z7233,Z1516,Z1516⟩,(R u57 Z2952 57),Z4104⟩,⟨⟨(R u80 Z757 80),Z6726,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 Z1898 101),Z7541,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3260,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5458 u50 50),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1146 u85 85) u94 94) u118 118),(R Z6923 u99 99),(R (R (R Z1146 u85 85) u94 94) u118 118),(R (R (R Z1146 u85 85) u94 94) u118 118)⟩,(R Z2350 u38 38),Z3591⟩,⟨⟨Z317,(R Z5996 u99 99),Z317,Z317⟩,⟨(R u91 Z1383 91),(R (R Z7095 u21 21) u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R u54 (R (R Z2774 u38 38) u50 50) 54) u56 56),Z3858⟩,⟨⟨(R u80 Z608 80),(R (R Z6418 u21 21) u85 85),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1580 91),Z7282,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 (R u91 Z3029 91) 121),Z4224⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z6762,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u37 Z1972 37),(R (R (R Z7587 u21 21) u85 85) u94 94),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3292,(R (R (R Z4832 u8 8) u50 50) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5587,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1199,(R (R Z6965 u21 21) u85 85),Z1199,Z1199⟩,Z2391,Z3644⟩,⟨⟨(R u65 Z437 65),(R (R Z6051 u21 21) u85 85),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1404 27),(R Z7144 u99 99),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2856 u103 103),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z677,(R (R Z6498 u94 94) u99 99),Z677,Z677⟩,⟨(R Z1630 u16 16),Z7338,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u121 Z3138 121),Z4520⟩,⟨⟨Z930,(R (R Z6810 u21 21) u85 85),Z930,Z930⟩,⟨Z2117,(R (R Z7634 u94 94) u99 99),Z2117,Z2117⟩,Z3319,(R (R (R Z4889 u8 8) u50 50) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5770 u36 36) u56 56) u112 112),Z141,Z141⟩,⟨Z1242,(R Z7004 u99 99),Z1242,Z1242⟩,Z2449,Z3716⟩,⟨⟨Z509,(R Z6134 u99 99),Z509,Z509⟩,⟨(R (R Z1498 u85 85) u94 94),Z7203,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,(R u121 Z2932 121),(R (R (R Z4028 u8 8) u50 50) u72 72)⟩,⟨⟨(R u80 Z712 80),Z6609,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u50 50),Z7386,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u50 50),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u50 50)⟩,(R Z3205 u118 118),(R (R Z4660 u56 56) u112 112)⟩,⟨⟨Z995,(R Z6855 u99 99),Z995,Z995⟩,⟨(R Z2222 u99 99),(R Z7721 u94 94),(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3378,(R Z5096 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5404 u50 50) u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1106,(R (R Z6904 u21 21) u85 85),Z1106,Z1106⟩,(R u101 Z2310 101),Z3495⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5862 u50 50),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1354 u94 94),Z7051,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R (R Z2645 u99 99) u116 116),Z3814⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z6368 u99 99),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1520,(R Z7243 u94 94),Z1520,Z1520⟩,(R u121 Z2975 121),Z4124⟩,⟨⟨Z761,Z6734,Z761,Z761⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R (R Z7567 u21 21) u85 85) u94 94),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,Z3265,(R (R (R Z4793 u8 8) u50 50) u72 72)⟩⟩,⟨⟨⟨Z35,Z5463,Z35,Z35⟩,⟨Z1158,Z6930,Z1158,Z1158⟩,Z2365,Z3613⟩,⟨⟨(R Z323 u8 8),Z6010,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1388 91),(R (R Z7101 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R u54 (R (R Z2779 u38 38) u50 50) 54) u56 56),Z3863⟩,⟨⟨Z642,(R (R Z6430 u21 21) u85 85),Z642,Z642⟩,⟨(R u91 Z1590 91),(R (R Z7307 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z3052,Z4340⟩,⟨⟨Z883,Z6771,Z883,Z883⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z7603 u21 21) u85 85) u99 99),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z3299,(R (R (R Z4852 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5639 u50 50) u56 56),Z88,Z88⟩,⟨(R Z1223 u56 56),(R Z6973 u99 99),(R Z1223 u56 56),(R Z1223 u56 56)⟩,Z2398,Z3663⟩,⟨⟨Z471,(R Z6066 u99 99),Z471,Z471⟩,⟨(R u91 Z1424 91),Z7165,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2894,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z681,(R Z6528 u94 94),Z681,Z681⟩,⟨Z1641,(R Z7348 u94 94),Z1641,Z1641⟩,(R u121 Z3149 121),(R (R Z4568 u36 36) u50 50)⟩,⟨⟨Z934,(R (R Z6817 u21 21) u85 85),Z934,Z934⟩,⟨(R Z2140 u44 44),Z7661,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3327,(R (R (R Z4899 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5796 u50 50) u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1251 u72 72),Z7011,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u57 Z2503 57),Z3724⟩,⟨⟨(R u27 Z522 27),Z6178,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1504,Z7210,Z1504,Z1504⟩,(R u121 Z2938 121),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z735,Z6627,Z735,Z735⟩,⟨(R Z1791 u33 33),Z7397,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R (R Z3210 u94 94) u118 118),(R Z4684 u50 50)⟩,⟨⟨(R u52 Z1005 52),Z6862,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u108 Z2258 108),(R Z7774 u99 99),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3385,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5414 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u54 Z1111 54),Z6909,(R u54 Z1111 54),(R u54 Z1111 54)⟩,(R u101 Z2322 101),Z3545⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5958,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1365 27),(R Z7059 u99 99),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2700,Z3820⟩,⟨⟨Z593,(R (R Z6401 u21 21) u85 85),Z593,Z593⟩,⟨(R u27 Z1558 27),(R Z7260 u99 99),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2979 121),Z4148⟩,⟨⟨Z776,Z6750,Z776,Z776⟩,⟨(R (R Z1957 u98 98) u118 118),(R (R Z7573 u21 21) u85 85),(R (R Z1957 u98 98) u118 118),(R (R Z1957 u98 98) u118 118)⟩,Z3271,(R (R (R Z4807 u8 8) u50 50) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z5496 u50 50),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1181,Z6951,Z1181,Z1181⟩,(R Z2378 u112 112),Z3620⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6030,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1392 91),(R Z7109 u99 99),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2829 u56 56),Z3874⟩,⟨⟨Z648,(R (R Z6443 u21 21) u85 85),Z648,Z648⟩,⟨(R u91 Z1597 91),(R (R (R Z7321 u21 21) u85 85) u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z3100 u116 116),Z4388⟩,⟨⟨(R Z909 u50 50),(R (R Z6793 u21 21) u85 85),(R Z909 u50 50),(R Z909 u50 50)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7610 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z3308,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5661,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1228,Z6980,Z1228,Z1228⟩,(R (R Z2429 u103 103) u112 112),Z3670⟩,⟨⟨Z484,Z6080,Z484,Z484⟩,⟨(R u91 Z1428 91),Z7176,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2907 u116 116) u118 118),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z691,(R Z6583 u99 99),Z691,Z691⟩,⟨(R u80 Z1651 80),(R Z7365 u99 99),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u54 Z3172 54),Z4616⟩,⟨⟨(R u91 Z964 91),(R (R Z6830 u94 94) u99 99),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z2155 108),Z7676,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3351,(R Z5032 u56 56)⟩⟩,⟨⟨⟨Z187,(R (R Z5841 u50 50) u112 112),Z187,Z187⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7025,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R (R Z2588 u98 98) u116 116) u118 118),Z3747⟩,⟨⟨(R u91 Z544 91),(R Z6190 u94 94),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1508,(R (R (R Z7218 u21 21) u85 85) u99 99),Z1508,Z1508⟩,(R u121 Z2942 121),Z4064⟩,⟨⟨Z744,Z6713,Z744,Z744⟩,⟨(R u37 Z1880 37),(R (R Z7493 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3233,(R Z4720 u56 56)⟩,⟨⟨Z1018,Z6884,Z1018,Z1018⟩,⟨(R u108 Z2265 108),Z7803,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3417,(R Z5181 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5432,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1133,Z6918,Z1133,Z1133⟩,Z2341,Z3564⟩,⟨⟨(R Z296 u72 72),(R (R Z5980 u21 21) u85 85),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z1379 91),Z7067,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2738 101),Z3830⟩,⟨⟨(R u80 Z603 80),(R (R (R Z6406 u21 21) u85 85) u94 94),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1566 27),Z7267,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 (R u27 Z3003 27) 57),Z4200⟩,⟨⟨(R u80 Z815 80),(R Z6755 u99 99),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u37 Z1962 37),(R (R (R Z7580 u21 21) u85 85) u94 94),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3280,(R (R Z4821 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z5507,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1193,(R (R Z6959 u21 21) u85 85),Z1193,Z1193⟩,Z2383,Z3637⟩,⟨⟨Z406,Z6046,Z406,Z406⟩,⟨(R u27 Z1398 27),(R Z7126 u94 94),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2837,Z3883⟩,⟨⟨Z669,(R Z6458 u99 99),Z669,Z669⟩,⟨Z1617,(R (R Z7327 u21 21) u85 85),Z1617,Z1617⟩,(R u57 Z3118 57),Z4464⟩,⟨⟨Z922,Z6801,Z922,Z922⟩,⟨(R u57 Z2067 57),(R (R Z7622 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3314 u112 112),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5732 u50 50) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1234,(R Z6987 u94 94),Z1234,Z1234⟩,(R Z2434 u103 103),Z3692⟩,⟨⟨Z504,Z6096,Z504,Z504⟩,⟨(R Z1469 u21 21),Z7182,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u57 Z2924 57),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z704,Z6605,Z704,Z704⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7372,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u54 Z3178 54),Z4644⟩,⟨⟨(R u91 Z977 91),(R Z6848 u99 99),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2170,(R (R Z7700 u94 94) u99 99),Z2170,Z2170⟩,Z3359,Z5089⟩⟩,⟨⟨⟨Z191,(R Z5850 u112 112),Z191,Z191⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7036,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R Z2592 u98 98) u118 118),Z3762⟩,⟨⟨(R u91 Z555 91),(R (R Z6242 u21 21) u85 85),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1512,(R (R Z7225 u21 21) u85 85),Z1512,Z1512⟩,Z2946,Z4080⟩,⟨⟨(R u80 Z752 80),(R Z6720 u94 94),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u101 Z1890 101),(R (R Z7500 u21 21) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z3247,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z1029,(R Z6892 u99 99),Z1029,Z1029⟩,⟨(R (R u108 Z2274 108) u112 112),Z7835,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3439,(R Z5336 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5397 u50 50) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1040 u116 116),Z6900,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u37 Z2291 37),Z3463⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z5858 u50 50) u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1329,Z7045,Z1329,Z1329⟩,(R (R Z2641 u99 99) u116 116),Z3810⟩,⟨⟨Z567,(R (R Z6350 u21 21) u85 85),Z567,Z567⟩,⟨Z1517,Z7236,Z1517,Z1517⟩,(R u57 Z2953 57),Z4112⟩,⟨⟨(R u80 Z758 80),Z6729,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u101 Z1899 101),Z7545,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3262,(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5460 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1147 u94 94) u118 118),Z6924,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,(R Z2351 u38 38),Z3593⟩,⟨⟨Z320,Z5998,Z320,Z320⟩,⟨(R u91 Z1384 91),(R (R (R Z7096 u21 21) u85 85) u94 94),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R u54 (R (R Z2776 u38 38) u50 50) 54) u56 56),Z3859⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z6420 u21 21) u85 85),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u91 Z1584 91),Z7285,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 (R u91 Z3038 91) 121),Z4244⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z6763,(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u37 Z1973 37),(R (R (R Z7597 u21 21) u85 85) u99 99),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3294,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1200 u85 85),(R (R Z6966 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2392,Z3645⟩,⟨⟨(R u65 Z441 65),(R (R Z6052 u21 21) u85 85),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1421 91),Z7158,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2857 u103 103),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z678,(R (R Z6500 u94 94) u99 99),Z678,Z678⟩,⟨(R Z1631 u16 16),Z7341,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u121 Z3142 121),Z4524⟩,⟨⟨Z931,(R (R Z6812 u21 21) u85 85),Z931,Z931⟩,⟨(R u34 Z2122 34),(R Z7652 u99 99),(R u34 Z2122 34),(R u34 Z2122 34)⟩,Z3321,(R (R (R (R Z4890 u8 8) u50 50) u56 56) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5774 u36 36) u50 50),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1245,(R Z7007 u99 99),Z1245,Z1245⟩,(R (R Z2458 u16 16) u44 44),Z3718⟩,⟨⟨Z510,(R Z6136 u99 99),Z510,Z510⟩,⟨Z1501,(R Z7206 u99 99),Z1501,Z1501⟩,(R u121 Z2933 121),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z715,Z6611,Z715,Z715⟩,⟨(R (R Z1786 u33 33) u36 36),Z7387,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R (R Z3206 u94 94) u118 118),(R Z4664 u112 112)⟩,⟨⟨Z1001,Z6857,Z1001,Z1001⟩,⟨(R u108 Z2251 108),(R Z7725 u94 94),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3380,Z5100⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z5405 u50 50),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u54 Z1108 54),Z6905,(R u54 Z1108 54),(R u54 Z1108 54)⟩,(R u101 Z2311 101),Z3514⟩,⟨⟨Z247,(R Z5865 u56 56),Z247,Z247⟩,⟨(R Z1355 u94 94),Z7052,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u52 Z2656 52),Z3816⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z6372,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1524,(R Z7246 u94 94),Z1524,Z1524⟩,(R u121 Z2976 121),Z4132⟩,⟨⟨Z764,(R (R Z6735 u21 21) u85 85),Z764,Z764⟩,⟨(R u101 Z1933 101),(R (R (R Z7569 u21 21) u85 85) u99 99),(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z3267,(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5467 u36 36) u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1169 u21 21),(R (R Z6946 u21 21) u85 85),(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2374,Z3615⟩,⟨⟨(R Z324 u8 8),Z6011,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1389 91),(R (R Z7102 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2806,Z3864⟩,⟨⟨Z643,(R (R Z6432 u21 21) u85 85),Z643,Z643⟩,⟨(R u91 Z1591 91),Z7315,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z3075 u44 44),(R Z4344 u112 112)⟩,⟨⟨Z885,Z6774,Z885,Z885⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z7604 u21 21) u85 85) u99 99),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3301,(R (R (R Z4853 u8 8) u50 50) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5640 u50 50),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6974,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2401,Z3665⟩,⟨⟨Z475,(R Z6068 u99 99),Z475,Z475⟩,⟨(R u91 Z1425 91),Z7166,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2895,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z688,(R Z6570 u99 99),Z688,Z688⟩,⟨(R u80 Z1642 80),(R Z7351 u94 94),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u121 Z3150 121),(R (R Z4576 u36 36) u56 56)⟩,⟨⟨Z935,(R Z6820 u99 99),Z935,Z935⟩,⟨(R u108 Z2144 108),Z7662,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3337,(R (R (R Z4900 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5805 u50 50),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1252 u72 72),Z7014,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u121 Z2516 121),Z3742⟩,⟨⟨(R u27 Z524 27),(R (R Z6182 u21 21) u85 85),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1505,Z7213,Z1505,Z1505⟩,(R u121 Z2939 121),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z738,Z6628,Z738,Z738⟩,⟨(R u108 Z1862 108),(R (R Z7489 u21 21) u85 85),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3211,(R Z4688 u50 50)⟩,⟨⟨(R u52 Z1008 52),Z6872,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u108 Z2259 108),(R Z7785 u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3388,(R Z5159 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5419,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u54 Z1113 54),Z6911,(R u54 Z1113 54),(R u54 Z1113 54)⟩,Z2325,Z3546⟩,⟨⟨(R Z272 u38 38),Z5962,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1372 27),Z7062,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u54 (R u37 Z2703 37) 54),Z3821⟩,⟨⟨(R u80 Z596 80),(R (R Z6402 u21 21) u85 85),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1559 27),(R Z7263 u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2980 121),Z4156⟩,⟨⟨(R u80 Z804 80),(R (R Z6751 u21 21) u85 85),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u37 Z1959 37),(R (R Z7576 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3274,(R (R (R Z4809 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5498 u50 50),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,Z6954,Z1182,Z1182⟩,(R Z2379 u112 112),Z3632⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6033,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1393 91),Z7116,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2830 u56 56),Z3875⟩,⟨⟨Z665,(R (R Z6444 u21 21) u85 85),Z665,Z665⟩,⟨(R u91 Z1598 91),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3105,(R Z4396 u112 112)⟩,⟨⟨Z910,Z6794,Z910,Z910⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R Z7611 u21 21) u85 85),(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,(R Z3311 u112 112),(R (R (R (R Z4861 u8 8) u36 36) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5666 u36 36) u50 50),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1229,Z6981,Z1229,Z1229⟩,(R (R Z2430 u103 103) u112 112),Z3689⟩,⟨⟨Z497,Z6082,Z497,Z497⟩,⟨(R u91 Z1429 91),(R Z7177 u94 94),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2908 u116 116) u118 118),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u80 Z698 80),(R Z6594 u99 99),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u80 Z1652 80),(R Z7368 u99 99),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u54 Z3173 54),(R Z4624 u112 112)⟩,⟨⟨(R u91 Z967 91),(R Z6833 u94 94),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z2156 108),Z7680,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3352,(R (R Z5043 u50 50) u56 56)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5842 u50 50) u112 112),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7026,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R (R Z2589 u116 116) u118 118),Z3756⟩,⟨⟨(R u91 Z548 91),Z6202,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1509,(R (R Z7219 u21 21) u85 85),Z1509,Z1509⟩,(R u121 Z2943 121),Z4068⟩,⟨⟨(R Z747 u16 16),Z6714,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u37 Z1881 37),(R (R Z7495 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z3234,Z4728⟩,⟨⟨Z1021,Z6885,Z1021,Z1021⟩,⟨(R u108 Z2269 108),Z7806,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3432,(R Z5188 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1143 u85 85) u94 94) u118 118),(R (R Z6919 u21 21) u85 85),(R (R (R Z1143 u85 85) u94 94) u118 118),(R (R (R Z1143 u85 85) u94 94) u118 118)⟩,Z2342,Z3572⟩,⟨⟨(R Z297 u72 72),Z5984,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u91 Z1380 91),(R (R Z7082 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2740 101),Z3835⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R (R Z6408 u21 21) u85 85) u94 94),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1570 27),Z7270,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 (R u27 Z3012 27) 57),Z4204⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z6756,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u37 Z1969 37),(R (R (R Z7582 u21 21) u85 85) u94 94),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3283,(R (R (R Z4822 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z5508,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1194,(R (R (R Z6960 u21 21) u85 85) u94 94),Z1194,Z1194⟩,Z2386,Z3639⟩,⟨⟨(R u1 Z411 1),Z6048,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1400 27),(R Z7139 u99 99),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2841,Z3885⟩,⟨⟨Z670,Z6462,Z670,Z670⟩,⟨Z1621,(R (R Z7330 u21 21) u85 85),Z1621,Z1621⟩,(R u121 Z3132 121),Z4468⟩,⟨⟨Z924,(R (R Z6806 u21 21) u85 85),Z924,Z924⟩,⟨(R u121 Z2093 121),(R (R Z7625 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3315 u112 112),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5735 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1236,(R Z6990 u94 94),Z1236,Z1236⟩,Z2437,Z3694⟩,⟨⟨Z506,Z6098,Z506,Z506⟩,⟨(R (R Z1494 u85 85) u94 94),Z7183,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R u57 Z2929 57),(R (R (R Z4022 u8 8) u72 72) u112 112)⟩,⟨⟨Z706,Z6606,Z706,Z706⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u50 50),Z7375,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u50 50),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u50 50)⟩,Z3181,Z4648⟩,⟨⟨(R u91 Z980 91),(R Z6850 u99 99),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2193 u44 44),(R (R Z7703 u94 94) u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3372,Z5090⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5851 u112 112),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7040 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R (R Z2593 u98 98) u116 116) u118 118),Z3763⟩,⟨⟨(R u91 Z557 91),(R (R Z6244 u21 21) u85 85),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1513,(R (R Z7226 u21 21) u85 85),Z1513,Z1513⟩,(R u57 Z2947 57),Z4092⟩,⟨⟨(R u80 Z753 80),(R Z6722 u99 99),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 Z1891 101),(R Z7503 u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z3251,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z1032,Z6893,Z1032,Z1032⟩,⟨(R (R u108 Z2275 108) u112 112),Z7836,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3441,(R Z5346 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5400 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1041 u116 116),Z6901,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u101 Z2304 101),Z3467⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5860 u50 50),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1331,Z7047,Z1331,Z1331⟩,(R Z2642 u116 116),Z3811⟩,⟨⟨Z579,(R Z6358 u94 94),Z579,Z579⟩,⟨Z1518,(R (R Z7239 u94 94) u99 99),Z1518,Z1518⟩,(R u121 Z2973 121),Z4116⟩,⟨⟨(R u80 Z759 80),Z6730,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u101 Z1901 101),Z7555,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3263,(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5461,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1148,Z6926,Z1148,Z1148⟩,(R Z2353 u38 38),Z3596⟩,⟨⟨(R Z321 u8 8),Z6000,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1385 91),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R u54 (R Z2777 u38 38) 54) u56 56),Z3860⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z6426 u21 21) u85 85),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1585 91),Z7286,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 (R u91 Z3040 91) 121),Z4252⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R Z6766 u21 21) u85 85),(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R u37 Z1974 37),(R (R (R Z7599 u21 21) u85 85) u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3295,(R (R (R Z4843 u8 8) u50 50) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5606,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,(R (R Z6969 u21 21) u85 85),Z1201,Z1201⟩,Z2394,Z3649⟩,⟨⟨(R u65 Z443 65),(R Z6058 u94 94),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1422 91),Z7161,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2858 u103 103),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z679,(R Z6514 u94 94),Z679,Z679⟩,⟨(R Z1632 u16 16),(R (R Z7344 u94 94) u99 99),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u121 Z3143 121),(R Z4528 u112 112)⟩,⟨⟨Z932,(R (R Z6813 u21 21) u85 85),Z932,Z932⟩,⟨(R u34 Z2134 34),(R Z7654 u99 99),(R u34 Z2134 34),(R u34 Z2134 34)⟩,Z3322,(R (R (R Z4891 u8 8) u50 50) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R (R Z5775 u36 36) u50 50) u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1248 u72 72),(R Z7008 u99 99),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R (R Z2460 u16 16) u44 44),Z3719⟩,⟨⟨Z511,Z6150,Z511,Z511⟩,⟨Z1502,Z7207,Z1502,Z1502⟩,(R u121 Z2934 121),(R (R (R Z4036 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z722 u94 94),Z6612,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1787 u33 33) u36 36),Z7390,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R (R Z3208 u94 94) u118 118),(R Z4668 u112 112)⟩,⟨⟨(R u52 Z1002 52),Z6858,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u108 Z2252 108),(R Z7770 u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3382,Z5115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5407 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1109,(R Z6906 u94 94),Z1109,Z1109⟩,(R u101 Z2316 101),Z3538⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5954,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1356 u94 94),(R (R Z7055 u21 21) u85 85),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R (R u52 (R (R Z2670 u36 36) u50 50) 52) u56 56),Z3817⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z6378,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1526,(R Z7257 u99 99),Z1526,Z1526⟩,(R u121 Z2977 121),Z4136⟩,⟨⟨Z765,(R Z6739 u99 99),Z765,Z765⟩,⟨(R u101 Z1935 101),(R (R Z7570 u21 21) u85 85),(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z3268,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5490 u56 56) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1170 u21 21),(R Z6948 u94 94),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R Z2376 u112 112),Z3616⟩,⟨⟨Z326,Z6022,Z326,Z326⟩,⟨(R u91 Z1390 91),(R (R Z7105 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2824,Z3866⟩,⟨⟨Z644,(R (R Z6441 u21 21) u85 85),Z644,Z644⟩,⟨(R u91 Z1592 91),Z7318,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u108 Z3090 108),(R Z4348 u50 50)⟩,⟨⟨Z894,Z6777,Z894,Z894⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7606 u21 21) u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z3303,(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5642 u50 50),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6976,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2424,Z3666⟩,⟨⟨Z480,Z6070,Z480,Z480⟩,⟨(R u91 Z1426 91),Z7174,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2905,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z689,(R Z6578 u99 99),Z689,Z689⟩,⟨(R u80 Z1649 80),(R Z7362 u99 99),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z3155,(R Z4584 u36 36)⟩,⟨⟨(R u27 Z941 27),Z6821,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z2147 108),Z7665,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3339,Z4906⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z5839 u50 50) u56 56) u112 112),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1253 u72 72),Z7015,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u121 Z2529 121),Z3743⟩,⟨⟨(R u27 Z528 27),(R (R Z6184 u21 21) u85 85),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1506,(R (R Z7215 u21 21) u85 85),Z1506,Z1506⟩,(R u121 Z2940 121),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z739,Z6710,Z739,Z739⟩,⟨(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R (R Z7490 u21 21) u85 85) u94 94),(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R (R Z1867 u98 98) u99 99) u116 116)⟩,Z3219,(R Z4712 u56 56)⟩,⟨⟨Z1010,Z6873,Z1010,Z1010⟩,⟨(R u108 Z2263 108),(R Z7786 u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3390,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5425 u50 50),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u54 Z1114 54),Z6912,(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2329,Z3550⟩,⟨⟨(R Z294 u72 72),Z5974,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u27 Z1377 27),Z7063,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u54 (R u37 Z2706 37) 54),Z3823⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z6403 u21 21) u85 85),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1560 27),(R Z7264 u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2981 121),Z4160⟩,⟨⟨(R u80 Z806 80),Z6752,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 Z1960 37),(R (R Z7577 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3276,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z5504 u56 56),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1183,Z6957,Z1183,Z1183⟩,(R Z2381 u112 112),Z3633⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6034,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u27 Z1395 27),(R (R Z7119 u94 94) u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2834,Z3880⟩,⟨⟨Z666,(R (R Z6446 u21 21) u85 85),Z666,Z666⟩,⟨Z1606,(R (R Z7324 u21 21) u85 85),Z1606,Z1606⟩,(R u57 Z3106 57),Z4440⟩,⟨⟨Z920,Z6798,Z920,Z920⟩,⟨(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R Z7618 u21 21) u85 85),(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R (R Z2061 u72 72) u103 103) u112 112)⟩,Z3312,(R (R (R (R Z4862 u8 8) u36 36) u50 50) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5694 u50 50) u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1231,(R (R Z6983 u94 94) u99 99),Z1231,Z1231⟩,(R (R Z2432 u103 103) u112 112),Z3690⟩,⟨⟨Z498,Z6084,Z498,Z498⟩,⟨Z1446,(R Z7179 u99 99),Z1446,Z1446⟩,(R Z2909 u118 118),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R u80 Z699 80),(R Z6596 u99 99),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R Z1654 u94 94),(R Z7369 u99 99),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z3174,(R Z4628 u50 50)⟩,⟨⟨(R u91 Z970 91),(R Z6834 u94 94),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z2159 108),(R (R Z7697 u94 94) u99 99),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3353,(R Z5053 u56 56)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5843 u56 56) u112 112),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7029,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R (R Z2590 u98 98) u116 116) u118 118),Z3758⟩,⟨⟨(R u91 Z550 91),Z6204,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1510,(R (R Z7221 u21 21) u85 85),Z1510,Z1510⟩,(R u121 Z2944 121),Z4072⟩,⟨⟨(R Z749 u16 16),Z6715,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u37 Z1885 37),(R (R Z7496 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3240,(R (R (R Z4744 u8 8) u72 72) u112 112)⟩,⟨⟨Z1026,(R (R Z6888 u21 21) u85 85),Z1026,Z1026⟩,⟨(R (R u108 Z2271 108) u112 112),Z7807,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3434,(R Z5321 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5443,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z6920,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,Z2345,Z3575⟩,⟨⟨Z298,(R Z5986 u94 94),Z298,Z298⟩,⟨(R u91 Z1381 91),Z7083,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2748 u85 85) u118 118),Z3840⟩,⟨⟨Z605,(R (R (R Z6414 u21 21) u85 85) u99 99),Z605,Z605⟩,⟨(R u27 Z1571 27),Z7271,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u57 (R u27 Z3014 27) 57),Z4208⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),Z6758,(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R u37 Z1970 37),(R (R (R Z7583 u21 21) u85 85) u94 94),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z3285 u56 56),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5545 u36 36) u50 50),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1195 u85 85),(R (R (R Z6962 u21 21) u85 85) u99 99),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2388,Z3641⟩,⟨⟨(R u1 Z417 1),(R (R Z6049 u21 21) u85 85),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1401 27),(R Z7140 u99 99),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2853 u103 103),Z3886⟩,⟨⟨Z671,Z6474,Z671,Z671⟩,⟨Z1628,(R Z7334 u99 99),Z1628,Z1628⟩,(R u121 Z3136 121),Z4484⟩,⟨⟨Z927,(R (R (R Z6807 u21 21) u85 85) u94 94),Z927,Z927⟩,⟨(R u121 Z2096 121),(R (R Z7626 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3316 u112 112),(R (R (R Z4886 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5737 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1238,(R Z7001 u99 99),Z1238,Z1238⟩,Z2438,Z3696⟩,⟨⟨Z507,Z6100,Z507,Z507⟩,⟨(R (R Z1495 u85 85) u94 94),Z7187,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u121 Z2930 121),(R (R (R Z4024 u8 8) u72 72) u112 112)⟩,⟨⟨(R u80 Z708 80),Z6607,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z7376,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,Z3187,(R (R Z4652 u50 50) u112 112)⟩,⟨⟨Z985,(R Z6851 u99 99),Z985,Z985⟩,⟨(R u108 Z2197 108),(R (R Z7704 u94 94) u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3373,Z5091⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5852 u112 112),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7041,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2594,Z3764⟩,⟨⟨(R u91 Z558 91),(R Z6250 u94 94),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1514,(R Z7229 u99 99),Z1514,Z1514⟩,(R u57 Z2949 57),(R Z4096 u112 112)⟩,⟨⟨(R u80 Z754 80),Z6723,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1892 101),Z7506,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z3257,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R Z1037 u116 116),Z6895,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2276,Z7842,Z2276,Z2276⟩,Z3443,(R Z5357 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21293 ok21293)
