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
private def s32773 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391803) (lf 8707863086577828479002) (lf 155655)) (node (lf 15235063971) (lf 12080021532) (lf 15235063971) (lf 15235063971)) (node (lf 70922862567473) (lf 98415418064904) (lf 70922862567473) (lf 70922862567473)) (node (lf 16711983273) (lf 7231817306008113594376) (lf 16711983273) (lf 16711983273))) (node (node (lf 900812294652502148) (lf 3260781) (lf 8191237171017337569328) (lf 900812294652502148)) (node (lf 101716705222793) (lf 136352327729216) (lf 101716705222793) (lf 101716705222793)) (node (lf 1486246157188972610) (lf 78073915924494) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2056437) (lf 693631313126834188) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 17047249022) (lf 5838675991) (lf 5838675991)) (node (lf 1080969475564863656) (lf 131948912312348) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1531287650685304852) (lf 10737836064) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980598973) (lf 6936696425724523053070) (lf 16980598973) (lf 16980598973))) (node (node (lf 33537050976269) (lf 1080962875944468532) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 1144050656337707128) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 129749620408371) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211535) (lf 8707655917696434176020) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3162439) (lf 7231970441589584003104) (lf 1335435)) (node (lf 125906229469349) (lf 117658348077086) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194305052832) (lf 1112473779751305228) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 876643) (lf 8707601867903835865096) (lf 876643) (lf 876643))) (node (node (lf 1216014782356905990) (lf 3539321) (lf 12617039932) (lf 1216014782356905990)) (node (lf 103915460010125) (lf 16912449632) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432133) (lf 1062930883168067604) (lf 14027432133) (lf 14027432133)) (node (lf 8121131061) (lf 7674584201973245181964) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143619751945) (lf 116557561364508) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916265447589) (lf 1144008873956327454) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 936838887815667748) (lf 52232641372183) (lf 52232641372183)) (node (lf 70927023841377) (lf 8707655914397899292686) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 86441664369572614550765582) (lf 1080971125838446656) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33539064504349) (lf 9150620984139798331438) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450596896) (lf 114361222824016) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195163) (lf 8191291198819703324692) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 8707863089876363362336) (lf 7231862348606289805445)) (node (lf 11342766243) (lf 12081004596) (lf 11342766243) (lf 11342766243)) (node (lf 8412670172896167502018) (lf 9395658764) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104396091597) (lf 882780302345797640) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10403094675) (lf 13087522846) (lf 122058944790596) (lf 10403094675)) (node (lf 11142112670088899641358) (lf 783709904489005080) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989263) (lf 846775146571595802) (lf 6375989263) (lf 6375989263)) (node (lf 974935) (lf 999876089399001100) (lf 974935) (lf 974935))) (node (node (lf 101715094446217) (lf 107213658783784) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515699) (lf 9297996775047603634216) (lf 1515699) (lf 1515699)) (node (lf 136353804878024) (lf 98418102419504) (lf 136353804878024) (lf 136353804878024)) (node (lf 70926620958785) (lf 8707800029585975410702) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8191075032088930599054) (lf 126453166162016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472877) (lf 9371981922920320254016) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134604257418382426148) (lf 5239505895649074839560) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260709) (lf 6493992588950267789338) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1062939679261245476) (lf 1122313)) (node (lf 10920724719606218145828) (lf 131953073193006) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1477220814650114056) (lf 1112485874513608718) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175177905) (lf 6936615359831718608908) (lf 16175177905) (lf 16175177905))) (node (node (lf 10182981046451145187346) (lf 14228676692) (lf 122059750096976) (lf 10182981046451145187346)) (node (lf 1369155863667154990) (lf 116559775957020) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1080978823360118984) (lf 135800021843994) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8255266875) (lf 7231790287708884205582) (lf 8255266875) (lf 8255266875))) (node (node (lf 10404369013426366930962) (lf 131954482970736) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3825639449) (lf 954868685662224448) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 135802839941188) (lf 16846151899) (lf 16846151899)) (node (lf 3424519) (lf 6051252713483388846100) (lf 3424519) (lf 3424519))) (node (node (lf 10625756967207516225560) (lf 1144046256076603504) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 135800021213210) (lf 12953575611) (lf 12953575611)) (node (lf 134705543946405) (lf 7674485120582419595272) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178801) (lf 103364428267546) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3277117) (lf 1062934183045595162) (lf 548899)) (node (lf 55528088969251) (lf 14227767324) (lf 55528088969251) (lf 55528088969251)) (node (lf 96718788228421268288241696) (lf 999897532694511624) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16174882985) (lf 8707556831907562078216) (lf 16174882985) (lf 16174882985))) (node (node (lf 1155085) (lf 3441009) (lf 1062946276331012144) (lf 1155085)) (node (lf 6789194545579406164104) (lf 125357748158536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925325) (lf 1112477078823108628) (lf 1925325) (lf 1925325)) (node (lf 2056439) (lf 6051252709085342334988) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 864774700667502616) (lf 10268893331) (lf 10268893331)) (node (lf 417827) (lf 1117018059967332380) (lf 417827) (lf 417827)) (node (lf 14295916693) (lf 87969520574496) (lf 14295916693) (lf 14295916693)) (node (lf 16980484285) (lf 8707583856803861233678) (lf 16980484285) (lf 16980484285))) (node (node (lf 52229017165851) (lf 1144021519816441908) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228341787) (lf 9297969756748374245422) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424664121374) (lf 573491) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 8191201126827155750932) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3408201) (lf 8191237162221244547104) (lf 1597603)) (node (lf 6641602578041397330052) (lf 138549069316126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 738667308125552652) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 792708305905909768) (lf 1941613) (lf 1941613))) (node (node (lf 113811198828687) (lf 3391869) (lf 129754989428796) (lf 113811198828687)) (node (lf 846773498580074636) (lf 136355548954736) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679557) (lf 9932529684) (lf 1679557) (lf 1679557)) (node (lf 7852564533) (lf 738667313292935180) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330320810210796666888) (lf 131950724382748) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 6936804533563976614036) (lf 1144008874627416104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967038103) (lf 1062947929356861476) (lf 14967038103) (lf 14967038103)) (node (lf 70927023808577) (lf 103363622961166) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 105014166282395) (lf 1135014321366990912) (lf 105014166282395) (lf 105014166282395)) (node (lf 11658630518499585720348) (lf 9150449850652492824628) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15504023779) (lf 14899634270) (lf 15504023779) (lf 15504023779)) (node (lf 3440925) (lf 8707863083279293595668) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3490133) (lf 10738466848) (lf 1543626759)) (node (lf 15503515811) (lf 14228488276) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172895966150788) (lf 76974404296716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298240007368016167084) (lf 74775381196808) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161240211) (lf 1597612) (lf 13154385988) (lf 14161240211)) (node (lf 104465417232550) (lf 963857187447488540) (lf 104465417232550) (lf 104465417232550)) (node (lf 122059751022734) (lf 936833390257528858) (lf 122059751022734) (lf 122059751022734)) (node (lf 2023639) (lf 8707800028486463782924) (lf 2023639) (lf 2023639))) (node (node (lf 12416458905) (lf 1144021519011135528) (lf 12416458905) (lf 12416458905)) (node (lf 2023609) (lf 9371810772940340330536) (lf 2023609) (lf 2023609)) (node (lf 136353670561944) (lf 12013928496) (lf 136353670561944) (lf 136353670561944)) (node (lf 3195139) (lf 129751902421006) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 136352529055840) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1135012671898730676) (lf 9298276011418640646208) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15906676963) (lf 630578719320277000) (lf 15906676963) (lf 15906676963)) (node (lf 3408169) (lf 8191093043734633545754) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1188972293469052934) (lf 3391845) (lf 8707800041680603316260) (lf 1188972293469052934)) (node (lf 97318121824421) (lf 131953475846196) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646789) (lf 78070023610382) (lf 1646789) (lf 1646789)) (node (lf 974965) (lf 8707502790911056789516) (lf 974965) (lf 974965))) (node (node (lf 99516071190675) (lf 1597536) (lf 13959692368) (lf 99516071190675)) (node (lf 132503030849709) (lf 139649520484380) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 792721503333777440) (lf 5839167571) (lf 5839167571)) (node (lf 16980598971) (lf 81373390077966) (lf 16980598971) (lf 16980598971))) (node (node (lf 981886983952621706) (lf 139649520590974) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8120705081) (lf 109962706288712) (lf 8120705081) (lf 8120705081)) (node (lf 138553096569036) (lf 1112511166905303108) (lf 138553096569036) (lf 138553096569036)) (node (lf 3211529) (lf 7674566191972782178324) (lf 3211529) (lf 3211529))) (node (node (lf 10805821592) (lf 1144050657881211000) (lf 10805821592) (lf 10805821592)) (node (lf 12819325103) (lf 806221308240166920) (lf 12819325103) (lf 12819325103)) (node (lf 13208400238163494748198) (lf 639585922467348488) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375413) (lf 8707745992987516633114) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 8707601881097975398432) (lf 1204357)) (node (lf 1315106070263537698) (lf 16107044892) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 106115691323553) (lf 9127780360) (lf 106115691323553) (lf 106115691323553)) (node (lf 1080990369708572840) (lf 720650711867850760) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 17985404941) (lf 3506547) (lf 122057602613296) (lf 17985404941)) (node (lf 163834346553378) (lf 14362083414) (lf 163834346553378) (lf 163834346553378)) (node (lf 1925327) (lf 806241100255068180) (lf 1925327) (lf 1925327)) (node (lf 2056371) (lf 720652910891106316) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 1080971123154092056) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 1144050653250650140) (lf 1466531) (lf 1466531)) (node (lf 2007253) (lf 792723697793630244) (lf 2007253) (lf 2007253)) (node (lf 115457138711704186634616894) (lf 6936714440123032567822) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 17044242358287) (lf 1080966174479351866) (lf 17044242358287) (lf 17044242358287)) (node (lf 855787295844221082) (lf 7379562416274619760686) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144036915530023070) (lf 12013535302) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277077) (lf 8707745989688981749780) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 936836688792567840) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 98967321215016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 846775145632071692) (lf 1614019) (lf 1614019)) (node (lf 1639371844329750628) (lf 7231970428395444469768) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 927837191354310794) (lf 3383707) (lf 1062957271447289924) (lf 927837191354310794)) (node (lf 1062952877763625100) (lf 900803493189877784) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679501) (lf 806232304564568090) (lf 1679501) (lf 1679501)) (node (lf 16980549845) (lf 846753700457709580) (lf 16980549845) (lf 16980549845))) (node (node (lf 88520954929301) (lf 86870747512862) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857884217955877012) (lf 9150368779262130241576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150809) (lf 98417297588260) (lf 14430150809) (lf 14430150809)) (node (lf 70926889590897) (lf 107761669537806) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 122606352326799) (lf 1117002671837872200) (lf 122606352326799) (lf 122606352326799)) (node (lf 11658900734477227950108) (lf 9298239976024551850036) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 59930162520133) (lf 15839158380) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178785) (lf 9933160468) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4765048839) (lf 3473751) (lf 96768029491236) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 16107536496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 666610813599121422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007367613317292) (lf 936823497874341896) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46730922074131) (lf 13087703092) (lf 114357799878726) (lf 46730922074131)) (node (lf 104465350049934) (lf 94569274605596) (lf 104465350049934) (lf 104465350049934)) (node (lf 62128917192777) (lf 999897533902471194) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693419988264583224) (lf 122055186694156) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 32437673631771) (lf 102266125246522) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 864786797510000686) (lf 1564839) (lf 1564839)) (node (lf 6107586587) (lf 882808893070671932) (lf 6107586587) (lf 6107586587)) (node (lf 3293443) (lf 6051225691885624573972) (lf 3293443) (lf 3293443))) (node (node (lf 53328528793625) (lf 1144039662764933220) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 963880277863219272) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 5460875831733246869512) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522857) (lf 792718201510559770) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92919001325703) (lf 3408231) (lf 122056797306916) (lf 92919001325703)) (node (lf 11879653543) (lf 12483035194) (lf 11879653543) (lf 11879653543)) (node (lf 14027399305) (lf 936847138313863182) (lf 14027399305) (lf 14027399305)) (node (lf 974931) (lf 6936642381429482881036) (lf 974931) (lf 974931))) (node (node (lf 954846693886673028) (lf 15436636262) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106114751766697) (lf 98962489376796) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107586579) (lf 882803943993278496) (lf 6107586579) (lf 6107586579)) (node (lf 9372081034554964132026) (lf 7231817309306648477710) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18143888236557) (lf 1080971124630487086) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 1144024268058640456) (lf 12953526453) (lf 12953526453)) (node (lf 138553096569036) (lf 13154803780) (lf 138553096569036) (lf 138553096569036)) (node (lf 3326217) (lf 7231862348601457147924) (lf 3326217) (lf 3326217))) (node (node (lf 12886220952) (lf 11543969816) (lf 12886220952) (lf 12886220952)) (node (lf 17114325167) (lf 806225706286743560) (lf 17114325167) (lf 17114325167)) (node (lf 16175128777) (lf 7231790284410349322248) (lf 16175128777) (lf 16175128777)) (node (lf 3359031) (lf 999883785980395546) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 792721500045443104) (lf 1204359)) (node (lf 99517413499043) (lf 11544018974) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115288670369) (lf 1112467182681440268) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925227) (lf 720650715760164872) (lf 1925227) (lf 1925227))) (node (node (lf 112161729912970) (lf 3424633) (lf 107764756545596) (lf 112161729912970)) (node (lf 130304007577765) (lf 15301640288) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925339) (lf 98416223371284) (lf 1925339) (lf 1925339)) (node (lf 2007157) (lf 87970325725196) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 11543863324) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 900814494077878302) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295802005) (lf 882803944261713956) (lf 14295802005) (lf 14295802005)) (node (lf 1148555360443547838) (lf 8707601871202370748430) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 52228882882575) (lf 107215269396544) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548349) (lf 900815589428756526) (lf 1548349) (lf 1548349)) (node (lf 70925010329633) (lf 13959299123) (lf 70925010329633) (lf 70925010329633)) (node (lf 3473689) (lf 999880487445512212) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 87969520730144) (lf 13221601413)) (node (lf 6912548903) (lf 117659019165736) (lf 6912548903) (lf 6912548903)) (node (lf 55531042054213) (lf 936847138179645452) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104396091627) (lf 882780298453483528) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570207763) (lf 10201686040) (lf 8707800059272789360708) (lf 5570207763)) (node (lf 26941189316623) (lf 864785696656195608) (lf 26941189316623) (lf 26941189316623)) (node (lf 6376005711) (lf 806234503587856410) (lf 6376005711) (lf 6376005711)) (node (lf 16443416757) (lf 8707745985290935238668) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805780631) (lf 878297596123529256) (lf 10805780631) (lf 10805780631)) (node (lf 417831) (lf 7084360464600666636328) (lf 417831) (lf 417831)) (node (lf 16711852233) (lf 846775148047990832) (lf 16711852233) (lf 16711852233)) (node (lf 70926889525313) (lf 1062927584633339918) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 122606218076303) (lf 117657073090646) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472891) (lf 900825485033406528) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328745918501) (lf 1048627) (lf 64328745918501) (lf 64328745918501)) (node (lf 3326241) (lf 7674566195271317061658) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 8707745998485074772004) (lf 11208302727)) (node (lf 31339370061861) (lf 98967723868206) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120453701) (lf 806232303759261710) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722499121) (lf 1062924287440945160) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46731190542357) (lf 13087801408) (lf 15838576710) (lf 46731190542357)) (node (lf 62126769446959) (lf 98967589650460) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756686) (lf 12013748250) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056315) (lf 9396289548) (lf 2056315) (lf 2056315))) (node (node (lf 50031738707987) (lf 13087637600) (lf 50031738707987) (lf 50031738707987)) (node (lf 2023591) (lf 98967590010932) (lf 2023591) (lf 2023591)) (node (lf 1794259) (lf 1062952878165819452) (lf 1794259) (lf 1794259)) (node (lf 3514795) (lf 7674539170375017906196) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293657) (lf 1117024658312331376) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341807) (lf 9372063014101892137072) (lf 4228341807) (lf 4228341807)) (node (lf 16443547845) (lf 6493893499862860808200) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 792718205402873882) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900803497552822404) (lf 3539303) (lf 7231970450385677025328) (lf 900803497552822404)) (node (lf 11879653541) (lf 109964048269376) (lf 11879653541) (lf 11879653541)) (node (lf 745551) (lf 9529876494) (lf 745551) (lf 745551)) (node (lf 811059) (lf 81373255860236) (lf 811059) (lf 811059))) (node (node (lf 954862087250813060) (lf 16644595832) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8855301943827497320616) (lf 117654187327516) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1744981) (lf 936847139521822752) (lf 1744981) (lf 1744981)) (node (lf 14020102025499227619436) (lf 84671925010446) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 33537051025421) (lf 864790093830291508) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526441) (lf 139649520484448) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034719) (lf 135802840416324) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260685) (lf 90169885884436) (lf 3260685) (lf 3260685))) (node (node (lf 6644080675) (lf 10603446300) (lf 6644080675) (lf 6644080675)) (node (lf 35738356260913) (lf 806234502379896840) (lf 35738356260913) (lf 35738356260913)) (node (lf 16712081637) (lf 5903651732698609958920) (lf 16712081637) (lf 16712081637)) (node (lf 3506487) (lf 8191291202118238208026) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 286727) (lf 3440955) (lf 122056126218266) (lf 286727)) (node (lf 1017911383462019235) (lf 12482723868) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 70922862567457) (lf 135798813409288) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369576617) (lf 693629114103578632) (lf 15369576617) (lf 15369576617))) (node (node (lf 1155211) (lf 3309933) (lf 8707746005082144538672) (lf 1155211)) (node (lf 12416589993) (lf 138551351017536) (lf 12416589993) (lf 12416589993)) (node (lf 1695949) (lf 98415821193230) (lf 1695949) (lf 1695949)) (node (lf 2007267) (lf 7674539165976971395084) (lf 2007267) (lf 2007267))) (node (node (lf 2080563219) (lf 94568201674776) (lf 2080563219) (lf 2080563219)) (node (lf 1466419) (lf 136347495694364) (lf 1466419) (lf 1466419)) (node (lf 1531287650685190164) (lf 12013797408) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980549869) (lf 720654010402734094) (lf 16980549869) (lf 16980549869))) (node (node (lf 10478020867438799962132) (lf 1080971125033140276) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638710399003) (lf 6862999539014284247086) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364418591) (lf 129754385449030) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244303) (lf 96766955749396) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3211591) (lf 846764695573987360) (lf 1597579)) (node (lf 125905424130181) (lf 10603986974) (lf 125905424130181) (lf 125905424130181)) (node (lf 869299194036617376) (lf 720652909616037900) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1007723) (lf 90169080578056) (lf 1007723) (lf 1007723))) (node (node (lf 1216014783430647814) (lf 3187075) (lf 103362683519036) (lf 1216014783430647814)) (node (lf 130304812884133) (lf 17046683744) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712333) (lf 1062947928283119636) (lf 1712333) (lf 1712333)) (node (lf 8389566565) (lf 8191093036038052151308) (lf 8389566565) (lf 8389566565))) (node (node (lf 31338296188949) (lf 116561319460892) (lf 31338296188949) (lf 31338296188949)) (node (lf 101716973625493) (lf 6862999530218191224862) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 936847139790258212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70927023841345) (lf 96766553096206) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 86441664369572064459407374) (lf 1116998270033264704) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570860085) (lf 9298194936729743179822) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337444088807456) (lf 135803645722704) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 3244315) (lf 8707800032884510294036) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3375445) (lf 122056528871456) (lf 1105927)) (node (lf 11745435815) (lf 12483657786) (lf 11745435815) (lf 11745435815)) (node (lf 7822338331541218279556) (lf 12013633548) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104396091565) (lf 999873890375745544) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161191059) (lf 11275427880) (lf 999906878006476868) (lf 14161191059)) (node (lf 97318524477583) (lf 9371729699350954491928) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966989007) (lf 882803943590625306) (lf 14966989007) (lf 14966989007)) (node (lf 2040055) (lf 1062926485121712140) (lf 2040055) (lf 2040055))) (node (node (lf 10268876937) (lf 1080971124227833896) (lf 10268876937) (lf 10268876937)) (node (lf 1564857) (lf 864783493874843688) (lf 1564857) (lf 1564857)) (node (lf 117661972889752) (lf 135801497763888) (lf 117661972889752) (lf 117661972889752)) (node (lf 70926084087873) (lf 114358739402766) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8191210140627843104918) (lf 131950724382816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971885) (lf 9150666030031676768320) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134568224772871192612) (lf 5903588682303826657288) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3309861) (lf 7231862351899992031258) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666164743) (lf 3514795) (lf 11006427172) (lf 22541666164743)) (node (lf 10920688686960707141640) (lf 102266661453876) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1477224663142154248) (lf 846754799298174990) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 132507057660081) (lf 7231763265011608305676) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981059645284720658) (lf 14362435670) (lf 999913475076243536) (lf 10182981059645284720658)) (node (lf 1369155863667154984) (lf 11543511068) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 131955422773452) (lf 738678303241830432) (lf 131955422773452) (lf 131955422773452)) (node (lf 17114833147) (lf 666610814874189838) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404369013426501148690) (lf 136350985707640) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120639541) (lf 1080969475228827712) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 936856486645727300) (lf 14967070875) (lf 14967070875)) (node (lf 3457287) (lf 6936696429023057936404) (lf 3457287) (lf 3457287))) (node (node (lf 10625756967207516209176) (lf 1144046259834699888) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 135802302988339) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 8190993954647226564616) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211569) (lf 882790194058133530) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1161964990027153414) (lf 3309885) (lf 10335813658) (lf 1161964990027153414)) (node (lf 55528894308389) (lf 786460) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268019740704) (lf 1062947927477813256) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16711753897) (lf 84671522357256) (lf 16711753897) (lf 16711753897))) (node (node (lf 17985404941) (lf 3482023) (lf 11811733552) (lf 17985404941)) (node (lf 163831125229602) (lf 131954818023496) (lf 163831125229602) (lf 163831125229602)) (node (lf 1679499) (lf 738671706172063764) (lf 1679499) (lf 1679499)) (node (lf 2023651) (lf 6493974566855176880140) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 900803497686532120) (lf 10671562903) (lf 10671562903)) (node (lf 417811) (lf 1135039055815114780) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 98417029152800) (lf 14295916741) (lf 14295916741)) (node (lf 1139548161054703804) (lf 87970459942926) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 18144022421519) (lf 864793392365174842) (lf 18144022421519) (lf 18144022421519)) (node (lf 8254873627) (lf 7084387489496965791790) (lf 8254873627) (lf 8254873627)) (node (lf 1144036915530088654) (lf 1466438) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3178773) (lf 882786895523250196) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 8707745996286051516448) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 139648580960286) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 806234502648332300) (lf 581699) (lf 581699)) (node (lf 62129722712165) (lf 7674638242969750470664) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 783713206178758790) (lf 3416479) (lf 12617515068) (lf 783713206178758790)) (node (lf 1062952877965025444) (lf 138554572243056) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15906480325) (lf 12013699092) (lf 15906480325) (lf 15906480325)) (node (lf 16980582645) (lf 792710504929165324) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428900450345598996) (lf 136348770959388) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9002857885867424759972) (lf 6641611585233067819048) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 11006271524) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70927023743073) (lf 882783596988366862) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 122606352326811) (lf 1144019867797536832) (lf 122606352326811) (lf 122606352326811)) (node (lf 11658900736126696767540) (lf 9371810779537410097204) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15504007331) (lf 16577708126) (lf 15504007331) (lf 15504007331)) (node (lf 3408159) (lf 122055723565076) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 7231916400593078714404) (lf 2617368583)) (node (lf 11745419399) (lf 14362706006) (lf 11745419399) (lf 11745419399)) (node (lf 43435608825863) (lf 98415686975500) (lf 43435608825863) (lf 43435608825863)) (node (lf 8855504637150434525356) (lf 8191291192222633558024) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 11678081070) (lf 999913472794427462) (lf 7748434236364146507923)) (node (lf 96768768655502) (lf 86867861291036) (lf 96768768655502) (lf 96768768655502)) (node (lf 1712209) (lf 936847139119169562) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 114358605185036) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 107214062059566) (lf 12416393353) (lf 12416393353)) (node (lf 1564851) (lf 900812290893873192) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 11812134960) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 1062927585975828494) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 138551552344160) (lf 1318945) (lf 1318945)) (node (lf 1135012671898730668) (lf 9372062987713613070400) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15369789637) (lf 7674476113383164837896) (lf 15369789637) (lf 15369789637)) (node (lf 3424553) (lf 8707601877799440515098) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1188989885655097350) (lf 3457381) (lf 114360215797796) (lf 1188989885655097350)) (node (lf 92919941079177) (lf 138550545711156) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495625) (lf 98415820718094) (lf 13490495625) (lf 13490495625)) (node (lf 958563) (lf 78074720927756) (lf 958563) (lf 958563))) (node (node (lf 99516071190661) (lf 15301959780) (lf 129757271130206) (lf 99516071190661)) (node (lf 106114751783081) (lf 864786790262095900) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107603027) (lf 846764694902824992) (lf 6107603027) (lf 6107603027)) (node (lf 17114816747) (lf 666610818766503950) (lf 17114816747) (lf 17114816747))) (node (node (lf 981886983751221386) (lf 139651064365182) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 3825541145) (lf 1026930677746794568) (lf 3825541145) (lf 3825541145)) (node (lf 14631469260) (lf 1062957276212330564) (lf 14631469260) (lf 14631469260)) (node (lf 3227913) (lf 8707583860102396117012) (lf 3227913) (lf 3227913))) (node (node (lf 105563922088088) (lf 1144052856904466556) (lf 105563922088088) (lf 105563922088088)) (node (lf 12819325087) (lf 639585917299965960) (lf 12819325087) (lf 12819325087)) (node (lf 15504007335) (lf 5682263782215928414216) (lf 15504007335) (lf 15504007335)) (node (lf 3391797) (lf 107762474844186) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 90170691190816) (lf 1335429)) (node (lf 1315106070263562277) (lf 16643981340) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 106115557171377) (lf 16577003528) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117019166727536808) (lf 7674566185375712411656) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 94567463469188) (lf 3252619) (lf 129754184122416) (lf 94567463469188)) (node (lf 1342130966965370914) (lf 136353804124246) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695883) (lf 846758097833058324) (lf 1695883) (lf 1695883)) (node (lf 1859763) (lf 7674566187574735667212) (lf 1859763) (lf 1859763))) (node (node (lf 10671546503) (lf 1143997877564981272) (lf 10671546503) (lf 10671546503)) (node (lf 1466515) (lf 1144052852273938460) (lf 1466515) (lf 1466515)) (node (lf 1745045) (lf 806241101328810020) (lf 1745045) (lf 1745045)) (node (lf 14093884496544902398014) (lf 7231862345302922264590) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 34636696870927) (lf 1116994971498381370) (lf 34636696870927) (lf 34636696870927)) (node (lf 1126004373065261234) (lf 864786792409727022) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144036915261587614) (lf 16576938054) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3375385) (lf 107762072190996) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 999887084515278880) (lf 13221568645)) (node (lf 8412526040113757855876) (lf 102265856147496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1728707) (lf 882803942651101196) (lf 1728707) (lf 1728707)) (node (lf 1639378441600868458) (lf 846751501434454024) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7600842271574514024582) (lf 3441023) (lf 13153910852) (lf 7600842271574514024582)) (node (lf 8707709976289488437388) (lf 774706007527112728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480269) (lf 720660610760835098) (lf 15906480269) (lf 15906480269)) (node (lf 16980549813) (lf 103363488743436) (lf 16980549813) (lf 16980549813))) (node (node (lf 84122774184073) (lf 1116979578335592478) (lf 84122774184073) (lf 84122774184073)) (node (lf 466995) (lf 9297942731852075089960) (lf 466995) (lf 466995)) (node (lf 16711868617) (lf 90168544387108) (lf 16711868617) (lf 16711868617)) (node (lf 70926889590881) (lf 882783600880680974) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 122608365609119) (lf 1135017070347386952) (lf 122608365609119) (lf 122608365609119)) (node (lf 11658900736126696718364) (lf 864793389479493690) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 59930162520101) (lf 16577822828) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211553) (lf 6936696432321592819738) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79187223900077411688054791) (lf 3490135) (lf 7231970443788607258660) (lf 79187223900077411688054791)) (node (lf 1384489) (lf 16644407416) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 806225706689396750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 8707863076682223829000) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509587) (lf 13087752250) (lf 1062971565098647622) (lf 46731190509587)) (node (lf 1450033) (lf 783718697226534940) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771784) (lf 1112511164086730778) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1693423836756623416) (lf 999876091680899084) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 50031738724379) (lf 105564660129856) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564823) (lf 837768498280611892) (lf 1564823) (lf 1564823)) (node (lf 8255135771) (lf 1112496872717058108) (lf 8255135771) (lf 8255135771)) (node (lf 3318163) (lf 6936669407425293664276) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293663) (lf 1117019164512288870) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592315) (lf 1026930672914923592) (lf 4362592315) (lf 4362592315)) (node (lf 16443613413) (lf 5682236760618164142088) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 7674638252865355120666) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110511187370119) (lf 3424615) (lf 999889285820432420) (lf 110511187370119)) (node (lf 11342766217) (lf 131953878499386) (lf 11342766217) (lf 11342766217)) (node (lf 14027399305) (lf 1112503466699915278) (lf 14027399305) (lf 14027399305)) (node (lf 1007699) (lf 7231790286609372577804) (lf 1007699) (lf 1007699))) (node (node (lf 954862087250813074) (lf 16107266160) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 132504104607917) (lf 105559559241756) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150867) (lf 1112496870838009888) (lf 14430150867) (lf 14430150867)) (node (lf 2072701) (lf 693632412638461966) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477275) (lf 1116999921649516590) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622761) (lf 117659287683158) (lf 12416622761) (lf 12416622761)) (node (lf 16913170636) (lf 13154312260) (lf 16913170636) (lf 16913170636)) (node (lf 3178765) (lf 7674584206371291693076) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 102264782405656) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 806229004821676040) (lf 17114325151) (lf 17114325151)) (node (lf 16175128745) (lf 7674512142180183867400) (lf 16175128745) (lf 16175128745)) (node (lf 3408183) (lf 1062934181703106586) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 7674638256163890004000) (lf 1335431)) (node (lf 125906229436579) (lf 95668115193886) (lf 125906229436579) (lf 125906229436579)) (node (lf 7121298999747529801888) (lf 806225706555179020) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315742819) (lf 7231862342004387381256) (lf 7315742819) (lf 7315742819))) (node (node (lf 918828891447050372) (lf 3449251) (lf 936852081955356732) (lf 918828891447050372)) (node (lf 103915728511117) (lf 15435874400) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794187) (lf 936830091722645524) (lf 1794187) (lf 1794187)) (node (lf 8389599349) (lf 720652914783420428) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143619768341) (lf 95666840125468) (lf 18143619768341) (lf 18143619768341)) (node (lf 93091568025198314593337380) (lf 963864888861179934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416725) (lf 1112496871106445348) (lf 16443416725) (lf 16443416725)) (node (lf 140204243140798) (lf 90169483231246) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 52231030431759) (lf 1026927930309902400) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738222026805) (lf 8855337970971087274030) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010214945) (lf 13960110160) (lf 70925010214945) (lf 70925010214945)) (node (lf 3490073) (lf 1062930883168223252) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 8707800039481580060704) (lf 11074183301)) (node (lf 3154436131) (lf 11275075624) (lf 3154436131) (lf 3154436131)) (node (lf 1459212463588810818) (lf 1112503466565697548) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 139104127639725) (lf 8191237149027105013768) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1812127763) (lf 13087473688) (lf 114362363281476) (lf 1812127763)) (node (lf 34637904994319) (lf 900814493675225112) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465167) (lf 792718200235491354) (lf 5436465167) (lf 5436465167)) (node (lf 991351) (lf 107761535320076) (lf 991351) (lf 991351))) (node (node (lf 10268893321) (lf 864783496760524840) (lf 10268893321) (lf 10268893321)) (node (lf 417815) (lf 7379508369780556333096) (lf 417815) (lf 417815)) (node (lf 14295834777) (lf 882803945067020336) (lf 14295834777) (lf 14295834777)) (node (lf 70926889394241) (lf 9530032142) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606218043535) (lf 1080981567642140758) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021037) (lf 8412670166292385923136) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162274341) (lf 1466496) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178789) (lf 8191075029336124031002) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3162463) (lf 107763145932836) (lf 10134610055)) (node (lf 26940786647049) (lf 102266258800686) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 738668407637180430) (lf 40136939708425) (lf 40136939708425)) (node (lf 70926083956785) (lf 9127854088) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 46732801155093) (lf 13422911560) (lf 129750962896966) (lf 46732801155093)) (node (lf 62126769446953) (lf 102266124582940) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271053890756680) (lf 16577151002) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8389615707) (lf 5903624714399380570126) (lf 8389615707) (lf 8389615707))) (node (node (lf 10404224882845128286226) (lf 125355869429860) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9076653869361316282518) (lf 1080962878159061044) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 2056411) (lf 12616958003) (lf 2056411) (lf 2056411)) (node (lf 3547567) (lf 8707556838504631844884) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796184) (lf 1117024662070427760) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228341791) (lf 9372081028500401651824) (lf 4228341791) (lf 4228341791)) (node (lf 15369543845) (lf 6936615357632695353352) (lf 15369543845) (lf 15369543845)) (node (lf 3326251) (lf 7231970438291049119770) (lf 3326251) (lf 3326251)))) (node (node (node (lf 900812293645844612) (lf 3178861) (lf 103365904662576) (lf 900812293645844612)) (node (lf 101716168319113) (lf 12885688384) (lf 101716168319113) (lf 101716168319113)) (node (lf 876623) (lf 12013649934) (lf 876623) (lf 876623)) (node (lf 679987) (lf 6051225687487578062860) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 16912572540) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328744) (lf 1080981565829988380) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 46734814781461) (lf 1062937480237834272) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025499227619388) (lf 693632416530776078) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 18143888187405) (lf 878307492533633076) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 1144040760733057126) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 114361222430790) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 7231916391796985692180) (lf 3293453) (lf 3293453))) (node (node (lf 319523) (lf 11274616860) (lf 319523) (lf 319523)) (node (lf 35738222010417) (lf 846775145363636232) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175112393) (lf 6051225685288554807304) (lf 16175112393) (lf 16175112393)) (node (lf 3522871) (lf 8707800036183045177370) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286739) (lf 3178813) (lf 999883788262293530) (lf 286739)) (node (lf 1351717) (lf 12885426204) (lf 1351717) (lf 1351717)) (node (lf 70922862469153) (lf 936847137911209992) (lf 70922862469153) (lf 70922862469153)) (node (lf 16712081609) (lf 7674539163777948139528) (lf 16712081609) (lf 16712081609))) (node (node (lf 1171595) (lf 3342701) (lf 107763951239216) (lf 1171595)) (node (lf 11879653513) (lf 139650862661696) (lf 11879653513) (lf 11879653513)) (node (lf 1679555) (lf 1112473780288176148) (lf 1679555) (lf 1679555)) (node (lf 2007251) (lf 8191048000041778364428) (lf 2007251) (lf 2007251))) (node (node (lf 5838659603) (lf 783709907374686232) (lf 5838659603) (lf 5838659603)) (node (lf 434227) (lf 138546787385372) (lf 434227) (lf 434227)) (node (lf 1745107) (lf 10738393120) (lf 1745107) (lf 1745107)) (node (lf 139104664527037) (lf 7674566188674247294990) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302559) (lf 1116991672963498036) (lf 1302559) (lf 1302559)) (node (lf 4094124059) (lf 7084360467899201519662) (lf 4094124059) (lf 4094124059)) (node (lf 69825364353055) (lf 129750358917190) (lf 69825364353055) (lf 69825364353055)) (node (lf 3260687) (lf 7231970434992514236436) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3227975) (lf 8191201133424225517600) (lf 1335443)) (node (lf 125906229502117) (lf 131951999451166) (lf 125906229502117) (lf 125906229502117)) (node (lf 869298094524989600) (lf 720652914179440652) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15906726115) (lf 738665114269679624) (lf 15906726115) (lf 15906726115))) (node (node (lf 1216014783430770703) (lf 3219847) (lf 114361826410556) (lf 1216014783430770703)) (node (lf 130303739076749) (lf 131956697071716) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513101) (lf 1062930883906732052) (lf 15906513101) (lf 15906513101)) (node (lf 8389566517) (lf 8707601870102859120652) (lf 8389566517) (lf 8389566517))) (node (node (lf 31337759285257) (lf 9328918556) (lf 31337759285257) (lf 31337759285257)) (node (lf 103915996881045) (lf 864777996316704798) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 999889283538378788) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70927023808625) (lf 846754799969337358) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 88521357615255) (lf 1116999922857476160) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977629) (lf 9298276001523035996206) (lf 35738221977629) (lf 35738221977629)) (node (lf 6913040483) (lf 1062971569863491678) (lf 6913040483) (lf 6913040483)) (node (lf 3277083) (lf 114359142055956) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 129753110380576) (lf 1006706695)) (node (lf 11342766215) (lf 12886310976) (lf 11342766215) (lf 11342766215)) (node (lf 8412634141899923931268) (lf 9396215820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127590573) (lf 1062924286098456584) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403111059) (lf 13087604776) (lf 129755526299716) (lf 10403111059)) (node (lf 105015240155279) (lf 900803494800850968) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448463) (lf 98416626024474) (lf 14027448463) (lf 14027448463)) (node (lf 2089207) (lf 9395814412) (lf 2089207) (lf 2089207))) (node (node (lf 101715631349897) (lf 1116999921246863400) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515687) (lf 9150449844055423057960) (lf 1515687) (lf 1515687)) (node (lf 136353804877976) (lf 936845484885434416) (lf 136353804877976) (lf 136353804877976)) (node (lf 116061638510497148122693696) (lf 936826796409225230) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 8191210140627843104910) (lf 131954482479200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 864795044787683500) (lf 9298239982621621616704) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 13134604253569890156580) (lf 6051162634893771505672) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3326245) (lf 738675005982015514) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852209159) (lf 3539297) (lf 90168543985700) (lf 40133852209159)) (node (lf 10920724715757726105608) (lf 105565196386356) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027399365) (lf 846775145766289422) (lf 14027399365) (lf 14027399365)) (node (lf 16174948529) (lf 639588117598289932) (lf 16174948529) (lf 16174948529))) (node (node (lf 10182981059645553156114) (lf 14362894422) (lf 129756331606096) (lf 10182981059645553156114)) (node (lf 97318524526761) (lf 131952938975260) (lf 97318524526761) (lf 97318524526761)) (node (lf 131955422773448) (lf 806234503990509600) (lf 131955422773448) (lf 131955422773448)) (node (lf 16980599019) (lf 7674512145478718750734) (lf 16980599019) (lf 16980599019))) (node (node (lf 837756402512576650) (lf 136352529481848) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543145) (lf 1144019870012129344) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 1112503470323793988) (lf 16846119067) (lf 16846119067)) (node (lf 3490055) (lf 7231844334202947633172) (lf 3490055) (lf 3490055))) (node (node (lf 106113677910169) (lf 1135043458626453624) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575583) (lf 12013461574) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 8707502788712033533960) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 7674728324857902694426) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3326269) (lf 7231862355198526914592) (lf 1106053)) (node (lf 1315079681179164706) (lf 15301640220) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 106115691421873) (lf 9127223304) (lf 106115691421873) (lf 106115691421873)) (node (lf 1117024664420122824) (lf 693629117995892744) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 2195469) (lf 3391859) (lf 114361021104176) (lf 2195469)) (node (lf 163834346455074) (lf 139651399532616) (lf 163834346455074) (lf 163834346455074)) (node (lf 1695939) (lf 806234503185203220) (lf 1695939) (lf 1695939)) (node (lf 2056419) (lf 6936696424625011425292) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 83572212629528) (lf 14429659287) (lf 14429659287)) (node (lf 1482931) (lf 1144046255204073500) (lf 1482931) (lf 1482931)) (node (lf 14295916693) (lf 87969521131552) (lf 14295916693) (lf 14295916693)) (node (lf 2089087) (lf 720654014295048206) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121423) (lf 878307492936286266) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 9150422825756193669166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1004422578034032798) (lf 974918) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195157) (lf 7674728321559367811092) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 107762877497376) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 11544100904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 738667312688955404) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 8707655911099364409352) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 927828394254614662) (lf 3441021) (lf 936856480001867844) (lf 927828394254614662)) (node (lf 1062946280693858444) (lf 139654083887216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758931085) (lf 81372450807828) (lf 13758931085) (lf 13758931085)) (node (lf 16712114405) (lf 96766418878476) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428900450345598984) (lf 139647305891868) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9002857885867424759956) (lf 7084333443002902364200) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150857) (lf 12013830180) (lf 14430150857) (lf 14430150857)) (node (lf 70927023743041) (lf 7674728318260832927758) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 88521357582479) (lf 1144021520621748288) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899919687708) (lf 900818887963639860) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 8634112179769926238370) (lf 135804585246814) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440927) (lf 129752305074196) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 8191147092427720228900) (lf 4764852231)) (node (lf 15503581351) (lf 1409120) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 76974404853772) (lf 56630687899719) (lf 56630687899719)) (node (lf 9298240007368015970476) (lf 8707800026287440527368) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 13087653934) (lf 1062963868517138502) (lf 1220629)) (node (lf 104465417232526) (lf 1116979577059786780) (lf 104465417232526) (lf 104465417232526)) (node (lf 53331750412361) (lf 1112503467505221658) (lf 53331750412361) (lf 53331750412361)) (node (lf 1693423836756623476) (lf 936825696897597452) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 6789122479188201341064) (lf 98967590363188) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466535) (lf 1080956277062631464) (lf 1466535) (lf 1466535)) (node (lf 8255168603) (lf 16577331248) (lf 8255168603) (lf 8255168603)) (node (lf 3252619) (lf 9530507278) (lf 3252619) (lf 3252619))) (node (node (lf 53328528793629) (lf 139647305891936) (lf 53328528793629) (lf 53328528793629)) (node (lf 1135011022429913260) (lf 9372081002112122585152) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15369789605) (lf 76974940848136) (lf 15369789605) (lf 15369789605)) (node (lf 3457321) (lf 90170288537626) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188989886728839174) (lf 3506533) (lf 936838891037130788) (lf 1188989886728839174)) (node (lf 11342766245) (lf 105565599039546) (lf 11342766245) (lf 11342766245)) (node (lf 13490495625) (lf 135799216062478) (lf 13490495625) (lf 13490495625)) (node (lf 958547) (lf 639588121490604044) (lf 958547) (lf 958547))) (node (node (lf 117110136316053) (lf 15302418532) (lf 14899216478) (lf 117110136316053)) (node (lf 132503030849705) (lf 837768490630152220) (lf 132503030849705) (lf 132503030849705)) (node (lf 5704933395) (lf 846775146974248992) (lf 5704933395) (lf 5704933395)) (node (lf 17114816699) (lf 6051225688587089690638) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618172539877081226) (lf 878307492130979886) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639529) (lf 1080973873275338824) (lf 8120639529) (lf 8120639529)) (node (lf 16913219796) (lf 1112518863486812228) (lf 16913219796) (lf 16913219796)) (node (lf 3260681) (lf 87970862596116) (lf 3260681) (lf 3260681))) (node (node (lf 12886220958) (lf 86871619387416) (lf 12886220958) (lf 12886220958)) (node (lf 17114325179) (lf 806222407751811080) (lf 17114325179) (lf 17114325179)) (node (lf 135255434215590) (lf 6051198663690790535176) (lf 135255434215590) (lf 135255434215590)) (node (lf 3424565) (lf 882790197950447642) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 738678308409212960) (lf 1597573)) (node (lf 99517145063587) (lf 16912449564) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557171361) (lf 98415418540040) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117024664419893416) (lf 8707583853505326350344) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 112159649513604) (lf 3375481) (lf 11812208688) (lf 112159649513604)) (node (lf 103915728511141) (lf 138552827412566) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794243) (lf 846775146168942612) (lf 1794243) (lf 1794243)) (node (lf 1728691) (lf 8191075021639542636556) (lf 1728691) (lf 1728691))) (node (node (lf 14429708439) (lf 92368305192988) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 783720903766032414) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 846766893926080548) (lf 16443416773) (lf 16443416773)) (node (lf 140204511772894) (lf 738668408912248846) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 52228882915343) (lf 1144016569262653498) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126003273486450842) (lf 8486367060699206123566) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329681) (lf 999913478498795600) (lf 70925010329681) (lf 70925010329681)) (node (lf 3408153) (lf 882786899415564308) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 1062937480237989920) (lf 10000375941)) (node (lf 1368103) (lf 105564391079976) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 98415686500364) (lf 1859779) (lf 1859779)) (node (lf 1639378441399517284) (lf 8707709954294892953608) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1204243) (lf 3309953) (lf 107760730030148) (lf 1204243)) (node (lf 1433647) (lf 7379409281792660979736) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1112477079225761818) (lf 1695823) (lf 1695823)) (node (lf 16443547861) (lf 7674728317161321299980) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893333) (lf 94569275416616) (lf 10268893333) (lf 10268893333)) (node (lf 466967) (lf 9371729708147047514152) (lf 466967) (lf 466967)) (node (lf 14430052505) (lf 135800692932644) (lf 14430052505) (lf 14430052505)) (node (lf 70926889590849) (lf 936826793187917838) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 87421577519247) (lf 1144024265844047944) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187765) (lf 9150449853951027707962) (lf 106115557187765) (lf 106115557187765)) (node (lf 55531981545509) (lf 129754385612908) (lf 55531981545509) (lf 55531981545509)) (node (lf 3277089) (lf 7231844337501482516506) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 846766894597242916) (lf 9597689991)) (node (lf 22542605918217) (lf 16912842876) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 693632411363393550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 70926084186193) (lf 122054918258696) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 46732801122323) (lf 12886040640) (lf 14898937926) (lf 46732801122323)) (node (lf 35737416622121) (lf 864783491727163420) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513262256791076936) (lf 1062947928685772826) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2040053) (lf 129751768203276) (lf 2040053) (lf 2040053))) (node (node (lf 50029859659795) (lf 107215270019136) (lf 50029859659795) (lf 50029859659795)) (node (lf 2023615) (lf 864790096044884020) (lf 2023615) (lf 2023615)) (node (lf 12765696389844703002650) (lf 103358791122995) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326211) (lf 7231817312605183361044) (lf 3326211) (lf 3326211))) (node (node (lf 35736342732825) (lf 1144040758518464614) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592303) (lf 1144024264971386952) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 5903597689503081414664) (lf 15906676933) (lf 15906676933)) (node (lf 3195179) (lf 8707655920994969059354) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110512261111943) (lf 3457383) (lf 129753378816036) (lf 110512261111943)) (node (lf 101716705222821) (lf 136351925076026) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646729) (lf 999877188910473230) (lf 1646729) (lf 1646729)) (node (lf 1007667) (lf 666609715362562060) (lf 1007667) (lf 1007667))) (node (node (lf 7822230218758660702340) (lf 16107724912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607913) (lf 1080969471201902620) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134419) (lf 98417028677664) (lf 14430134419) (lf 14430134419)) (node (lf 68727732019261) (lf 7674539167076483022862) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15944730714125) (lf 1135014320159031342) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 1144031964640034902) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 16577495108) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 8191093040436098662420) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 109961363914776) (lf 2617548835) (lf 2617548835)) (node (lf 9371810785588751483038) (lf 806232303356608520) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16711999689) (lf 8707529810309797806088) (lf 16711999689) (lf 16711999689)) (node (lf 3424567) (lf 10335338522) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 8707655924293503942688) (lf 1597575)) (node (lf 99517413531813) (lf 102265185058846) (lf 99517413531813) (lf 99517413531813)) (node (lf 869299194305118384) (lf 1112470481216372748) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8255283307) (lf 738665110377365512) (lf 8255283307) (lf 8255283307))) (node (node (lf 1171471) (lf 3473785) (lf 999902477678067772) (lf 1171471)) (node (lf 130304812916909) (lf 16107044960) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925259) (lf 936847138716516372) (lf 1925259) (lf 1925259)) (node (lf 8121131109) (lf 7231862344203410636812) (lf 8121131109) (lf 8121131109))) (node (node (lf 13745439023113) (lf 107214061027356) (lf 13745439023113) (lf 13745439023113)) (node (lf 93091568025198314593337364) (lf 94568603975710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 98417297113124) (lf 1761367) (lf 1761367)) (node (lf 70927023841401) (lf 738668412804562958) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 86440483642843358226989070) (lf 1035935129564659776) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 35738222026781) (lf 9371846805035894243374) (lf 35738222026781) (lf 35738222026781)) (node (lf 1585320401457250336) (lf 13959618640) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522841) (lf 9932685332) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3260753) (lf 114359947362336) (lf 13221666949)) (node (lf 3154436103) (lf 131952670539816) (lf 3154436103) (lf 3154436103)) (node (lf 1459221259681833026) (lf 999897532962947084) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 139104396091621) (lf 8707745983091911983112) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5570256915) (lf 1138716) (lf 936856483223175236) (lf 5570256915)) (node (lf 3154436111) (lf 1080958478770372632) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 1112485875318915098) (lf 6375989319) (lf 6375989319)) (node (lf 1040503) (lf 882782501369053196) (lf 1040503) (lf 1040503))) (node (node (lf 88520954912905) (lf 878307491728326696) (lf 88520954912905) (lf 88520954912905)) (node (lf 974871) (lf 9297969753449839362088) (lf 974871) (lf 974871)) (node (lf 16711852185) (lf 1112496871911751728) (lf 16711852185) (lf 16711852185)) (node (lf 70926621089889) (lf 78073916080142) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 122608365592719) (lf 1117010368419266646) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138605) (lf 1080969471202164800) (lf 106115557138605) (lf 106115557138605)) (node (lf 64328208785445) (lf 1048695) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195173) (lf 87971265249306) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 936838887815823396) (lf 11208351879)) (node (lf 31338833158153) (lf 105564793733166) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 806234502782550030) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657395039200706608) (lf 5903597691702104670220) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 46732801187861) (lf 13423370312) (lf 1048646) (lf 46732801187861)) (node (lf 1369129474381430824) (lf 105564659515420) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1080978823360118984) (lf 84670985691162) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8389615675) (lf 6051198666989325418510) (lf 8389615675) (lf 8389615675))) (node (node (lf 10404368998033204142098) (lf 125357413204068) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543157) (lf 864793394579767354) (lf 4362543157) (lf 4362543157)) (node (lf 1794203) (lf 12617932860) (lf 1794203) (lf 1794203)) (node (lf 3358983) (lf 84672327663636) (lf 3358983) (lf 3358983))) (node (node (lf 10625756950164884652056) (lf 1135039056821846128) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341883) (lf 9372081032898448162936) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079461) (lf 7231763262812585050120) (lf 134706081079461) (lf 134706081079461)) (node (lf 3408175) (lf 846761397039104026) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7379454317793297612932) (lf 3195245) (lf 882802288686039088) (lf 7379454317793297612932)) (node (lf 12416524453) (lf 125357211287616) (lf 12416524453) (lf 12416524453)) (node (lf 876611) (lf 9530433550) (lf 876611) (lf 876611)) (node (lf 111830139851395718072385586) (lf 6936669403027247153164) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910035) (lf 16913031292) (lf 1677910035) (lf 1677910035)) (node (lf 1080969475564880044) (lf 1117010363385823260) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 64327135043605) (lf 1062947929088426016) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599021) (lf 6051252710184853962766) (lf 16980599021) (lf 16980599021))) (node (node (lf 33537319477269) (lf 98965375418420) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711688377) (lf 1135039059036438640) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 135803645329478) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326221) (lf 7674638249566820237332) (lf 3326221) (lf 3326221))) (node (node (lf 811043) (lf 1409052) (lf 811043) (lf 811043)) (node (lf 35738222010401) (lf 882803942382665736) (lf 35738222010401) (lf 35738222010401)) (node (lf 16175112361) (lf 6493947543058389352456) (lf 16175112361) (lf 16175112361)) (node (lf 3227961) (lf 114359544709146) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 548883) (lf 3195197) (lf 129752707727386) (lf 548883)) (node (lf 29139809902627) (lf 13422362652) (lf 29139809902627) (lf 29139809902627)) (node (lf 96716463925156082222497824) (lf 1112503466297262088) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16712081577) (lf 8191047997842755108872) (lf 16712081577) (lf 16712081577))) (node (node (lf 1269899) (lf 3285391) (lf 999895880608301104) (lf 1269899)) (node (lf 12416524425) (lf 13422559304) (lf 12416524425) (lf 12416524425)) (node (lf 1794253) (lf 720657307662549012) (lf 1794253) (lf 1794253)) (node (lf 2007219) (lf 84671790792716) (lf 2007219) (lf 2007219))) (node (node (lf 5838725143) (lf 878297595049787416) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 139646433230876) (lf 483379) (lf 483379)) (node (lf 14295916741) (lf 16577200160) (lf 14295916741) (lf 14295916741)) (node (lf 16980549821) (lf 8191075022739054264334) (lf 16980549821) (lf 16980549821))) (node (node (lf 18144022454287) (lf 1144013270727770164) (lf 18144022454287) (lf 18144022454287)) (node (lf 67624059232283) (lf 9150395804158429397038) (lf 67624059232283) (lf 67624059232283)) (node (lf 105784551419033653416149022) (lf 135805524607046) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 846758098504220692) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3375433) (lf 103364830920736) (lf 1597587)) (node (lf 125906229436549) (lf 136350046027806) (lf 125906229436549) (lf 125906229436549)) (node (lf 1597507) (lf 1112477078286237708) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 7231916385199915925512) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593105864873598982) (lf 3375485) (lf 122058407919676) (lf 9961593105864873598982)) (node (lf 130304812884109) (lf 131956831289446) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432077) (lf 1112518860265586708) (lf 14027432077) (lf 14027432077)) (node (lf 7852564565) (lf 90169349013516) (lf 7852564565) (lf 7852564565))) (node (node (lf 31338296188937) (lf 126456924258332) (lf 31338296188937) (lf 31338296188937)) (node (lf 134702859460773) (lf 900806793335734302) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038163) (lf 999897534573559844) (lf 14967038163) (lf 14967038163)) (node (lf 70927023808609) (lf 8707709957593427836942) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521357615247) (lf 1135012668542779456) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311925) (lf 864790090944610356) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181475939) (lf 14898937907) (lf 7181475939) (lf 7181475939)) (node (lf 3293467) (lf 936830094944108564) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4764803079) (lf 3473749) (lf 1062937481580478496) (lf 4764803079)) (node (lf 15503532199) (lf 13423181896) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 16577036300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298240007368016167116) (lf 9127378952) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 1409163) (lf 1062957272789778500) (lf 14161207443)) (node (lf 855780697969049742) (lf 9298239960631389061144) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972559) (lf 135800021368858) (lf 14966972559) (lf 14966972559)) (node (lf 2023655) (lf 76974404452364) (lf 2023655) (lf 2023655))) (node (node (lf 10805780617) (lf 1135014319756378152) (lf 10805780617) (lf 10805780617)) (node (lf 1515671) (lf 9298023796645367906344) (lf 1515671) (lf 1515671)) (node (lf 136353804779672) (lf 11811577904) (lf 136353804779672) (lf 136353804779672)) (node (lf 3162371) (lf 122055320911886) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843072142) (lf 136348770959456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401697964) (lf 9372026958916594040896) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604257418382180388) (lf 7231754255613330292744) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375401) (lf 7674584209669826576410) (lf 3375401) (lf 3375401)))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 8191291207615796346916) (lf 40134926082057)) (node (lf 10920724719606218145800) (lf 109963242962996) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399365) (lf 882803942785318926) (lf 14027399365) (lf 14027399365)) (node (lf 132506990543024) (lf 7674485122781442850828) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10182981059645553180693) (lf 1138784) (lf 1062963869859545168) (lf 10182981059645553180693)) (node (lf 106114751783085) (lf 136350985551900) (lf 106114751783085) (lf 106114751783085)) (node (lf 131955422757064) (lf 792721498770374688) (lf 131955422757064) (lf 131955422757064)) (node (lf 16980599003) (lf 8707529813608332689422) (lf 16980599003) (lf 16980599003))) (node (node (lf 981871590588432522) (lf 138550008963196) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362543129) (lf 963880282963492936) (lf 4362543129) (lf 4362543129)) (node (lf 16980336853) (lf 999906881429028932) (lf 16980336853) (lf 16980336853)) (node (lf 3178761) (lf 720657308937617428) (lf 3178761) (lf 3178761))) (node (node (lf 105563922088088) (lf 1144050654123114616) (lf 105563922088088) (lf 105563922088088)) (node (lf 17114341567) (lf 129754385539180) (lf 17114341567) (lf 17114341567)) (node (lf 1612353544697692198) (lf 78074452492296) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3309873) (lf 8191237158922709663770) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7674584212968361459744) (lf 1138821)) (node (lf 1315106069458231330) (lf 15435874332) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 106115691421857) (lf 12013600776) (lf 106115691421857) (lf 106115691421857)) (node (lf 1117024664420122792) (lf 6936696422425988169736) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 17985404941) (lf 3424627) (lf 8707863098672456384560) (lf 17985404941)) (node (lf 163834346553390) (lf 14227865684) (lf 163834346553390) (lf 163834346553390)) (node (lf 1794255) (lf 792714901700608020) (lf 1794255) (lf 1794255)) (node (lf 2056403) (lf 7231844329804901122060) (lf 2056403) (lf 2056403))) (node (node (lf 10671546515) (lf 1080947482781679640) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 1135043453861691420) (lf 1532083) (lf 1532083)) (node (lf 1745093) (lf 135800424497184) (lf 1745093) (lf 1745093)) (node (lf 14093889002893577470014) (lf 6493992582353198022670) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 52229017165839) (lf 102263910301754) (lf 52229017165839) (lf 52229017165839)) (node (lf 105016045559963) (lf 9297996778346138517550) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530088606) (lf 2023494) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227925) (lf 8191237155624174780436) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 882793496485330976) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 95668786282536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 811075) (lf 1112479277309526028) (lf 811075) (lf 811075)) (node (lf 13429788193594314408036) (lf 96766150443016) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 927837190347636870) (lf 3359103) (lf 999906875724578884) (lf 927837190347636870)) (node (lf 1062952877965025420) (lf 139654620758136) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1941709) (lf 720660606197432346) (lf 1941709) (lf 1941709)) (node (lf 16712114357) (lf 7231970430594467725324) (lf 16712114357) (lf 16712114357))) (node (node (lf 10330428900450345582600) (lf 864777999202385950) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9002839869819446395028) (lf 783718700582027304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868629) (lf 90168543830052) (lf 16711868629) (lf 16711868629)) (node (lf 70927023611969) (lf 8707745986390446866446) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 105014166282383) (lf 109960491696200) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900736126696767516) (lf 1080962874132398132) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1876069) (lf 15838576691) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 1062930884510711828) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 8707655926492527198244) (lf 4764917767)) (node (lf 15503515783) (lf 15302230116) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821735768226848834) (lf 135799082319884) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9298226494919463764140) (lf 114358336749576) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29138736029715) (lf 12080144436) (lf 13959299142) (lf 29138736029715)) (node (lf 855780697969049742) (lf 1144001175226662940) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 62128917192783) (lf 999883785980239898) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872528070710259515448) (lf 8707863078881247084556) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 107214464712756) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 1144006672785342504) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 96765613596720) (lf 6376087579) (lf 6376087579)) (node (lf 3260675) (lf 5903651739295679725588) (lf 3260675) (lf 3260675))) (node (node (lf 35736342749209) (lf 139651063988320) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135012671898681516) (lf 954873078608461896) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 130307497681061) (lf 630578723212591112) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506473) (lf 7231916395095520575514) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1188989886728962057) (lf 3359079) (lf 8707863092075386617892) (lf 1188989886728962057)) (node (lf 97318121824393) (lf 109963645616186) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712329) (lf 936826793187762190) (lf 1712329) (lf 1712329)) (node (lf 958515) (lf 5903624713299868942348) (lf 958515) (lf 958515))) (node (node (lf 810731505810817156) (lf 15436177510) (lf 15838740588) (lf 810731505810817156)) (node (lf 132504104607919) (lf 864790088797028380) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151123) (lf 846764698862321696) (lf 5839151123) (lf 5839151123)) (node (lf 16846250171) (lf 6493947546356924235790) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888236565) (lf 107214061436974) (lf 18143888236565) (lf 18143888236565)) (node (lf 94300641436780481642561560) (lf 1117002670294368328) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 16913219788) (lf 13153894451) (lf 16913219788) (lf 16913219788)) (node (lf 3293449) (lf 6936714443421567451156) (lf 3293449) (lf 3293449))) (node (node (lf 105563922088088) (lf 92369177608216) (lf 105563922088088) (lf 105563922088088)) (node (lf 12819226783) (lf 1112467182413004808) (lf 12819226783) (lf 12819226783)) (node (lf 16712081639) (lf 6936642379230459625480) (lf 16712081639) (lf 16712081639)) (node (lf 3473717) (lf 936833390257684506) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 7231916398394055458848) (lf 1138823)) (node (lf 125905424130211) (lf 17046683676) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557105825) (lf 135798813884424) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117024664285675688) (lf 87970057289736) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 918828891447050372) (lf 3408249) (lf 882808885755805756) (lf 918828891447050372)) (node (lf 97318390243469) (lf 139652339056726) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925315) (lf 882803943187972116) (lf 1925315) (lf 1925315)) (node (lf 9224480056518695862450) (lf 8707583855704349605900) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642887) (lf 107213658325020) (lf 14429642887) (lf 14429642887)) (node (lf 33538930286613) (lf 810742501530304542) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295802005) (lf 846775147242684452) (lf 14295802005) (lf 14295802005)) (node (lf 140204511772862) (lf 7674584203072756809742) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 52231030431771) (lf 105562445185088) (lf 52231030431771) (lf 52231030431771)) (node (lf 1126004372998078618) (lf 9298023799943902789678) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332689952801) (lf 1062963873282097232) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424537) (lf 936830091722801172) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 10737991712) (lf 11074117765)) (node (lf 3154452519) (lf 109962437656616) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 135799081844748) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868452) (lf 103363220307976) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1812111379) (lf 11543863363) (lf 8191291225207982391364) (lf 1812111379)) (node (lf 3288719375) (lf 810742501127651352) (lf 3288719375) (lf 3288719375)) (node (lf 5436465223) (lf 738675004706947098) (lf 5436465223) (lf 5436465223)) (node (lf 16443547829) (lf 8191237151226128269324) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520954929289) (lf 107213927809064) (lf 88520954929289) (lf 88520954929289)) (node (lf 516147) (lf 6862999535715749363752) (lf 516147) (lf 516147)) (node (lf 16711868569) (lf 846773490995847216) (lf 16711868569) (lf 16711868569)) (node (lf 70926889525345) (lf 999877188910628878) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 105014032031887) (lf 1144024269602144328) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187757) (lf 9371810782835944980538) (lf 106115557187757) (lf 106115557187757)) (node (lf 64328745918533) (lf 135805524770924) (lf 64328745918533) (lf 64328745918533)) (node (lf 3293473) (lf 720660607472500762) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 103365099356196) (lf 10134560903)) (node (lf 26940786663433) (lf 17047060606) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 720654009127665678) (lf 1646665) (lf 1646665)) (node (lf 70926084186161) (lf 129751499767816) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 29139004497941) (lf 12885450816) (lf 122054381387846) (lf 29139004497941)) (node (lf 62125695688745) (lf 95669054717980) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271052884099144) (lf 10335182874) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2039993) (lf 1062926486464200716) (lf 2039993) (lf 2039993))) (node (node (lf 50031738740763) (lf 11543863392) (lf 50031738740763) (lf 50031738740763)) (node (lf 1368215) (lf 900818893063913524) (lf 1368215) (lf 1368215)) (node (lf 1827035) (lf 103366106071100) (lf 1827035) (lf 1827035)) (node (lf 3416479) (lf 693635711173345300) (lf 3416479) (lf 3416479))) (node (node (lf 53328528777241) (lf 1144040762276560998) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592287) (lf 9298276037806919712880) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 6051171642093026263048) (lf 15906676901) (lf 15906676901)) (node (lf 3244331) (lf 96767358402586) (lf 3244331) (lf 3244331)))) (node (node (node (lf 756688309476966532) (lf 3506535) (lf 11006902308) (lf 756688309476966532)) (node (lf 97318121808009) (lf 138550948364346) (lf 97318121808009) (lf 97318121808009)) (node (lf 647235) (lf 1062947927880466446) (lf 647235) (lf 647235)) (node (lf 811091) (lf 7674512144379207122956) (lf 811091) (lf 811091))) (node (node (lf 954862087049461892) (lf 16644137080) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864788446912544936) (lf 1117009263874179100) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8043744303020015894674) (lf 936836688792412192) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926889492541) (lf 8707556835206096961550) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537051025429) (lf 1144021519413788718) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622837) (lf 131952938975328) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 107764153057348) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 8707601874500905631764) (lf 3244301) (lf 3244301))) (node (node (lf 303139) (lf 131951596797976) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 738665109102297096) (lf 1581121) (lf 1581121)) (node (lf 16711999657) (lf 81372987424776) (lf 16711999657) (lf 16711999657)) (node (lf 3473719) (lf 84670985846810) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 96767761055776) (lf 1204363)) (node (lf 99517145063557) (lf 109961766567966) (lf 99517145063557) (lf 99517145063557)) (node (lf 869299194305118368) (lf 806229005090111500) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 893035) (lf 7674584199774221926408) (lf 893035) (lf 893035))) (node (node (lf 1215997190170861574) (lf 3506553) (lf 1062952873400778812) (lf 1215997190170861574)) (node (lf 130304007577741) (lf 16643981408) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478226382986) (lf 999897533499818004) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8121131093) (lf 738667309400621068) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143619768329) (lf 105562444922908) (lf 18143619768329) (lf 18143619768329)) (node (lf 93091568007182266614972436) (lf 1026915283644481566) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232641470535) (lf 135800692457508) (lf 52232641470535) (lf 52232641470535)) (node (lf 70927023841393) (lf 7231916388498450808846) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 86441664369572614550798358) (lf 1080969473014235200) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311931) (lf 1080959575597514798) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585337444088922144) (lf 16577593424) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3162395) (lf 81372450963476) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3293521) (lf 936836692013875232) (lf 13221798021)) (node (lf 6912598055) (lf 11678351406) (lf 6912598055) (lf 6912598055)) (node (lf 1459221260487139394) (lf 1112511163147206668) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132507057823917) (lf 107761266884616) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 1597468) (lf 8707863109667572662340) (lf 10134659219)) (node (lf 4228243471) (lf 7084333434206809341976) (lf 4228243471) (lf 4228243471)) (node (lf 5302181903) (lf 846761396367941658) (lf 5302181903) (lf 5302181903)) (node (lf 974951) (lf 936825693676290060) (lf 974951) (lf 974951))) (node (node (lf 10805780629) (lf 92368305651752) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123072213014) (lf 7084387486198430908456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711753881) (lf 96761721282608) (lf 16711753881) (lf 16711753881)) (node (lf 70926621089857) (lf 8191291195521168441358) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 7010483411371519295630) (lf 1144031962425442390) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 1144019866924875840) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604257418382426180) (lf 2023552) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227941) (lf 720660611364814874) (lf 3227941) (lf 3227941)))) (node (node (node (lf 747680011046158471) (lf 3440993) (lf 999889283538534436) (lf 747680011046158471)) (node (lf 31339370061833) (lf 109962840309806) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 792711603165724686) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177937) (lf 6051171644292049518604) (lf 16175177937) (lf 16175177937))) (node (node (lf 10182836931263069331474) (lf 14228217940) (lf 8707863116264642429008) (lf 10182836931263069331474)) (node (lf 1369155862660497448) (lf 109962706092060) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 114912791199944) (lf 98416626499610) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523833403) (lf 6493920524759159963662) (lf 8523833403) (lf 8523833403))) (node (node (lf 10404369013426501156891) (lf 131952939196528) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825639465) (lf 900825490133680192) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 107764152582212) (lf 14967070931) (lf 14967070931)) (node (lf 3383707) (lf 693635715065659412) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516225564) (lf 1135039060579942512) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 135799215906830) (lf 4228243487) (lf 4228243487)) (node (lf 130307497435301) (lf 639585918575034376) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440943) (lf 8191201130125690634266) (lf 3440943) (lf 3440943)))) (node (node (node (lf 900812294652502150) (lf 3244397) (lf 7674728336952530599984) (lf 900812294652502150)) (node (lf 11342749833) (lf 131954281152576) (lf 11342749833) (lf 11342749833)) (node (lf 876635) (lf 16577052686) (lf 876635) (lf 876635)) (node (lf 2023669) (lf 7231817308207136849932) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 17046790270) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564880040) (lf 1144031961552699420) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1531270608053633044) (lf 1062937480976498720) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 139105067180221) (lf 6493974567954688507918) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537319477261) (lf 107214464090164) (lf 33537319477261) (lf 33537319477261)) (node (lf 9150449853405299277976) (lf 1144046258291196016) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 122057803939910) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162383) (lf 8191147083631627206676) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 11677319196) (lf 11208532131) (lf 11208532131)) (node (lf 35738221944865) (lf 1112496869227397128) (lf 35738221944865) (lf 35738221944865)) (node (lf 16711983305) (lf 6936669400828223897608) (lf 16711983305) (lf 16711983305)) (node (lf 3359035) (lf 936833393478991898) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p32773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211249ac6e30e2924c67488e8f08b23a4a497c30d077e0dc4359832c8f9b222c3e6491f86e2107248cc9ab0e82273244cc89b113122de1f985270b191fae4e187251399075624d848b03aa15aa198c30d0661075616885130a1e14440ea88b722c61fac0f849038e4e1ca44cb47eb87320b4435d83bf078224644a6890301ae0c141b186a10fd5242e371870a916f22dc47348c78f9a222c44e48b78936122c39e87330e4e1e7448f88b70ade242c46382f311e5242e0438bd70042003c48486e30e1624bc49a890312a2257c4a6822901ae0e8431e890b1edd24be0418021001e0aa4322822e9213020c4f0890912d122de49f88b6923f0c341b8832c8f3b24ec3ce48b7810622dc49489191213190c15748b781060084007896713ba0aa4157863f045d075624d848b010e22dc2b78bd703aa242439e893b084224bc498891f127f24a417989189263240c179890e925f253417989809213021c041897d121a24944c780d70742242473881711ea507560438bd7010a0c341968343068e0dc40df893b121a24944c78997126207541ce892e92771cf439387411356254c4cf86e30c861c2a497c1511f65247e0eb80d71213021c0418e6f1e9e05e47b148b789f2458c38488b7127e1d0449d83c1126922de1cc86bb06da269c45b897d121a249418286a101ae1fae18e87eb0eae225c36848b786da1bcc010800f0e7a1c9c3a089090782246448188b7129a08a40eb80d71ec23d947b5820b0c3e18cc8a9843e92130e64043808512f2254c4d58909123e0c1435083bb01ae075c4c5831d1e9e1fac0a88757125e1e541f981bf01f604aa4d3c3bf0786254c3a0895690cb1b4418d87f18fe2225a3cec7330e82269a3adc79d0b3a1d6c43241c58a2603da0e0c1c106a60712084c6c502111d662748759109214028bdc775114a1eca7ddc3851f7545e61f384228f2f1e5c096517790a221d644588748fe322ac3f5475f8ebe1fc419f47cb9022226c3e5486f916221ba4d1c12b067e44643c947978f2e226c408410987ce1b8c084871885a30b444d19170a2eb1d0c39589aaa2e725a43958956a2e323fc39588e6a2df126c245856aa2db1a441ad49c186d6099c09687cd11161e624d1c9a305a2239c39b89b90dc623ea4dcc3e71c351c6e362871a935f26e44e0844d135d042624d8493010e02140118021002e003c2c6810903ca06fa8b5c6b7065d45a623a8e39828e01f270fc6e31c371b1438b4dcb88b230024d1c2d111aa1d0c473495b93461d0c4e348b988de1372168c49309160b4445c846f11df199426e479b8eb21e6a46dce1f08b2386a45cc8b911ed230e28784429173230c47988b9001e005c30288db00fa393c24580230bf2111471f8e4708b2372a46dc8b90c0a17bc2fc85370a7a236c6e548df8d7e43c246dc0170916003c011844500f638e245cc6050bde008c2fc848b001e111446d88b90a6e14f446f8dca91d71c5c471c34b0d2d237e47188df11de23ac22684392165242e4ad820b129922e645c890a91b7019c46d48cb861a0caa197c30d065d0b4616888cb11e5459e298856a9173019c45c51638936122c2b74ddf828601f2465d16322d2459c24580850046005c0078077119623dc47785f90c0a111447588db1bbe1134471852f11be10e46ee82b71c4d377e0428ddf056e38a28b3c48b0046005c00788f70bf2181429b853d088a459a8b4c48b010a008c00788f71186232c2fc85ef0c0a111447588ef11b6019c45c85370a7a238c46f844d08723cac15b907ca2cf01ec46d8e3991d623bc47188df0872113471c516590de22c43c9516190de22c43e3515f8e5e267a6e3c61f0c650b4604291611b8e1b1c12682d107c6458c4cf915f1385458e2f788f6a2c323cc47b8dcb8c0a236a6e3c0850596371c6e588f2909722c4425515f8e761cbc4ee89e107e2457637187169b9717e447b4dc788ae184417488c6859b372c6e384591b910b2e16583510599456e09f81f08f23221c3c84bd98aba059a194c30d06512f5e18786e9072910961878390884310941a1842097872f0c5eb872317b145660608166a2af00e404a514b8106452a8aac083054a12cc01b8096a2a721fc8a8c8931031453e1a8841ca29b12c48a5c03501294526160833f0fbe451e44d87f4a28b020c01c84ad012d450e4f389c70e5e268a8a0c297012d44fe189810f0445042608581090b1a126c015513d810a02ba89dc08d05be44e63ba88a50fc544de45187d28e9b02343bb874d103210f289ac0db07651f6621485bb08791d4e3a987d8a267198c2715131885210f4897c211225b20743e1c85d0f851f5645287d4a20344043ea50fda1fa0232895c65f0c9544a612d912788b64496023806ca247006c0099121850a01ea88fc5230cfa213488ec8ab111920864518820a237187c318511991621fc288bc27700f5445609081dca2271f4c4518772a2230134051510f84fe01ea886c0a3221711ec14651098ee6441e451877e826f04dc1ad510591461e7a881c7a1220322943c050ff910621743bd50fd841e43ee3bb87bf91261efa87cc4c5015d139e244849109bd1396272848309cd21864318860848f13a429142238d8e091c1ad4217842e088c01550f78d8a43d612685ec821b14ac0868548a1e716942e04271850609c41ad50f18b4a179a366c6bb0d99) (ReplayFast.packedGroup 6 0x1edc452885d0f42201c3f388b502be05741d982e105c61d141c18387016e02ec11b825f04b61c4c8c58668a31b461c8b781b9231a061423c8f891cde21ec2ab84b111461e7c1c2815f02ee463a8c3d16f030a06e48c883ff233605cc8c3519b810a12d423d8ff31c0618cc02a887d015e466645282b50fc60b828c3c3ff010a12d423d91930c66391402a80af056a461c17087d311461f828cbc17f02e63a028cac51301e9464e23c8845908a21ea8c8d16f096a3e247088e6f10f6015445187d3230e44f23f6c179138d19a63fa87ed067e19a418f518f91e63d9a8c6c08505a612d47b788a50fc6463481a8ec307fe05fc17082e3011e0ad4129825b0ef602bc830885d001a006c4059146a31b3dbc45287e3010a0b4c25a847b0c6626ec43d88811d223a04451888707fe05cc3e9880905c6461c129825b015e3a7c006801b228d462e44d88b2a313436c4dd8ec6a2c702148b1516fa2de43728c3c47b056a0e1414751858aae16428b7c4bb22de3cea8c1c6b10e15450e0419142a2df45bc8c0c083096a458a8bfc431095a00e42ed8444a2fb26ec7325175810e45ce0608bd8a2e302148a1516fa2de26ec762516f897612d479c909f010a10048ae9163815a457e0068fb2a2bb021484f82d3096a3b0c7b788a50fc60b8417182b504a602cc00c800d00360154722825b011a41843bd885d1016451c0bc8bd91fe5451e1d98315055e08a28a1c055015944660bf808ea1e303042b181669fbf11ec31990d29f6712c404280949f1311ec31990349edf1dd443e847b0c6602347614f6589b60b8c4da883e937711ec4dd4f63890e120c7b0c6c90d8a162a7a7c175121d39c625b84a9216539be0d881b91f6d279e0b8899f016e23fa3d2c8870f4927860478773108b228c3cf81a1870a057a081c15f02c2040c42281a093bb00cc03e49d98ef6022a4ddc9bb0119275628b80f0939b18cc4e3d0ff011d270e242848b137f0c4c188802a937743fc31949b984a60b8a4dac85d0fcd26be0d8858c9357007c00884b3013505060a0827306b50506143814100f9269e01e84a90a32110a4cfc17b0115265e0d681af06b5265611c90f0932702444c8d0ff0c61263e42e88828b2700fc223458f8b26123c2c7498b892212642c647198d8a1c624c3c3bb0dd21c2a4c2c03308d6111a1c8c30f072126060fb90fc92fb01ac4bcc77f11461d9a4b4c3470686072241ac8350901259e40b883892c702344afc4d512b71df4407884087230fac1c8495786fa0f9c20e495388de137a4a8c08d0eee01b43b5c8930ed5253627c8568927f1e04496c8a510f923ee84a892d002e23ea499c6070a8d24b63799162925309fc114438d860e05441c64925860e0e3248cc347068606fa457c8b1115d244e2a7819502b9243e05b815c921b238c04649098f02205e452881692071dcc04548ff82ba23de882877291d723ac04548f38a2615aa475c43b11c71df4407881e916f2094449878290cb442405047ff91621ffa369c6bb0da51fae1f782c68c17007c007813f01e1124e1a9814c8657172434b40178926005c47581090926005c47f86c30d5617dc011849d0042180419540178926042400b86010c1627640ea87ea8c17042400b8601092607543f5886483ab1b141f3915c802f07541e0849312be07541e0801712c61cf44ab4017821207541e083bf0d86182c45b8017081e45748b948d58cb6195c8724017801e0084118810906f2126c245801708460d4414480790a7a15aa45bc6c3081a45748b8486593ce1cac4e34717860a1a8438b479d8a0a1a5a249c1d50e0e124a38bc6bb06c62192249c1090c0e124c36287168927042430384930e2f24fc47b45f3828e01e2249c023093a008408485fd0be60cae2d686e30e2e238c371849b092624d445b871683ab04241958607065604240ea830d06e61acc19688d50a2623ca195c10903aa0c341b986b30656088410e849d0916192c38586e30f3923fe47f89c313b21d044cf48ff92b623fc39e899691ff1cfc3a089c283ab07548b748f38c1215223f5c7eb0e7a1c9c4f048eb91d6265c48189cc91d745d48af89e08f3b239c47f872b11e50756358808717ae042424e8023004207543ce86e30a0a23dc36285f70c0216b4475479d8212126c249801f001e1e748a185390a7a14bc077858b0c0e17dc4878909132e240e39689c28f3b042424d84930f3a240c29c853d0a5e162c30385f7121e24244c7897d124a24344d783a101ae3e1a487c995130e24b44df89b5122627541d080d7089a3e1a484c72b121e26ec4c089291322035c2bd83a11f11240e1bc849b0926021c4e38993130a24ac4f383a10e56276417a841d07ca24cc2c8857f02a23f7a3cec109003e003c077853d027e271c4f384210e560bd44ec41d582121ac40ea80830f3a1b8c37e8903139a1c944e182f5055e255a481c0830e7a1c9c4f082f5055e25a23cec6b103aa042438589b90f3a1cf439389e105ea24223cec9cd0e4a240a0eac1d50dc61c2c3ce89970e7e240e4e1864312ad235624d848b061a1acc1ba832d01da15aa168c261067e44643e3410991ce0b44084874111a9211619f91470f5907564818918821307548b182d1108a042449fc8e70e4e23fa422c1d50936122c8b3431d860a0c723abc757108924d63628934908b2114280493b9156)) (q (ReplayFast.packedGroup 6 0xe1c253914b13c218cc7f98f9b13b21e7c45187e11b0a436a4f0c713108a026c4408185034e0e1c253914b10fa22943f189e11b0b021420082e1056a457c87c49e190f6228c3cf8f9f1fee276623c890e870f11ec23c90cd070e3fba440d181108b22044224887827a01e2440c7131102221c0d38ec502f23fd2443c713010a12d47b780b1114a0ad43f181ed07ee0b82440c71308f611e44408185034e221c3198ec313c23fca443c883232621744ec8e80910336143bec40123111c4e042809b05a61c4c3be88099f0e426a3bec713010a026c169877d1fba0ffc7c3817d08f643347c48f970c6600d4060855d110205ac443838110120eac18a81c49fbb02148188f87894e3a4604a8e75813200dc155477d81361c4c042847b1cea0ffc7488185228e129c3be8fdd114a21f44038633075e3fcc1c08f869fbb129c04287e305c20ad485190f88efb1c4c3be8e751d2206141ff808508f611e48c98fdf0c663f740ef87b3114a1e840ae80b7229a3e6a8a3c3ff010a11ec86686331102464c4438fef10120ebc1c084b11f0f15740b5801101293a4673a83ff01361c4c04284b522b2021425a847b2316433273ac2d3084240e42008a048e271c4c422d09f13763ac2389c08508f61c4c42283ff232e05fc0be8ec31cea18cc060855d10fa22040b588a5110e0e043f1880907560b8c18a81c5005e00ec6e4825b1d3d211681a89bb1d211c4e3be847b0e260ffc6c28185108a3e1c7ef86331d86023c3ba88a50f663f740ef4f8787fe12d443e88a50f661f8c0ed82e105c60ad43da8f869fbb166486d4f8782320ffc4408883110e2174404877b0766023c18a8e811b92096c0908e9f1cea39be01d80c101dd361604284b508f63dbc45287e305c20b8c15a80b3001a006c02a8d8504a60b4c4408883110e2174404877b011e372412d91471d3d2116389877d08f6053c737818522de3b0c42286329cdf0ffc23d88451b0b18cc8ae4845910621743bd808f1d8206248c9477d810a026c25a877d108a3614811909b094e452c04a8f87001a05bc05681b91fb93616422877d013636140dc8f89094e452c8c38e6f02fa3d5a8c3c17302ee3d9a7c4d03102e63fba6c2c8450efa021404d84b51b0a05cc0be8f8922b3129c05690a3801a02527c4cfef22e63e5a422c845213e021425a847b0c6621ec45187d31f123f740dc8563015a02c400c82b502da0e041474f8988f6211484f863310fa22943f1887b11461e7c3be9023010a12d423c90a3080a0b8415a914d01623e1c0c2890e908b1df404d84b522b206f40dc88451f123fbc25389529f130ffc1698425070a10845364845a2b2061423c8f89108a39ba8acc77d1b0a0ffc042809b096a11ec8ac91870c66360c8668ff3094e158c05680b1003200740b6849f07d21bbc1c95187810a461a8c5c633230f02c48cc887ca2b3021425a80b1056a0b843f188a5100e271a6c2c085096a3e2443e80b1114a0ad43f182e1080240e23bec0850efa36148118eb102e205ec7ee8f87037245ca6c2c0851b0a06e48cb8fb702f23a426c2cd851d22465c0be856322b239d26c2c17f02f206047db91731ecd1df623d877d213e2734758477d810a026c23d84790e260ffc3be8185037245bc75f8e811d8618cc43d887d1102228c45288870f3e1ecc3f1880902ba076c17082e3076602d405b82b5062a39d46c291871b91361608c825b1b0a3a7a8b7c71307fe021404d847b08f2023c3bd87730eea217445188a511061f9c405879f0f6618cc17082e30766076c8668ff3056a0c540ae89e7016a3e6c8b78e45230f015487c516f8232096c8308d85807646523bec71307fe021425a847b1ede361445287e305c20ad405980190efa3a04761856302da18cc1c08ff191020ebc771c8871011361638983ff08f61df476186331102221c40489c7870a0eba3bec9bb22b91c4e7c489c71d210686407877c813711ec25d916f01363ce47928633110621743bd887b11461e7c25d84b91e6e1c4c78181ab1de61fb47328083034205dc8a68ee2834312ec25c8f3703563bcc0c2847903411fb60bc808e8e27220c42e877b1102221c404887d114a1ecc25d84b91e6e06141ff855722323994041871302e605f47798ee3018200d40b58f3d0702166c1d581e1062a0464077471389760ffc43e88a50f6606140ef859b1e790e0e287856a813745bc0c284b9013606c40d3909d1fbe3fc443d88a30f3e0e0c3f68ec08707021423c838502be05dc8a68f98813702148b78185097211ec04d909d213e408c0dc86331fba0e0c71987131d62360601687b789620252389c171138d0e0e23d863310fa229441c87e30f66428c2cd84050e25026e25c84b5070640cc7ef83ff10fa22943f182e1056a026c72187b580aa44f204dc383097240cc7ef8881110e0ffc43e88a50fc60b8c40487b31afe434c042916f030a0b4c25a89bb04b63b0482f84b1006e1ed40b9817d01363fc47cc81b7018215740b583930d021bbc4c3849f084226a23dac1db0766046409083151f32144c07c4383a2de061423d81b9230e46341ff838302e63fcc7fb86330b3621f445287b30fc620e4389c1e105c6019c26d438387fe11ec1c18ff31fee18cc2cd888103be19a644387b4870711ec23c8383070f2114319438387fe12e423c90db1b0a36042cd81df0f66) (ReplayFast.packedGroup 6 0x22943a447bd914a1ef2415c86310551d3e431874e90a7218c429484990c62122029c88b00a5216e445886a90b322ac4464857915622a2419c8ab10d1200645588008ebb22c43ae483190ba22d2405c85d10150dbe449836e8e97224c3a54825912620923fac8a30fe91d1e4518746905f228c42d467d912219f2416c88f0cf9155642c85549057215c2aa4481906212023fec82f09011fe641684808fef20cc24047f5905612021b7c7fd06dd0cfe3fc833e8fe71fdc19f47658fea0cfa3b1c7f3067d014e3b180528ebb1d7402947618ec2014a3a7c76500a5002e3a7800a8e931d2400547558eaa002a3a8c75100151d2e3a5800a8e8f1d1c00551f9812a121c0b35111897e44428fbc0330889261621889848b2710c42c94bd9810e2f620b4c08702d10596043816482d7021c0b5416d810e05b2055c085015502ce04280b28e2b1b1438a4397861e0e5a1cac30f0729059e043816689ef10cc27b409981060262049c0830125110e218844281970c4c065432d861a0cb287ac6c721e917b636385ec8b5b10d42d6444188621102224c4310891111e2188446888b10c422242038622080a056c085015943e604290f8812f020c04b409581060252295c6c90a55269e21889a6a3eb13148b8514d810645328f9c4f90ad523fe0ba80b711fe02428f8c8170ed146ee2ad91baa3df1dd43c0438389520e0a8f1c13d23220a04137899723c6079a8acc08522b102be042915b027e144c20c81e9132e017416180af23db120c247856aa3d702140d38bd903da00640628411083202ac8f4c2c306b5479e2e585d90d2d4796218850f089126be2638557135d081e10380dea3c7265c042841105d60d6c02d80aaa3c3187c4c951df88ea46f23bac8a50ee94776026842b0ed21e04411806b00da02840518451020247461ef823723a1476e2dd874ca3b31da43c0806b014204640c281e88eeb1dd404651d380ae474a8ebc5e50c2147562ad870aa3a701641ad51cba39603c23dbc0830f6d4746036806b05a30dac16851cf8de647362a58568a397006403b5161a2c209828e4d1530c6136060418d80a38f11648e1d1c309ad1dc64078770a2af12a40419156a38b147408c8542a38720e48e0d1a5011546fe22e84d6910721744418636a37b051c040c28500ff01fc0068080a23b10c4254850f007e110a13ec33f0cfa44743f9423384fa0d6a115c233002608aa8ddc5590d2d46e6002816093c3278425e90e0a36f11d403c51b5850e0d6a741d1b502fe3a0a8dace9302f23ee28d9c31920d51fee19f88130ff546c61c28a708f4322943d051af804a03d28d6c6170c2a16a42f651ab91aa43a23f3c7e711aa46ac25b90e8918710c4254846d0066230a8d5d0d90cb2433a8d4c4310942110a8d3c769234b22943ba51a38866127a8d0c431007e1112878c08721e1467e2ab856aa2e71bdc4dd5159834e45ca3e9d1590fa546761f882c8a27344e4170519180aa00bc03b518f9b0a15ba1a3c3e5068e071a7c4c93712aa0b544a54347868e106a73ac66903b521ce1a282c88fcf1e3c04d479f8f3e0384451878a8f1f12d4251895282070ffc170409b813612dc08190a487f7176c1174103813612fc25b8f4302060b4c73a43f9913621ca081c09b231e021425e84b71d9643840d8810302f206048c8410388f612dc8728ecb096a12f487081b122e2393c046877b10ba220c31885af0eee224c3c78775114a1da43b988a30f3e1f9c4dd808505a6040c17082e3056a094c12d80b31f1241aa081c4bd096e011c6cc8d9d039612fc23c83f707f60e7c1fc83a7233a040c12b918900d146767fe8bd903d6464405a811901bd463e04d84b7231e4292446c88d0cf9466e0b080050521466601a80c101ed465e1c28ffea32b006c1165193880240fa8c8cffd22e63e92741c1731d05463e8c7809a930f1ac44c34805a20a20128c7c2d30842463c1ff82d30cce29fa8c7c4b7207946360b9817d1eb121f643e88a51071026e04d90a0a3171da43c6c8a50f19462608c81eea30f11bc272409b813643628bec4650ef9026e8be809aa303143c2b4517d8dee43728b7c0e522bf224c3c7515d816e05828acc8a31029213e44d884ea28f090c1644393861e0e4a73ac4b1010639d2851c1db0f3e228c3d84e759cea3eca84fc5570add427602a802d00f5426e0f188410f73203c3dc40b1810a02c27efc3ff03bd3f7627c80b501c93e26006801b055e08b2748c431006611ac2224add88422b724f0d0cf0eff12e486a4477830a0e1e15b809e8137026c23b909b070e3c9484f89bb1d6211ec3bf88a3121721ec3194819816e037a3bfc4c1213a155c2538083096a1dfc2b7856b0d6220640c282b7013e01144f08e329033155c48585908efb128c26f44778efa11dc253808305a63a4223bc77d070e026c23d90cd1e6a18cc260887f2196224c40c808308ee12c42ab91570ad6025485684f9006e10fc2dd905c9edf04640784e81856e28fa3bec3871ede22943f1877d05c20adc7404f87855e2b92740d17d1e71361637483929683127c59ec4350d2d2786016809491030adc1704807914a201a422cb4107362cf2404c31504251c4e89b887a870f021404d82d3108a20243898845010a026c16984b5070e3e1c0429163034e3fbc0bb914d1f2d0e1e04d88450e2611ec4408185034e))) (q (q (ReplayFast.packedGroup 6 0x135408f859703ae022c4758777109a4544353843ca64f06c40f7516582564594388531f808e02343b9877710421dac229806b00da0dac98f52f78aae4bda992c4990c954c8e2ae856aa643243421d47c990661f2298fc2390852217494a874ca63b12642b5531b8a7215aa98cc5050a22498a98bd2ff09a904e60a4813906b5486690c8766a62b069c0f452458bae4912989c6c30c1d4986328864b0dca4982988c5db237d4c3e2ea91bea61b09e414c8300a61707dc91953098e961dda983c4c7036202b2982c03f0bb61122981d219106d1e263c48840a42f02dc90b5301a5f61f163e28884a5ff1dc442052fd808e48ea97dc1f7041d4be6412883aa5ef131c2c652f5907e135a979d0ff01194bc64ad808ca5df12dc85052eda20e1f82975c4c1031e0292974c003257d1f4e3e987d8a5cf10845c852e5803201f2971c563038d4b863c48834921312fc22d8d85121210f2878c1b921e14b1e35b92c6a5bf07dc21e87d305194b76001806ca5b706140ed52d588b64b528dbc143236d44b6896820ea2930f648a452d984a60bea96bd1e9037602b296ad1290b76481a969c035095a4a42968c5bb087d4b3e02684bf01414b3623a807ea597155c47952c986ae071a963c225119547de23691f6a52311a494852c588d2269a8a1d14307de1ed2961c2b705154b0615b92bf8c3e0a3293fc16b24fe059a13ec27f045d046e08d827ca57b0d8c35d52a3a5462f6295dc1f70e914ae640d881f0f221dc4070800100d51bb605b929a87db1bb41f68e1aa56f0fdc17f52b587d605aa54dca871522113454d52b3853e025a4ecc04524f61da43b387a1220e276290bc42b009a061c3a49216a36b09cc8da52b1829604ec1ad52af8aae4ab6257856b0ade14442828b418dfa498c5a051e9815a47a489e52ab86ea0cb2954c6670c2d4a9e2869262a3d30fbc8f451178062015488b52a5818205aa951c1b72543127c0b586ef07254a7e22184450b96051294ec21b0055279e0c4854f13cd4a6e0c492998a9e0572103c2070e8d48ee0bd923b24f52126424867ca52f08e494ad1610e21213627485230a0224ec42652938d5e1b5c46552918a2e110a889c61f0522444c047528fa5120774946c6690f09377e0178ddea513130494449d9830e2764050528b816e0382944c18f01414a1e060802f0a26050c07844f78a4e13da942c04d097e061c0b89283a456028228dc4af0e06146c2b852818ae205ac93fc3eb105949f6022806aa4cb4994045527b824201aa90ac5af2429443615b81f7221949e60168094a4ef1d4c3a8438987120e2c13e40cf83ee0834067874aa4eb12cc939c29f013149c60ca88fea3ef12ac8fb521b8062486a937c4c1032a0292936c2150055079e0f3926b87c61072934c1b1098e45c2933c08d24cb238c21e52638c4e49863128696a4bf1adc198525d816e05d4489525b830a2f62447c88f0119202627c8439101203ca92cd1bb0d2e189c24f525784a601b292ac03d13a9177e25585dea4a725e403451e589824792928c0250459177e2ef91a0a49f096c91b9124a49b123c1c140f9916e4442079c0f9002203ca920c4af0bba173c920524b895e191c924c70323471bf48dd91a30d2d491e0d391daa48b0a6413c803b045a00940785243895e174c2e49241a37615bc2b586fd0f3948fe12d8950a47b0fa4416523ba34e022a91cd129246f469c04651e5832a0282447c88f0ee509be01f91e480ef09bc03b48918ef61dcc3a99107112147de2ea91f6a46b48ac44652338e8e240a918c5d5242148be2a285f50a8548b601f85df089148ae8848090a4531fcc388432b8ba60caa43ac4830922192a3f9c8750fe547c6056805b06b5479625585df23c91456214804708b61d5440f843a8a0f47c421d41458a0e145434b4137828a04da913c81f0342022a912c4570be5488e2eb822ca44319842eb864aa43f000c04f521d806e0a5c049521b84fe01da089c755103d043e08781130055486688380a0a42f1e0405052158de618d2053c0a722020a32909c5db242300e425891e4a41f07dc146518987ee4622906c7d50c3e0adc3fc80090519482e30f81f70eaa20d2904c61f0ff1481e8f8843ca40b120c04a520388b610ea900c14700fd1f6e3ed828c8e2707dc2dd828d0e2618c23edc7db106947fe42c8870a3fb0a1417f45e18ba2178434b51fb83321fea8edc0c102cd46fe254803d0a3211228c7c61f0fe945062a788fe9b0b011405049e1808a028a4cad107116122d606080f091630adc05248ab8b221bb41f683929153065448988a580020282451c003014d09be137828106b5226e0228773220e028a449c61f056e224605180030519223e883888d856e4442445c04510d70adc0514869861e463a0a0c02f02810436364810c90c712dc8df485d8852476a388c6bf13291b3e04191408bd31afc2f445e78d7e179a21dc429087510fe214843e887b10a421e45238d82148a123c6c1048d1aee35d86ce8da31aec36845258d82149235ec6bd0e211c3e35e870e889f10ac227445588561152229c42b08a50c6e182831a863f0c1418f445188561142416c30f1b09204e4f0877f896e1dfa3e8c8130fa1203e44d882c8ecb226c3b2476191361d823aac80f0ea92036407880c8fb7203c3ed47c5901e1f123c4c80f0f111fe645287f88e93) (ReplayFast.packedGroup 6 0x44363b391070ed21f548865441856e442c435528f831e4a3aa19c473094e4e829b1c05523ea4d8c9fa52bd83ca0dea91ec3bb24791fc6a1987f1257950fe06081648a5314a42c646fb8dba1beaa1ec57d025d50ee35c80ed255550e634e86bb86da1aea3cbc51306590f5e08a81c886cf03fc1b3879707ad50de29e80ee8fff040409547e98ffe1fa21cbc39707d20be2a1ac69b0d7550ce350831aa8630dc4a17c6b311950086010800f261309dc116486590ca022a8dcd137220a0a3c145847f23710126024881091c7023447192d0a1f743ec10849d5a612023236fc00f003e275235ec6df0d79508e1b986b704420cba3b2d42302b90126024804b0ec950b627c80b701c950ae1bb832ca8530f0c2b8542782f20e1404883b11dc73b8c3bc542583ee0832a11c479014121f643e8632a8431dac034541f8e121932a0ec61f1399506e8a887fc91cf23a4473802aa3f3069c8fc80950032120c056536387de4d8aa0cc5130a85505e05292ed05c150569788862a8271c1c34b54118aae130c2c8540fa20e21aaa06c86b270b441c9c2539189824e42a05c2b710d64bb416f509b8242426a8e7c037239d50260db80c12541473e15080968f1b02dc3c687a1100e03840b083af09f2473a9fbc04708ba4fdc4315163898e06c48b1540786ea0ca2101c203005550161c28290a8070a6c2f053b993c208dc02280a100d603fc1ef93b8a80301240c580a0a7ff050c03f5219a43201aa9fed0bf0b2a431a8cac00d23294fee0d78270a7f312ec02284d727ef4bfc03653f580aa43e29f9c41703e1069606281a502cd4fc61b98328a7df17742e78696a7db12e426c4e719ce2135a9f5c4b92181075e25b81d6a64b121c99244478066111a2f4c2390b4a17a29f4c18d1b094dbe25f936ea7cf1294384864f0ade17742e791baa34312848d04327845a08ac10083270d2d4f9630f838509021fdc3d2875302c200149a853e38fb220743a9898f0b7607dc30f913126a218d418a83810de60f329f0c4b3054e02629efc3ff05c54f7632c861f09b24f6e43e8630a7b3117c21d53d78f6a450e8a19362a7ab11a42878a988c3b169430e91ff11bd4dbe4109107009a4d6c050851d26dd4f4e25184dca7a312bc24c86390ae14f3e02384528c5f1bcc31753cda37615a29e5c77100dd1e3e379894c8cdb19b43c78fa4a68313e499051498bae1922149c2b50525104e2098275060119b625b8f9c8a07452414844ff8a0619b427f433586c24d02097c107048d04a6097833502514f262539278a78f12b422153bd8116256c9bd5041a77a41042ca903aa78b22a43b953c3898614aa9e0c1b902d94efe0dc92f6a77b166c2cc90dea777117c02284bb0ee61ddc883876b01460284036938b01fe0f7c11b93b986d6268a98bd31700d504360868540a76f011c22d806aa76b09e411551af807646bc11853b384c2231e46386d0863f08dc18f53b189d214029d7c3e506f50c7e13087ef063d257e4af808aa75b196c26d4979808a12ec6c2897927154eae2c1841f820e21321bdc37b083d4ea64da8880a74f1b444198896a74b082c1d953a388be13529d0c4c309bd124e1bd8493083d4e7e2548448a73b0ffc440539b807603d4012822ea733165c9a55397897e4d6a9cac4bb09a94e4e38190eea72306546c24d138302024254cc4a908812a3e5438a8f08722a622f0c4b101310e962f0803f08910e761d2839d07422d525aec045243201b25a9c30d0626071256dc0b7270605821d2cadb16a60e945ae4c9199220c64689538fa40e4e2a9c0c0ed27014e3628c803d01ed4e2e22f806aa71312ec051497d808a25f4051538798ba01145fc5385906e135a454d105220e1304454483d8f4a20f26e4c045009a3722088c11100554e0e3d2877901214e0635c832e8f97011404f43d587aa0b5411b87caa6ff12ec26b537d92ce135a9a6d34d09ad4af635092bca6f712dc26b5379808a01b29bbc65926754bd6170809b136a4bd29bad10312254dce8e9807ca6e3196426c4865808a21929b7c1850b194db63bb915126d710ec9b4c4f90ad915ce02684528adb15b42438572a6cf129c04a521f856e0b843f187e10faa441c90f92be93b305bc4ec536582e2023a9b1c07900f6090c9585361805a4aca9afc4c509bd4d7620b82fca6b7013422853598ac606ac2c65357834e47d29aac95b09b14d4e3bd808ca6a3187c148534f808e11429a6c9670875481601692050f691f2e1b287caa56712cc95946518bf208b2324c649091219423e5c2670f96102a373c0ff03a204b2372c6e50dce127a9a5c45909a94d2621884a9093d4d1e258856a8e9b10a422f874ca68b128c27153438d421b42204c3f11c3d0f5e1eb8408a683036c095533f88f620ec26b533d8cb2218a99dc4bb09ae1e2405147198dc61c6299cc65f094a1372970c1950a9e4b8405052978eee46948a887d9252e10f299bc47b0c614cd697c886292171bcc2b448898ad615cc2a586f30fea242a367c0370d9d197632e888907f30fe442793338bce19dc29153318b3642aa4c5c98b0b160fcc70d532fa4ea42a2996c1f703fb07f40fd87c8a52f011c3b4882300d601b4229836b252d4cae8ff8710a65313a4280884310de1c423f7c7cd0fdd4ad695a91da8f9309843e485c083af011c91d84290ed2208c41c806b08a2)) (q (ReplayFast.packedGroup 6 0x4294a758cf680a701dc695833b061619d419c866f060e0c2418286290852112c0298d3f011a1dec3b991a5101644143a38839292632bca5a816107520ec423c84010df2135c8e388ad08be1d8269fc30b060e32fca5a808b0ee644140b08479238e3552029c07708960c1c182814f1a7e014c046877b1016524c643818119270ea42008d0880a734ac19d8339066e10a46758c93133e05ec3bb8779234a48cc8af8669107236bc02990aa9a7f157425781b7818245d40b581b710d1112e69b8ce702fe339c04591a5107210a49198d4f1a7e166c9de844b26954fb62cb93ec92cf10ec4b384daa48f12bc38494e90c9d1ebe0bd916e8347121c24c864e80a7166c20284db09b2077c22c84b90346014c3d74c8f9976491c647549d860e0c24257949d0c955026042940922e953aea498ee3011953a630c949ba93652eaa73c661299d53969aa808aa9c7131c0d880b0a9c30c2c183817129bf4e0c0ad54dd864208aaa6dc0c102d9536635b88caa3e3265c8f854d78a0a15c2989c6c9022a0d6a6c4c6c7262501de03b830b061210a404687731b121d1a1d6c403075936266c480471819533627c94c1921a10faa44c4af26871c2484f4293898a11cc99c40778cc234ac9a194d71a564d0c5ef829318c60c2c181830908525264a44808d0b5e05e40c0817f0ee64c9462a8c5118ae1d1c0218076a687198414984af00c20b4c1998339060e0c14a1a828529820bec1808627058a0e4c5198a6314e6099c94994310fa229d453b88a126850a4e3308292a9971164a61937a85271c24257864d0c9212642d794cd2996010c1498c78a9af50d462d42938e1212bc326861909220c1c1848293227953063268307060a0a1491082fb06020b14a18882d14c5521e2389486a913022c3bd880b060e0c14a4c83b10b5e1bcc32452e1864a08aa94fc4c125c1485e25f921686cf11a494f41cf839e0d9a9c7c45f271d49c62a7927095b705d456d5435853253029adc47322411fc625f935a86c70d8c3f853438e6250d2986c6612619488614c9220a57b12cca4446bd87ca4af22b9c4bf0ae50f761ee86bca52300f4948455f86c64d0a27bc55f09ed535625892caa393472421e54d38962473aa18c3bf28614e061ba938098f334ac63c54d189221932a67c7090c9153363eb91511299532e214830b06121d1c40a894d929a10faa64c29d283d531ea6184d6a83f12bca0f54c58e8e1d9c03654c392ce10f2a60c2850cc200c42eb822d03fe0804a5fc4750bda1842a5ec61929770c1c1848290a9730f8c1bd54b7898644caa5ac17102f233aaa59c55d0add52c627c890b076152be2ae91f2a2df0c2c182916f01151e3e1d8878f01c952b620282e0a9571c24a4554a98ea64d42a4cc08d0ef61f0ca4c54a784fe01faa52c13f03d146de01791b6a4670c2c1849232a61300c498454a38352528620881eca93f117c8ef8c0c80ef03040b591db07d600bc09e81a500ed525e37986369a5734ac62094971b11527630c949b052152661848305042145be8b78776a92b47cc21d48eb885223aa3aac4bb08520c2c184804508be135c3aa884080171e4400551d985aa0ea2695cd2b23b2366404cc4a701314d4e25686cea3b334ac8ec804526a5476669591d926a730340168092a3b34d4c65484bb1a560c2c18491451ade10a422f87470e921d9c93d91d91a014d4e69592c3806a024a6d7c30b060a048406f4d2b86160c1c18492c31a8e34ac606804526a6310414f8daf26a21f5c3a5842b1b114d4e1858307061202343bd87730ea61d1c23e82909a574b0c6a383070612526462093531a560a64a4e5353a586351ca4c8c4126a64b0c6a394951b5e12bca4f8d5b060e0c2418287c30ea6202c1088291051616bc30c82b5060e0c1433086470de60eac1fb91fca92b0c2418294950ef61f0c10885af0b7635bc2548e90a92b4b0c6a394992929527e9618d47293231041838309053a52766d7935129371d4c9a95499860e0c241829361052e36bc695935129321f5c3df8210a93316bc2dd8d6f095a3a42a4bc04d08560c2c18489d4a9270c1c182817f292552560468c40a5870adc96187530f0e44446c4549387fe0ea2961c30706124b0aa48c0472715523e25b845d279d4d7e251935ea91b155c2b4548b8aba15c2a44c2a7012d521e252866309c1221e0178886a90b130c9e9548388e6520633284e4a8ff4ac403e45f380aa17caa3ec1af236951ee97884d8a8f300cc2369120a40b4bc49bf514380aa00b404a92050906450aa3bc4590fb1224e41b910710721f544495475a5d221aaa39c167091e02b2a38c7bf0fad51be2379338a8db482441c5133894a44caa35c04523b151a6074802aa89712e4a255467808a4a22a32c4c52689518e24f8b3d88662cf2951c011002a4a8aa30c4b1250303042ae928123b51bb60b786eca51705bc94553dba7b6218aa2fc25b27ed083e0348003041d468623391a0a5b30ad496c51a18bb64682a2ec25b1459516e2d78440a8b315741c15457807212aaa2ac5d527a9514e2339338895712ac23385d5088948b6255922ca8a3205440f9151220e1dc441d80a300da0b5c26b544f89624c8a896d12d0879510e12d80452885513612d93f8a897165c26a535b88b64d6a9e3c0390a1e4f1aa24c465134d511e26080a0a88b00d404b544380da) (q (ReplayFast.packedGroup 6 0x46423d4c4b70972390a3c7c29d299d1d8697884d68ebb117c22c8e108e9f41242ca90428df312bc92c4679895e191c33ac4990ad119be24194d08bbb530ca25444b89720f362a787f487570c948d7822b0232094c037433b824249ec19cc00101bd0cde3309148866709d4a6e4307828646441408305898e015496b415f8a9e06240af42c180aa00bc8904267861a0c3c1e641b586260c3c0b54183815a06d48f4405380a631e20b1c45909ad038e416816a80a710a4184830b011a1dcc3a380430ef61d4c029830705160ad487c405380a6038c046877b1016058c6ad86f3060e0c14a498cbb07620eac0c084011a1245646564163811a1dcc88284af06160c1ca4d847f1ab652cc66b817902c104b622c937a81c7014c071844b1b3210a4184830b011a1dcc3a38043260e469441c877b0ea60c1c148847b1b4e527c6dc859509a9038e04691a5107210a4184830b0ee61d1c3bd880b0ea6014c2578d2b06760ccc19c83370cde19e418383050c520a44145847b05821f7c3ee88570306038c096816309f21bcc13383b1284e05fc2b5855d195d099e9988cea830719d43378307060a33dc852817f07620ea420186f882c70234214830906161dcc3a3833b06660ce43378679060a4da4071412d89aa4e8c22c876081c702343bb91510ef61f0c99093d9087e11643a787cf10da099c10685c080a71774384805305460e642578d2b06160c1c184808d0ef61dcc3a9910529360a2c23f867b1b32038c0b08cd681c710a4184830b011a1dcc3a381cb06760ccc19c830726da115c22f84590ec21d743d48793025a038c65b8adb110d038e046936d056a10a4184830b0ee61d1c021877722be44141838305293210e4071818302c615bc0c2848f016517761858307011a1dcc882949b08fe17740b0867b19ad17761838053011a1dec3a98309095e1c2414582b50bba526c30c847f08520c2c3b987470086469441c91050f860a8c182867b129a1e3c32982d70c8e0834688817119c5253667b817119911e3e18583070ade123c2ab80b3030a058c65793ed199d19ee38484af29651776029829d1a8d01de26381b90159014e3c780531a56129403b8c5f0cf6318c5ef830329d202343bd8777101645444a6864f0b5e526421f8c5b09f217742e793cc929b0c1c18286f307561004640478f80ee34ac0298c5f0cf6318c63794e9011a1dec40584af0f1e32ec327864d0b5e194ca658c688f1f31bc046877722a2457c3bd880b010e15743c78c51250e2fac46493d9093e1ebe27c91ec8f1f0c2c183830503021e3a33dcd2b00a62f7c1818309060a12bc38487af18de15bc2b6849909f24f9c3278c5b0b5e19ea3d7c0531a561c243d78beb08be22b69b6808c8f5f014c69587af0e1212bc84f8c75296631542a784b906160c1c1848429011a2b6c3b9936d18a21d1c3fa8457027a00bc021861900fa507c2fe864e8f5f34ac0298c5700ee317ca758c63095e34ac029830b060e1c243d78c5502e222b23d7d48b09f2144c3d78c50875b024477183a8836f069c5ec819d803202b2029c053033a13140db830b060e0eb40568185034e335c6ad817929bd0eb618583090852010c4ea41b780a61314384877d0ada115c9a0419d80a60c1c182819d075a25340db808b0ef6202c58b85af293234520dbc4a5296a2acc6758caf030215740db8c86956716bca4c817f1a2925361d6819d00a612942628085060e0c144a6808b0ef6202c5598b17a926324a559c08b0ee644141858303060e2f8ca74864f0dfa1c0c59e849f0a9615740b08cbe929b01dc0ce805308420eb425284c5296a25346578ceb1a1215740c0840112aa5024643494d833a05fc6ad43ad833a014c03b8d3719ce05fc045877b0ea6202ca5e8c8f094a0c1c182864f0de60eb46a7419d80a612940ce85af0e125264421894d0bba173c559808b0ee61ddc8829151087e13e458b8709094a0c0c5f093cc962f13e41858307239a0582559c84319ae05c4680494d99c632dc0b894e1011606243bb8d2522a2155c4a648438e121294a59467ba25e10fa0cec0530e12197c324405380a616bc6908cdd1936072c02985af1a5619ec19d833306160ce419b866f06120c14214949924ce117c22c8d15011a1dcc3bb874722be45443b0875d087e1eb43c98843025a0674688817901be14020cec1cb029e069c0ce8b1715661adc09f92aa910f2fdc6458055110d34fe24c856e9937014c66e85af00ee323ca4c8d15011a1dec4058c9a9a2b175c68a4cdd80a616bc66e8d21a932175c6904cdd8b5e34ac33d833b06160ce43378307061210a4a4c8cdd011a1dcc3bb91050e8e454421f843d08be11643ae8d11108614040ba816108fe526a688c5d7196d33762d78709095e5334a454c9ba926175c6714c8f8b5e52642eb8d1080a701dc92384af00a6112c64790a5011a1dec3a9880b19ba456464d94af030245ba647c077248e014c22584af191e356c046877b0ea6202c66eccbb297a193a65dc307060a1bcc1d883ab02f2100466e4c8f80a612bc18383050aba4564647808d0ef6202c6548181296245ba647c55d248e12bc046877722a215ac27c843b08b23552225c4af06160c1c69b844b197605e4456c08b0ef61dcc3a9910502c211fca5d444b829e1574647818123e645ba029d247293a194c03b80531a8a) (ReplayFast.packedGroup 6 0x4ae4717532989621574a3f52b9840a4ca48454da79b4e407a415c82b0cf9369e71794d309625354a4993a320f63e0c090817d257213e4a27908b1fae524405b8769070a369aa49ce2f0aae12c441c881723e64f62a3fc90b0c6550a641d93a2a65320e440b843d10761dac41b8821008e4f3ca48806d22c31c4411c812722c1369e3d0878d03a6056a377c61f1b4d0e563778394a3ff133c8494d0580da16f49944d0182e61bd61c2815e899f1bd4a1484cf1a86404a443c17722b91bd644384cf2852196437a84d729a61f9a37ad4d30fce20e440b843d0b6216dc9ec8837104224b432c8d051a0240dc8138d1127ee4d3c9e7863309d21c4437a91fea8c3030c27b5429899e4112823c65b208d502612391770e214f5e06a820c899f133c44393d70cb2350ca04933d09b6166c8325409899e4f5c4438839102e4f6427c892d0cb2371c3799409107224b432c8dc70de6187c40b93d909f2350c25884290ae2152c3fc84b920e15026258948ca7af133c9eb8886a7f74b7410653d7a7ae512c9fd90eb29aa3eb29fdd3fb27b213e4a0453fb8242207c3b893fb00dd5026a25826d21d54fee12d9074a7cf0c6410653dda92201bc12d9060a7af20e440b93d909f220ec3b587bd20ea096c0fb820d00de0c5408c812101e63eb28e6c65927bd133e267865929a647343f384d6a67f08042d651cd899e221ca698659107224b46e386f30c3e205c9ec84f9096210a43f391cd0ff14ae695c93d8a5b71bcc6e34d11808e4cfa267d4d3110e3444a2590a921d60ffca6a8fad024205f49eb93dd0ece1db4410866903c6133c96d90d8a7bb0484a4890d8a7af218c86c4d119a223ebe32d90ee9a23221c41c881727b213e442087b90f42534c13693d71a2210142cd866708422ef2688d4d321d6165c7d78d112152301c80353d7a1d61bb4a279006a7a3094c11752f789f24e6a96dd34f292214743b692f70cd24b6a9d8c25710cd34962008d24909313a442493b0910f395c32c93d1110e135a9e8c8871072205c9e884f908754f4630f883908521fe42a586590c3e20e449686330de612c42b853cd81ee0094118536b81a21d1a99fc4b7107220dc41d881710421dac9ec843d279e4d3c03686a7047213a430e53319d4e350e32c8d428b0316043fc50f38d4e219e87988df10de219a952cd8125494c06955906aa5eb01548db52d79ab620723e9c7d31af94aae3ec8daf10394a967658d811c51220e441881ca53b16ec896525988ea09fc84e5251874e0d8a062c0c50055491e2dd91c8a38f0c34188822ea35f18643194c8f898e323a8ccc4752139323e23a8c8ea32312dc86c4133805e04cc05f80f0a2df196ca565143880a2ee2714ce291da909ee13d826b06b544be15a8d7ca24311d46ef4e299c523ab287cc22d045e0c941574ff190a6091a771c3ff25e938ce11785af223538a676282cd096e19640b18839125a187c31986f3102e4daa6f5c10b06b536e62cd85971da5361e23a947e980f06246034d7d8c3e483a6a1c7d90b76454499f91c89a3f12e42cb84d2986f0c940794c0782e63f7a601c4b91da10b361668c371806301c22d8d7c9807117c22c8c02986f0b34361868b0cfe1b1c22b8437186e30ec84e827f0bc6199c3064c3788ae116461b8d871a86427432c825304fe347c2dd9301223536be2dd8d5b931e187c6ad911a833b131c0dc819d02d9369e37b8632921f05bc4874d5b8ea61f0c97d82d7241d33762cd8e48859b0b3466e8c391aaa301422d8d7a9aab01540168d4f938649e266ec45708be116460786930d0e10dc0428055186a360c016909d137e09fc68e85e30b7623b2166c2cd19ba34223e2c61f25f61f1431a4d159a2a34dc82e92d11a8b13e41364d37a9aa3e5c7f7816f29a642941ff861f070a34948684d15898e06e4a278d1509f24b4482e4d258cae1bdc7f886329a43131c0dc8d14846708cc6284d158ac6534c4558cae841f048437687a70f461f0c3b5820e9a234664258855d258650a4a304d09a19e116c7274cf78a26534ca304ceb8a26518266ec45722863372389c61f0e25338e202859903bd337676582cd88be11641668e4699af0c641d9426d8962467a119c26d0465333e22f8e468f53101472442cd859a116422b84c7191e3b12166c45908be10dc66782cd0eba391471487a91c8619649f6883919ba335c70e4cdd8b2e16ec9ee4cd7925a196430f863329a638cc37b8e48999f332422b9142999311647624cbf8c3e112a65dc17d03c51e7e09086ed02de02dc3cf45878312153c2c34cb787fe0e145c54caf8aba05a2656c56329b5326e2dd863099270f9420d4c8f80aa00b49eb4c8b880a0b8a383cc870ad61c1c8dd4c878ade15b428891ba990305fc0ef4c758aba4a92637c40303bd31a60bf81811ed1318e0428055006226fa62fd0e31f4e1bb47ff4c5b844e4a7262bc22b125e0c02628c01124a12fde186831104612fae1c28ffc819305b418980c924c50e761ce8c9502ea33021e7c417079d2f8e24384990c992f8602e91e897bf069c0b447df853219842eb82791b1208ac18687de962f12bc559c64927a2193a4eac179030237aa434c1a70aba2f640b4801910d2253616281af0155221e25b8e4690af105c85547df90ea1f7c16182c523e20a0e20c828306011f7e89e80b105f6016c9fd47dd827a))))) (q (q (q (ReplayFast.packedGroup 6 0x384422b84590172333c0a3807f04a6051c02a808d0ef626d416f82b5015606bc0d682871b1630fa05cc0b900de464404691a510721dec4c78e1108b2117c3d48e1d0b764cdc41584d88f5302e4708806f2322117c22c808d234a20e43ae93ed1c86131c3bd89b5131e20ac26c847b0fce18c42d787a905c20b8c15a8253227a003400d9195045e0ef453d482b88b2117c66e46db828630da05cc0b900de02348d288391c22116436d9033097213642ca90388db702348d2883908b24fb486a40b980de4644046877b1b5e384422c80b920c513360a185130a9102e67088459206e015490d8143023201bc7089191011a1dec4c787790cd2131c3bb915f0ea602e423d84cd0cda18c40bd843903ba03840c280051b4e02c205cc0552436050c08c806f1c2211648c88575011a1ddc8af877b131e1dcc214861f2936371c88d87f51b1a3e7435186db087216c40bd80e1017202dc41551919c22116481a806f011a469441c919109b247fe2cd90da9c2338448498d1500de38448ff8760a2a712e41f4510f896e4a5a708c06f22a6443a66eccdd1c21491e1b8835aa3f316bc93351538cb2023499091a509f220e426b8d251375443e86c806f1f5e08ca878c65b21c7166c26d4d378062443a444c17102ea3daa1f4c59712c508ce978937a80df01bc69b845707d222241198d08a147116c8674dfb806217ca67bccf723f134de1f48d37006e37ec1199301211940fe09f80ee9bf708cc8724d379f660fa2688c8ab02d92dbe26381b101650fa6765823384660fa422c845f1f6600b47234889805a17ca1f4c06f046622245b78d111f66003401b8cf7260e187c84884b908523f5c1f490509a2b195484a4d1196de19642148d110972135c41c881727b213e4904854b268d34465b78d431f66003401b930720e12dbe8498faf16dd33de0068011034e51ca5b7cfb3006e003498390eb0972135c41c881727b213e441d876b0bc20aac2b683c103e204649ee4b6b856a1f4a444c06f04662224717806f16d608ca444c88916de2dac32c8fb3006e187c9238e1c91132dbc5b584b71f6600440068037260e39542588abb0cb210a430f8889248e13e46fd843b079a20525f5c6c90d8a163a5b7cb6b1cad2db6379936896d700b45b4c4750be508ce66482331d590fa62a7941b0fb10d860238b6884670d840378ed504660fa4021865909ae006455d8b6b1d8a20dc410934f0d8210a47438c411a220f325b5cec50cb2135c41d876b1072205c21e93d9106e20845b4cb6900d908ce998823307d312dc76242338cb2135c5b58b6f1072205c21e85af27b213e46238c4316da3a1c0d3855d034a2f7c5ec856d07d248f41194b6d907210a45b64b6f96d6196426b8839102e4f6427c8b6f08522db47434b6f834e47b40594b6d8a9e48225b5c65909ae20dc4108ed1135e14749a78ec496d34d3c22994910202502258cd46d09ad2b1621492089577069c5ec436186c237322a3d43b065a133e359856c86c301bc0a38ed50cb201542678beb056646dc23a8ac500fe2db45b48abb06c20a1c13986070bfa151c5b78b6b0d921a7436885bb113e30ac3cd89970dce2c625f5c4cf00de051c76a81e903e210540d681af028e49a421b847500fe09cc5f58c3f0d0e1a4c6158c4b0bc616ec2ca8bd2987f09cc23a91b5262630f6361854697d730fc61e899696af50bc0794ac588ea01fc5ab82870651133e03782cd80aa051c90d406f859a4a94267806f28fd2ad6090831902fa2b14898481982e6048418c881880df01bc84647b3887a454c31a478d88f2154c995845280df01bc81e476d82e62ad2037ce4f21ca01bc69b906a80df1e3403790e529a61ecc3b4876d0cd2205c21d84f90f4242941ff803519ee34547fe818902e62fac94d47b39c9e01bc872878d29a61eca406c3b3101a207a3d9d0a5006a144c67b8d151ffa0ffc0c4854f02e61ecc08c80f301e20c5405a815d0f4e202c1d98d258de615b268ad0a51ff205cc30f83851a4a438a3c6ce4f00de439469b8d15214a0ffc69090671ee604840be878d1f8e40fc3b48817087613e4a27503f9ee649ec023905c8f67062403581db00021ecc3d0929a9a4300dc3db4d159a6e534c8354c078cae371a5f5c1db016a3dba562c00501bd2ad660387b30f421bd2558c0b524b51e360c490a30dd901be03790e50f1a53547b4478d956234843c68fb895634aac807478da9a6429430f838502ee349481f406f9c9e439469b84c700de1e347e381b90ac643c47b98121289e16342968531156a2b140e68ab08f1b01bc8728e4f29aa345440f87711a422fac7ac406f9c9e439469b94d50f1a01bc7b94d378fb216ec12d881f225a1dc496e406f8242345440f877124f601bc023825b20b934566a2843a825f214c097478da9a642940b9878d0c3e0e146928fa68f1b053c3c6881f0ee22fae93d80471a6d1e3609094d3214a05cc1ff814f09623454023927b0ed22fac3c6547f899e3b2aa30c3e70e354ae6035806d0232094c9cd45098a12518261bc513186d38a636b860e9b4f0ad495f44cfa54a0b3471484cf1b4e47fe25b908a9b4f133c8ff8da72926407c95c947ea927524c80f537da6fa1f62a49ce2f20a21f64a6a881f1f061dc4090949121154ae641c88170fb241426d3c4cf203e133c6d392b928ff512c84852b9899e) (ReplayFast.packedGroup 6 0x1bdc8fec4030765438e32a8de896e31954871489b8976226c04640afa3be4d1c5b880af1a1343a422f8e5a96e3477c5b84b7fa66247f25b8d34716e12dee410934e96e302bc1698e5b21d20234594d10f21b921a62a5816c8e3706dc2418868815f4d1c8ef80af1a124cdc0574333852a0cca05fd4e3058a06c45f5930700ba131ca4940afa8e609e405f8b7128da02bc14a90a50dee187c3d985af0e36194c95b8d890b0b366c2c2471b8c3e1bdca3f89cc815f09e405f80af0ca646dc17d90a5056a240c6cd8d9f0b0b47ac7fe40af817e09e430f8b29085247242d785b704560c3438d8d9f28fe47ac05780911ffa3e943b9854f079a161447f4b71817e51cc13c8b2921c2195405f947304f22ca44098760965306c4a71949905ce07b238dc279040a0b4c8ca894d0e362dc45948b7f0be218145bd8b8104724ece1b693b2a9334c1c0d884c729c6003400d805d17d60b14114830d292704e48f88419264d51ce42e9472a8ff366c6cf80af23d63e940ba8ffca8e741ac8318655046551b632a92dca83716ec3d9536988e6139296ec4b90ec1134e2ca84d2817f4d1c05f499199b2336c1ad40bf817e115c4c8936925ba34229b4c0bf266f116422f91df1c8d26464c8861f20d616ec979808d0c6a1ddc379915126d210fa4c8c0bf08be4c7c2dd91df1cb6187c046865513214c7e8ef8e22a433178c30951d1894615ba8b9c6f70c6d44d602292189b7b3bd40ba8ee49a67396c9ee8e4e9a5f3fc443b4b57861a0c3c1e240bfa68e02fc8b98b5703960b4c8ef9337011a12ec3b9877710ba441c3b58e251a6634bc022930100da27849dd80a1023a47425abc0bf22e64f74890480d827e144c5ab875683df0c6440640bfa68e45cc05f8653240a43a48ef8653240a07bc85293f302324c0472741ef8ca6036e37b92f6817f477c13c91b722e6072c05f90e921560234902877b24ce4c84316880b18f236f472d9301277607bc0c080db07ee0eca05fd1df04f246dc8b993dd214a1bdc89a813f0076456c289886d116a07a48f680f307ee104405f81c9062a155c046877b0ee6202c9b783b302f23fba89ac6f727ba393c046930103de4c843bd83f710163e940c0913481c700440714df39f2e37cc25f931ea813155c9b753dd8caa481295bc179256d45ce8b993478cca461a989c13d010145ce7a1917323be4c4c32a9347239216ec78d52ef8b76220c3ec5173a2e6194c9778f42a7071bdc0c089cca5df08cc79d517384f246dc8b98f42a56f02443bd880b12060e1415a92b7075d45ce7a6865522e64bba9b5c0c110d94bbe9778760a68f11ec3b0533790ba41b2998c2fb082e0ac2989cde91e3a16ec3a65297897e4a5a980c08d234e49f297bc08d0ef6263c6e352e9852a4b828dbc417236d45ce8b98760a5bb09dc90052aba55607c20f7c08d008a1dcc3bb91070ed601ac036811904a607ba955c10b03d92246448808ca54b02343bd87730ea6441c97480a2a36f0a5418045a98c2e18542d485e283df07bc17f8185056a1f2a8d5c18503d5464625e929692070e140bc91b91205459640b949489c7123424284e29cdf15a43cec5110f3938760b8818919c5369e1928e6e9b3305d40454d37887a10ec2d792f68fcf40ec2dd900e817311d469b406f817201bc846478d8286486a3acc51301e51d5e289856c82c307b40a0c3e1077220b2037c0b9219e05046d381cb00de387404687770ed602e422d92d5008e01ac08c81610fce41aa1c4c12b0eae1e520b0ce1d00de050422d92670b6216dc04687770ed6449c12b825f25aa369c3b980b920d601bc22d932109f2011c03591271042441405c808908523e943d784fb01a2047406c81f31b3236742d782530eb2004455d8ffd07121e340b04141817205047274da780de38740a080b91b4e3424890c85d20d543e60c280aa9b4f02e4867806f0172050470e8e4f011202343bb876b0ef61d4c22d8047224e499c99082530b5e13e4890803b21f24ae40f9801b04320c941918da7015628fc16a8c931489448622d8047207a40ce91d8fa49f5f04fc2b681eb286203ca5efc55d17bd363636b837e8fcf01bc04687770ed61dcc410803b019a0224214845b008e449c933932100d6094c12f85af09f24e6c87c832503e61f9c3a3845301fa4592436c13f0a2603c23d7d36b00d51d66116822f055e0f0c2b645f3897a0f320d7c5a50d4e17043ac886c828305040a38055017201bc70e84751a6e46dc2f9807f00221ebc0d781ad1b3636323d7d171091e41ac7d285bb1f5e02443bb91510f5e10fa7d7c17502ce3ff26c6c287028e30fa0edc171270636320a0c0b9207a01bc05c8e1d011a1de40a081db028604643348fa502f643a42cc840503c5326e21a82010055076e03780550172486c04681db0ef507862cc840503c1243e18680f483b736bc835414180de02e470e8141011a1dec4da90e1098e02c415a90e9037b195ca56414180de02343bc8669017206140a08119028606ec0ed8405017243a20ddc17b02e23e840dc8f58828311d470e8055017243840dd81bd121e366c6cf8fa502824482487c06f00aa486c0c280b9037241ac0468773220a1dec4c78ffd121e11fc8d58c9a9c3b02e48724e11a37605b26c6c171253502e605c8e11199f116484540b9817220ae32c8fae8f53165472d40b980de)) (q (ReplayFast.packedGroup 6 0x4eea1d8c40b0761268e23784c309ba121c9b78e44881719945a143d581fe0f7c4d143b1969e033400d83b107aa393470a808d0976258c3b987772642165c883882122a2500421e86a7109a4e5c72243d5819a006c046877722a210f41ea874d21c90f5667d87e719fe4eea1d8cc69003634ca024c20b274a0ec41ea83d306ca102c02480a29a674c8427c808d0ee6441c7d78185259e3912634c01b26020234022877726421dac9bc877722a210f4353836b09f21dcc08c81cb019a10a40798c6920d208243a384ed01fa0e22634c773220e31a2687c4bb23560282634c4bb26da0284a1891aa969f006c7a44b4d898244d25a1c46f0a262ca68f693d2921f39642cd93948f674dfc32987b290a31c24257864e8f674de496c89e087fb198443a436f969a2d3c3968b42863b1c2458b4317831e4b3a0c6d1072571006e00d948303190be617d94b90601063600d831d26620632131c4750c21063600d831d050a02bc17c8b290f66243c85280910eee454421e85af0b6e10ec3b98821220e0814030842905a63d0c6998475219e12fc0268573272e4b3c8889401251248cc2f286bf047e2134123818d0c26214442a86cb0f9a1fec131831707fa048c1b74b678ae64e5c9679111047e237c8bb943c8f67006c14287b3011a499c3b991a50b5e208441c8b71266e481432984750c2217942b990dc9653006c56fc285124b11d49ff47b3815e3c2c9ee9048863b2ca43d987d90b76207c0d0809102f605c40bf831c8f67006c23a87b3124a131433293d2924b41ac594885d011a469441c946c921f31a485247e9811a469441c8963272a12dc78a43ab8626243a17cc01b05f24cc43f483ab00360be41cc8925087a207c0d0809102f605c456f8b67098a199423993d296cf0c747b94adf80364bd417c49258b76006ca41906b0fd30eac00d828510ba023493391a50b5e20e45b89077052a4ba481890dd0ca608ca1d5c01b05f24cc459442f98f660a5400d827700620be41d592670b5e4654974935b0fd224947d247e9803609dc14a92670b5e02348d288390ee6441c2db93212896481425d8653280224948ca884d08ea486c30b853716cd0eae3d9801b052a0eaca4182f9011a469441c87e9124b05ec23a8ade8fd33b945b88eea85f31ecc3f491f90036520c00d803104ee0a5411681f3015e02343bd8753257e0ad481e801b04ee0a54018822d03fe465411480af240a4f743298d0f05f210346c347e9815e3c2a1d5c3ab0f650c7621e881d0ea61f0c18e47b38036520c9e6431d8fa6187c0fb92fb0f6644c49a886a506be0c7436e83d90fd22492a39c6c70d8618529e6c85d20d602348d2883910ba4f34a36cb7120ed4f36057885d1dfa403c9ee9014a66311d488b4229861a0c4411452b9a2ea0614967529788e24ffa8c8c471274137ce21e843b0b5e13e48c843ab84f237ca00dc3ab2066006a923c18711fd464601d8295064a4f321d5d19104f2006c33283ab1bce499c04685af0ee6208423786110bca15cc723519187562174711505f9b12417a890c46f2909417e44d822ea06316bc5288c570c5a29521d5c01b20660eaa7ccc46f26bd0eae81882790036199404687731042441c93385af20be11bc30885e5075644840228573251248eca428f98a2433ba491d80471e7511563329344875740c413c92670b5e006c332846f0c22179482f808d0eee1dac3b988210ef6202c99084f907561154022857325720c5486e90a102fe4cc222ad2670b5e09e40469321019a199423786110bca16dc16987770ed61dcc4108f3b008e11548c8806b221f0404426505f84f21994046877310424c8427c92670b5e02bc23786110bca417c2b99036a0bf1ddc3b58773104202bc781804708aa4714035503180361994a329030a0671994a3250318036023493385af165219943bb876b0ee62084883885d20620114944806d04a611bc30885e50ae6521482f503190ba3c6a594c85d015e404a44dc30d248d0eae14a83aa8e9b02348d288390ee6441c25d9301067736140e893948377147422a401b9652393c594889b0e9a2ca4818910f037609e4046877b1016499c2d784c7067602cc006801b232a08bc14a8315214a05fc99890e886771d34818808d221e2ca40dd877b0ea60ad419d90a50c3e240c95f828f1ffa000c1c08cad20650cee13c808d0eee457c3b592670b5e0cea0ddc1bb1137023416990e12322433a19dc29525d208ac18a889b1f4906ee93385af011a1dcc88287770ed6457c0dc81850ef61d4c0dd90a5106a3ff20ddc57504f20a54974822b03760c5419d8fa4a21f2174594906aa0632ca4699c0af20792ca65948d33011a469441c8b711cb5386632a8e189be747e49744d33965202bc70b4b299a6602348d2883916e20b4c5944d33811a0b4c88780af206d20d60bc8834913705ec19d4835870a4d44002815a8e9b1d34727874d05a63d0c0229301011a499c08c877b0eee16bc405876b22a201b41299121106a48ec94b8df325d234dc852831502fe4cc48684835811a02bc169929720610d8e38e83628e9b1d3469980af0e9a375404691a510722dc46f4474d85a610a442e93370976011444d874d2602023490293dd12c625441b58773034218ac11b8261220e20d43e780a110c215e40e8859ea66f02348d28839015e3c2c5b88f4ca663) (ReplayFast.packedGroup 6 0x6ee09f8c3682b7128c2ae88f2825f10f421d85af09f22c5a024c12f0cc206ec9b483fd03fa06ec097815b0fd250d4142866105a602343bb9151087a16bc3c78049214a11d430b929320d60c645334049811a1ddc8a8843d0b5e469441c915f0ee6441c3bd880b264213e40298501097648149ca86790de61c0c198804902f6166c855906506320ecc0e981d906720282024c47509760184811818120260c641d98b3b0e86343402447e987fa07f40ad8fa5011a469441c8501272a3d9c2cd8f9e8deb0a644524671896e4d2a0fec1bb025e056c0fe43fda3be06ea0fed1f9286a19843c7828523be1bd423a867101221ddc8a8843b09f21dec40586790de60ff40fe8f171e8a3c1418c91fc83fb19c4048877722a210ec27c86790de618442f2915f0ee620843bd880b1e1607f42cd8f1d1e7a0c6425b8453076600040ec80de83fb07f43f443fda14a3c0478883fd21551bd67728edb1dba11d477583fd8b3607f630b8b4b17a64a4c1058bac837704bc37a81bb1c9e07f40dd808d0eee454421e932102b6006c21482d3121e3e920fec1bb011a1ddc8a8843d0ed64c843b9815b003610a41698ee51bc23cd43538047224a1ebc03581f703f906ee097805302b6006c1698a4707fa06ec04691a510724e54902877722a210f42d7877b10164c8427c86610cf21bcc6fb8c57053238dc0c08e5b1c461d0c66b4c57895e2d3e992856a837702343bb9151087a4c84214890f03750ff66f38b4f148e04bc1fe812f264202343bb876b148e2d3c62b829922be1dec3e1877308523ca478d81f706321ebc031c20d0002018c06f4c5783023ca21fec4af011a1ddc8a8843d0b5e4c8427c866107fa4c943258f29092e060467d4b4f82b63ba2523c08d0eee454421e85af025e0a74a73490f8d4e02343bb876b18d21dca452c66104f2175c62b83368ce305ec0c08f00825f04bca418b4f0ce2229448749a3948e0bcc53c490f80364392452c01b0976258c28091ff206919c68ef812f82b6006c3388ca5025e37d470a899f0ee646948838839121e393433289a31c8a0c5c729412f82b619c4652801b08520b4c0229301011a4c843b98777220e20843b5915100da10f41b586a7114a32840978f9a994b006c7738de51e1248ec0238f388ce34d1c0ad8b4f003610a4169808d26421dcc3bb876b22a210f435386711c9a3e8c634d301008a4de41b588a48ce3072c00d82d30a02391404693210eee454421e86a70ed61dcc2149301008a4de41b58671114b4cb43d74671994232949dd41fd824a07f21eac8170763036421d433f8cc64da219ec3851e0d056e6f1815a863f130ca04415b87621bd40ad412fa6f20dac02284bf0fe24f3c96791110d82040411c83df063e0cfc944812e83771d340dd431f86d601144f080a1046e0f520ddd321011a1ddc8a8843d0d4e1dac980937918d20dac19e86710711056e0dd83b1206247e47938661019a02241f58cb3214a3a0c046877b0ee61ddc3a9880b220e4414410876b22a210f421d831f1c0a384c1c281871e0e22940ad431f89f219849bc867904a64c041b580450d4e42940448e830cc20b4c3798bd719ba047c944884d272e33bc0e881d90f964e9418f83b299df29c452691970532100c9d2905c99bb4adc7dc4cb38cc2014c04684bb0a021ddc4b193210ed613e433c86f319de32cc129937919b932ce25d8963196637e42cd92b71c1937e695b8df8996731a43a692b7196533be855859b1c1e33bc9dd5025a156166c2ca9024a06347e41d88f270cc20fac046877722a210ec27c84af233e04fc922880d12d23eba793c4af0cc20a743848be3268215c20ddcde303753c362d7912c9e0f11e423d919a9e071ef41064de3a64213e4142802f0286472a6eac1f7280934ce2ca896283770ec437a81ba99ff11bc26193388deb19848c341bb8762198404687730eee46948829151107210f42d7878f037634cc7868cff02fe37541f586f52896075c6f146f59e7e1bd477a43eb895e31d48ba83eb15bd375679a944b1e6d33fe7828dd51e063c1c25b8cfe9e1b12bc99084f9233d38d62cd89629a6f166c8d84d339bb6429478081d71e4933fe9d185951e1933ee257857113fa22f431d849e83771984046877722a210f42d7878f0ed61dcc410932109f233ec0dd8bef17da37846f484b70c16258c8f68595255e378a0ddc6610f1e011c892806b04a6046492280f32526183c2f281bb0a8933ee2578c6b18da04fc305924523da15ac7d7880d255e15744b44adf8f1e0e4c41686270c8d211e6358c6d0d2d0ec656f83b08b8316bc8eb4501811a1ddc8a8843d234a20e43b98821220e4c845b393948817441c4108b6687630ec467d840b0a0209e400d8e4d011a12ec3bb89632642454421e85af25d238d427c85c11c2a166c72c45c1807604fc45a856d1a6e38242d3c6f3062a509a280c01b05a64c049908429011a1dcc02282050eee1dac9bc9151087a0dac35381fd0e8e13b43bd8753019a14041b581fd108e216c3e685c104c2169c11b828c99f70ec413c801b1bca33ec332808d0ee61ddc410915108de10f42d786110bca4f4c25a93cf1e7133ee00d8de5076209e47a0808d0eee46948a8843d0b5e4ba47938cfb1e12075c79c4cfb811a1ddc8a8932109f200ec09f87571a6e22d43798315284e3bda634c08d0e9a))) (q (q (ReplayFast.packedGroup 6 0x143ca46862f153115563fd85549843116400d4509810a131c2ab8f610a112d0613c82288a13155c25785130a1252343818b40983f011c43192ff24f52dae8ab8e3c96af0a7c520498b88ae4f1a03bc4c700ee06e400c8d108a8f0dd42a345278922149c4c54b4ba46e01aa2a6c54d0a452c5e41c883b234a205c3b5808b27b20364a48490ba376242a576c5db27a92ad622c8ab495bf011c22c8839106e20ec40b88210ed610f4a47806d0b5e1794129860e956b1dd40eb462f8b5e18ba544c4690c21291e05b930a946f004427b49f1a91a13dc1ce49d58b5e4f524aec29d0baa539a4a7c45d25f9243e22d92fc8017002c0c148f39482501c4f848a5896202143db855d25451f9e1b682608f6b1f6440d87910b762ad237ac6b30661042e998810b015235d402a9478821702a402a8085021622246b8430786320e14576410b80aa51e405487b51f26478c085914d1d75042e054902d060e4304017810b0dea42ea085c10b22a51ed605487b51b023aea3dac0a920b61ed48fa8185114a40b493493570fce4302452c17b01524fd415a84c501221dec3a98d7d290e43123dac0a920b61ed485d47e7a2823faa3dac0a90f6a477c81647b5815201540bd899f0ef61dcc3bc91a50ea6441433488390fce430426380770f6a02b47f582b5030a3d3c23f920e8fcf01542cb93ed2896194c22b82850fce01fc08c92b103ba0b0c87c4889886200cc4df487f834e02b4247816c8e2f06148a046f588e24d8a286c59b09b10ee64a7820b12b90c16347870a830705f418c80de82970c6410840dd83020c6487d809081534cc405480dd02963a9a054c0a902970a148cc40a98296520c06e8ecb0152115c8de40a981ba49a476880a91daa10a402a87d9102a2dac05581a7197e3a1a0a5d48301ba3b2c0c180dd01523b543ec91511076037474c80a91daa310c623828508ea01fc0a583051da2347c160c6551db102a68ef80a88523308460f835a850300c411440a9a5ea02a2085c457058102a6054810b0f6a0b0c2578457050a1984a3988a500fe46b414e87090a7a0a42085c0a908ae124433094c9114a015408580aa83073324765410b88ae0a14330807f05fe532435e40a98dea042c9b080dd00aa02a46178c2b0772060c140814b25990ee62488055050a198423a94c90a1a01fa054c0a90f6a0b1416182b526c20374142866108ea01fca3992b10d260ee443f85af0e2d02a608584910cc2532414287e7095e4d8406e805511120b0c38b85af1b122b7c05480110626361a444c4910cc2532414287e705fe11d41bd807e82174d8406e810b1d4e19843da82b510fe11d4452487fa9921e3c30c85af25bd042e263849100aa0a1433094c90fce11d4452807f021602aa3f3c055058a02ac1f282fe8e2f07dc8988e7906323aca06ed48301b91c06238935e881b36c46d9835a87d315142ac852a84a31b242a2413b895e467a054c48f015205b2085c10b0385037623a91df050a01fc88b80dd003610dc12882c3058a04ec330947325621a4c8fc83b9a1ea184209dc07f02764ac418686870d2634a42f18a89146e082c5334251850a01fc02a80ab04a2198417d82ff053a1af2128c0dd0036015489e84c7096a0b041288fa31ed60fa47d44251886e445c142813b01ba006c02a913d098e12d403f8119224641140bd8091234a20e41dc840d04a241a49cc906e881b015489e84c702f602448d28839081a12d405592b107ca0bfc329876121c910366d2944b1b2d09460bd80910eee454421e915f0ee6208412885e508a6000406f820b146d0ee6866944b21a5037622b948101b90e76380941281bb115c142807f073a037414e866128e60bec16191ad0a7a0bde257870905232f8c2b440dd88ae0a1403f839d222e10dc06e82c3058a04ec95886870d2643d42f1861105d20bbc5ab413b8d861b1c33f868b2431037622b828500fe04ec1ce805500f600448ef913d0156120c24784c701ba10340e1816b077215ba06ec457073a015489e84c7091e120c25a828500fe01ec00882c123be445c17b82ff0ca60e643fb80dd08b20a442b584f9270214f438b4291852205ec0b88f568e2f02443bb915113f62804509843f04161c5a06ec56f0de6037404887e711e61dec3b9898f220a371c8208c5e8fef05ac1dd94b285233edc0ba8f6681bb10a4444906b0b7618dc43d887f131e44dc3df91510c3e07dc96887f7052208440a980dd1eb122264448ffa91e702443bd877326aa263c88287e71b8e3fec7d186ed21bd1f9e3f391e120750e76479845700aa0a1403f814b0276243c16182c5073a02b4523868922d90e76487845723be0a1403f82c50112445c47982b113aa0bbc160814b065204ec02a807b002202a45a58b17084a0e740e183050aae3d8258bc055162d2d2e04482b113f92cee81290a4962f15740b581b507261a248f4490f88ae0a1403f88f3222e022402a890f0155291e247848323da460c2b749d586f60c02487c6bd05620bda479c66108ae0a1403f91df00aa143628688a5850a1984a39807f05860b148d692b10a7a1a4c1bd90f506021844322856c8a1b02ac9d782fe8187143406180f08fd327546ff81751bdd0ff63848756871f11fc1484339808a49ea13ad2e302d507f6251831f102a52520ecc1951f51074e13a826906b506a60d4838f195d) (ReplayFast.packedGroup 6 0x20c00382d306960d04187830d014e188403a8055137e4af446988d1083623641cd8d5708b21a5623a88dc80eb001c8ab820b014e188403a8cf518b212dc4469107106e058c32d8d0a80eb001c169834d06960b1c8ab820b014e18841a08c5f083601d415b8a5d07fe355c22c847514bd01d600382d306960d0405391570416188462f841b096600b404186930d221a1c1888695061a0c4c4238c6508b20ffc33e88d9197e29e4015864500ea287453e467d805a025a310c2d3069a0d2c1a78cf10c42319c16382b702da19f437082a7037e2c5233eccf105a60d2c1a0841b1aa2188e1ff8a5c8c4333c4016808305a60d2c1a08055137e4af420d8d51020b0ffc46c40a7841600b48ab8007020a33c46b58d5f0c3e12dc0538c6700aa353a053c1f7056e05b402680a6820b001c0fb82d309960c0c214806f0e2633f45f38d8318ee013422c888d056e1e043c191070faa205c3a48825106e483c21d843d09da4e5ca2586230c421a9c33e81051fe11c4e32c8d430e26116415b8c6a8417455c00382d30996270c518820b054e27bc5fc8bfd181601bc32c8bed149f0adc38949ef800e455c4e18a3104160a9c16984cb13de3464694845f00de33b24f7d1571386001c518820b054e0d041a682d305120d3c12d8a4f19e227bc8a6814c93df0c3418989ef0242325c01a80ee949f07dc12d82d309960d341a5845f00de4a741638b4118ed082e5188341069a001c16989c30512455c3498687061a29645fc8a2d1482082c5278c5f0bc529665188341069a001c16989c30512455ca2e8d1908be317c52c8d2919db31749c38a5b8cb20adc99d4a31800e455c4e18a5b05a60d2c1a0841b069a0a245188ced1a2e096c51a8a33880a42aa518c00722ae270c52d8341069a0b4c144830f061a33ec1ff8ce504b628c41cd8a3299f7001c8ab89c314b60b4c1a5834108360d34144830f14da28d41c2825b18d232e252dc2d306960d0420d834d05121a4c343830d17ea2fe45fd83ff148a287465f8a7d0c8a178a52cc00705a6270c8ab84cb00de35ac68c8bfd0cb2096c9fb8d5e9387001c169834b0682534c20d9157061e270c6788d5107fe29b463483851985270e8aa800705a6132c1a6834b00de0b1c0418037138626fc00382d322aa132c037804306960d04a69841b14b2117c5fa8bfb17da0ffc6644a59800e0b4c265806f06960d0420d8cfb061e0c3452c8a5b14ba0e6c6ac937718c933ee169834b0682106c3488687056e316463283ff0e1632fa4e1c00705a60d2c1a094d30836455c1a6848d003a0f4c4e182a519f60b1c187830d11a6234446c88cd07360b5416c8bfb27ee355a67dc00705a6132c037913d19e235ac6a882b50cb23b8a4e1c0371386025a677d1011af9307e22e8c1e99bb19649fb4cd7885612dc9044cd588ba49ea664c2b714b932fe187830d1967299453683a3150532c6607825b1a59327e600825b1a392d0615b8a2e943b28d41058a648b1349dc9a840079a92001c681858918f522ce32a8c828b1316244598171030e0d2c1a7814f037e27e2459c589116628745a08c9588ba1d325a0c6e117e52876459804d0b1212ec0468773220e02842c488b313e6230c0b649f388b201224f6c77301192646187831302c922ce3708cc483b70a5c0ed47b383ee052a2c4c58906960d3c0a781bf0f66310a417c297006e2d023d9d4030962061c187914d143a1b3c1c28d171aae3254387c1f7242d1b861a5834f061e0c4c0b292e3036916266348cd882db0c3c1898185030e063c661816d1acd161e01a8b5287f70c4418683fa8a4b12ec3b98777234a441c3b588390f650a0622f804883b709dc14041c38eea208a003c0071a0502ee0ba8c691961001e6a480070176070c218808503b6115c659845d186a35fc26384a9134e155c9ea850f291a127c64c85af0baa1bcc30c899f1b0643fc31a41db83b6136e01e830d0626145c07b41db9b16076c62192fd193e077e254850f233d076e0858be917e230040bd84b712be166c60a41c38176001c6a4810b03b6136c0e1852503be2fa20e1c30f062630d46bf85572782070a292cab51885136e1e98bfd1866325c97e8d5e87a70f345fe845d1abd0f3622f8dca84cf1c2413341db817635241878c7503b630cc66181710116469441c8d5f02162ff425b845d09aa166c6bb41db861e31d462181c38216076c0e181df08be2ad46628171011649943bd8773234a16bc3a9910510720f349d184db0ca61e3c19e8d56879b166c6c841df8216300425b84591c6a30520edcc2f1b96006a0e1cd831816335422c81712382075a05dc0bb1a91057e187830d17e62fe45fd80bd86320e1453140bb98d20d341a58341069e26448a68cb302160d041a7830f029a32ac09089f3070a500c6ae40079a920d2c1a7857518d2070c003914d0176062466c40bb9966042c1a0834f029a27b40908caa800f33646598c430a9e06242cb84b903b605c400380bd0176022c3b98779234a441441783cd0cd220e40af85870b121b840ef944b27da0f4c396870f08ba22cc42785249967042c6074ca588be258a1d5c513075506762b1819c99430154444416d8ac605b21d5c02f02860eaa634c55d0369317e38482a704cd315e03788c31a75080e25792610e061922020c04104051be62e986f8985f117c00d462f8952)) (q (ReplayFast.packedGroup 6 0x22cc27e40bd827e1d6203ec7a102b901d61e98d7100ea01f4317830d033a001c6348341101a02f2054c0a9009102f66558d5d19b202f4696419d853209e42eb822a80fb0cf403e415f8e1215b203ec07d00ea001c186815f033a16bc118890517d2023409f877722a210fc27c80f2846308c40ce85af08be241421e82dd121a30aa118c5d7033b0c441868713007612d41188253054a303c003845f27ee4fe46358c351a824b744a8819d1afe010c15a8b6e8e271c4c5fc845f120a30ac1198d1c8e2724141e682dd98861d84119808d08f612e43bd8753241e0ad400382dd1afe1c4c6008b6f00862542482c0070a430c341898035207d12d6188830d007608ba13ec4b32295067616f87e30fca26d43ea876b107e01b426b80032215057e03e83cd096a01f403a815f033a310a0afc07d00ea0f340038cf722aa4f840af827d125112d66078c7b096a352227ed20518f512d625d804528190b76600871327f231aa13ec4b702c620e440b843b087a1a9c41d876b106e208421480070396011c9fb948f269e52441b583610e2208e4290887710ce1e6c10487af025506e627e8866833b0f34003808d0ec24814119877b0ee612e46358753220a35fc0d889912912067203ec07d001a00bc01881b9039e31ec13e82dc867b188c6a442dd89761d8416e85011a810b7632d85011b21073e6c08c42837336040038d490372306c0a38475039e116461a41cf861a299c4fa80d7140d06e66558007037233640e7827d88b2362a0e7c08d0ef61d4c0039269039e45c489e8185056a23fc8a0847f241e349a0e7c4b50c461d8203ec00700fa2da463d419d9aae33140bc833c80fb01f4003813d06260c34077407d9b0209f4621834d013a0d2c163839909763604003808d0ef61dcc4da9107033a115c6a482b701460294021814700c201f4129913b05ba196c0e78905120e26fa0cecd49056e067213ec075131a0c4418685d704f9067650e8c35033a481250ec00722221e043c18817104a10ec9cb84f90a3a27be0a389c388ea150a4c6c09d1b020d341a5830d05520b1c7408d3919222902494cd571a3a326405e8cc490ff477c0034835821601ba1e2c30f061a105c14a83c488370c3c186829b08351c4e64f8d4082bf057c5f8462f853a099a20dc4170789018e001806287a7515403a40bd861e0c3405e41b9861e0c4c43f419d8cb636420b6c5d5151101d61a6834b06820d3c2064007833a01d4389800705a6132c0378d6b1252302c67e841b1b06117497e84db194501d600382d3033a132c389806f06220c3432c807502da24a468c803103721dec4c7827f1c6506e6389816d00ea001c169819d099601bc4948d1918c61254678841b26ca06d4661416d88364bc400382d30996106c32c819d0e2601bc0b6937b09ae39c425c81b91afe26ec3798557230105b622b800700ea19640dc816d223a34720b6c075000e4cf488e8bf880eb001c32c841b0e260214046877b234a263c41c816d037201d422b83d3267a2fd49f68c090aae18bc263861926910f4e003816d040a106c046877b136a196467a8c9f05c610146c8407580ea001c169816d068208141a68289083602348d288390cb206749bd8c9f055a28b20dcc00705a60674265871300de0f4c9bd8d5e82db2634003841b011a469441c8773220a1dec3a9898f040a1964169819d09961c4c037807506960d04187830d00aa24a467893ed1ace131c05981850372330c1568dc7106a1bcc0b68d50931b106c046877b0ea644ba494c08519411c4e00388470e2506760ce800705a60d2c1a0830f061a108c1e4870903391c4e00387130ef626d4681916f1b751c4e046841a8c47196c6dd441b80ea310a1e3d2ed05b9067600382d306960d0420d8075078e0aa431187130339211e15b8c7a833b001c68183ff00ea0c3c61a817f011e469441c8929108e2634536944b070a35fc0ce8cc492530b4c1a6834b058e33246354713800e340c31183ff00ea0b4c1e382a906960d0420d8311061a24a40188713197d24a60038d030c460ffc03a82d3078e0aa4102834b0682106c187830d197e299453686450c8629f453f86a9131a0e84003865b00ea312c04787730eee20843b58928931b115c2ef83d29253001c3148c0f224a22269d8948e908f001c68183ff06220c3c186803118c625ec4c683a313521c4e322827c8c4701d40038d0318621c4c6ab8847010a01544448d5108b2188c119484798ca48d40b886e119811c4e5fd8d5700ea30c4003808d234a20e443186238cb642aa1e3cd5d000e340c169834b0682106c1ff8a448417166c2cb90ec82db108c1e340a788b2350a03ac20b22ae001c03a8d55014e33946788cf518b212dc446910702da20dc67e865902c5029e0538c5f014e12cc00382d3069a0d2c10580751aaa0b1c1a0841b0c460adc62e82a50cf9188e0b686231a2d05b60168311061a0a942eb8230814f001c1699157041601d46aa802d06960d0438980a7083624a425b88471ad63544633865907fe0adc0b6941692530b4c1a6834b058e0c3c6358d57056e32dc6348cc4908f0c4418684b7108e31dc632865902c620e441f892d136a446c8e685af27a1211e25b888d220e20dc0b1865b0cb236d2389cd191a3a34a462e862188b2013452d40a7805a0c4418682a1125101d6105802d22ae) (q (ReplayFast.packedGroup 6 0x93ea1f816518a2501a075d21d012603aca03424b83fe08b210dc37505f2093ca6c86b704361a242eb943b0e1615b210dc37505f2093c35b832d29b2173410d8073099e50ec18691bb05f60f8c44d824b048a0dce242856a85f350ec13c83730ad9093e0e6824f0a7e183a127c2f900e714dc242848305e60b9c17884cf039a50ec1ba856d0a8e50bc075822504320914039853f0c1e093c82f805f07ca02c229bc5370b2750ec2b6453786ea50bc14c86b3287647542b544cf8936122ca1d856a839b0dd4267832d028604fc2b281cd05e60bbc1ba84cf11964874102832d05ea0b4ca1d83f70cca1af41bd943f07ce1f9c29b85f90b1e164c4fe8a4d14321d744d147e7945a28fc529867514911a064fd8a0913fe284c33ac2370fce0db434f88c68c2f1b0c309c6c70c25133ea1d84ce8c2b122433a41cda876133c0e6459d9d0642920e6c375065a04fc1ba88cb15fe167429b81cc8b3b09e430b8615044a0be612682fa839b15941ba88cb287647b42b6921d04f22ca419689a718ea033435e837b0e160f9c2ad82f90b1608942ce8681144a2cec50f8a6f151a07342bf8fba944b2f4c5e78b2717a22f5435393aa8d031a044988b3b1d0616542688597164229ca498caa31522160c5114681a14e3a0c4988a8f0d023ada498c4d114e628940e68fba8b3b1504564859d14151d760e6893116763a0c0bc875d1f692bfe1ba88cb28760c3414c84af169e0dec1aa924095f31b141f3889a849b0f8c363824d11352b3e2c7804916361a06853817f205109d613a8164849f092412782448acb0f841bd81e50d020f842b291db0849159624784950ac90e4e1f0839295932b245678af90b062c1a567c57f0afa2bfa564cacb159215ec567468186ea0f841968681072509160759468805709140154cfb806e4d9a67cc7770ed61dcc88393b899eb4dbc3b34ced828e4b32672c60709c915962438564998312bc991431f88b60c7a5a6c18f16992e468849288942f47bc94441fd8aae07f2507c4c52265224e25d889326e128365c88b990e5e2e72503c4bb102a4544883882110764b3c9cb857d09a9090610e837280570904015459d926a43b450b872b1422281c2ce90430842166c33290e0940f0f044fe459d839624d450b90ed0e5628442fc8a0d0c0e27ec2f78a0f0e2221dc4308605140e33049ea859d0a7a430403f8cdd88be3952660ca09198233745094cc1926a330266ec93521da285c3958a110c0a17e45038a0d27aa10e48604cc1a1da1c9c50b46eb8dd61c5221fc5bb087d1e267578e611cfa3ac474684bb030e058c3c492ce97eb122498e47e58fc61f943de876b27f515962128393018215945fa434386a20d0c1444bc791d649948d28bc71981332696787890ce1330641c8670996f1bf431c870328c5270e0b888a90ee64d92099c5130266030c29589c2995704fc05e875722b607a41df837119470f9420e4ca1a4ba440c9c84c9f894211949d04a3d808e28f226ec4c309b9324640b946a990701ac8b2876898ef040488f4c65828e07a25e3c40b0ee52f0e288948c96f301fc03d805925612dd6109806701bd2dce25982a728890dce1b9942e8f2f0ddc3cb4b21870a3efa58ec21d25252c6e58d8b73163a160c5bc4b1b96ea2c6c2bd8b2096eb15f42bf8b7492531c345e18929178d3176a25878925113166215804708ba53124c6c25b22491fbe25487ee8e1b1c344c640e3a806038a2f9c42b0be5314e2898fae88270a542094c4b81824ad205dc17b017530c625193a0866f0a6419b4c2b800e33e260dc0751b2d302e25f91dc8c3b16dc30e4bf5810e4a82193d1c7064d2fa6022825b281523be26188ee97cf096c04690fd0eee000ca104bdda2f6022a5edc50f23892f2601e813f0a2e22d2458c18f11612f1625d804526064e8a5bdd40f106d12f622e84bd0a9e366447f87730afa2dea5dfc4590a012dbe22c823296d3046490d4b41828e11d4a534a8988da45fa53ec45724011be612d806c8b93172437c4a6d89ae4bfc93e4a5f88be296e25d86591126135a52cc25b19b928f625b845d262d28d6248864693730fdc4dc4a31808a28be046940f0ee51e1673a8784943b11949e349cd898a06da45bc8b7272d26fe4948bc3132324a44c8498d937e2f0c494898c937f1c94396871f1791264639c8bdc92531cfc3948928931b1c9438e8bc492531cd45ed443fa44e10fa1e3c2b7078e21aa486d3b900d9241e8ad80bd28621d5a482c121251d22ce15b92a48fdf14648cf475983562f62389c00d088518be0c392ce8a4b1cd4928431b86361fbc13244fd8d7e169499543fb8e7a1c945df43d38c4a16b21e2c4210b36450a13dd13d07de02b2062c031045a0dcc13d91d30189038e2ae84b10f6e15bca5180e2867b0114a234311947a28d416c8a2e85bb001c6b142b1a66a523a152c3e10de108c6115800700ea02bc6b8415d82ba001c03a80af0462481403a86551a6208ac6bb4231800e01d4057830d0626319c30f8c8318ba19541188c650dee0a940c0938d18a50a964e6807484630f14003422b807e09e41fd415d80ea13f4329865502ba01d4046877b0ea608140448629000e35f415a822b182a08c420b82b10a4908c603a808d0ef61d4c3b991071afa0ad40038629011208141158c152602011408c8d0e84570a145bf415d80ea) (ReplayFast.packedGroup 6 0x232114cd4904520d3434985ec8453122c2378c7b108e08a4607824b023208a4245865305f60b8416f8dbb196210048d08d5d1ae20a84621930108b6362a150c4a7239d092e1148c7b09160d2c125834d059e164c60782fb0ca60b841fb834b0d22386c1508dba85f701141a586911c361f8488387cb0146061426094111b510a8650682a100ce2b0c55f872f15810a8659a8b2d0e5e2cba114c2290916197c206422980c2092c018853b045218fc1508205069a0d2c16786910d0e0d04187830d0bf2107438582fb06362cb45c28b8b172a2e5c1af86a507690c6e187830d06da0d9418d8b89171e2e945d1839b0d420d8a18dc365061e0c3424d8ba1171a2e1c11c839f0d4a0c6a24dc30f061a1cd429290ab073e2e0a1b6cb2b1662149459942fb85f60b5424d8d5c85f70d2c3488e1b061e0c3417d8bcb17562f345db8bc116920db434d83b587460d8e11c831a85f70d8c5418237061e0c3417d8ba9176a0d7c35283a306350bee34d82fb0e3a1f4445086ba86c70c3c1868b39167e2d145a383a306c50a86125853b006208a431f85af0542310c32983b51b61164e4238d488497094c24586530d221a1c1a583410bfa197c2068d491b76164c20e870b049635722c9cd490b56164c62145ab806e0a845fb4593908e44ea206c34d06820d2c1a78d49081a34b463d82231b1516468d391268acb117c9fc453b8062471a29ac40105c1126e187830d108a0c3c186839f074e2cda245c6670c520f6e03a8d9a876b4bcc88d43758fc61f5490743518216315a193c2dd08363542192c4bb11650a464ea911a84eb29ac1cd8a768497100465f4227856e35f2111c2b719de22320f2c77b2982263c0a8c4f91a4a18da0a6c3df01fe1d7a076c045097602343a68cf912a103163ea81f724121d24039c15926a101c6022938e805701c4125802b00e60ef41da83bf07320dd42b6938101da053429881e5195e072c2b6850504421adc18680c50b9a1a5c36c8a19148627f40a88351100622641118a9f154228ec1b6869b0da1088e1ed822314722a4c54a836d0e661b4a038c14700e101ee0bd8f9280e301cc12583bd076a0efc1cc807b07ce15b4298807080f70dd429a8073077a126c10f8565064a00ac1138327076a0efc186807b04ea006405c407b8ada14ec03d8b7900b2122c148456580e60ef44fe4547890a15ba29ac10b042a108a24dc02b06ea050c8b540c58d8a0312245c48b02e205d4644448b990a05ec65a42918522309c0b78c1c871b1854a0f432d87c60bbc21143278056050ca11426b8d3e1b32125c073077e14f42b64223820e15f40cf87ad0f56213c40085230ce60d4209bc031026d087e01b8092842b0f941f1837a8197116c00d4071949629545218a4d019601c452b88a70af60cb20ffc4bb14d90736037908281971ccc3908b8080e329545218a530d361bea015c53500e60ed41df8375061a15b49c080ed00e20534282853d0a7614c40f2840f195e032c0ff8215043e088c0e68359071a00ac2d68c8683ff0ed4657840f077e07fc0e6caf91136163c0e641ff882e0efc2b686b9061a07fc8e892a883ff07fc1ac8499237617ac2d6407180e60efc2b69381077a00c4038813784d6092a038c073077e0ed41868af900e207942078137195e03165f581cc80e301cc1df856d270200c407683bd0a0a14f429d80c5093612542ae855b019601c419340c580e60efc2b6837501da14ec29e85050a1e14c457c93810a6a0ef41da830d0ade120c24584850912128c2c586f10a8e05ac0b4802518a20f940e39309018a44fc0378d691aca358467985971535151e0188073077a032c2a383278c260c9a2a3c485091601c6018807124d914d603983bd077e068c257856e883f08fc43341cd8d861b240e68cd31b5a14d420f453786b22f8229ac5350a6e05445058733142914de53b873314e114d651187331451107e5098a7502a2289a208c485092e193a1eec45f0ec100ae245848500550e3624e849700550d461ed838c80e701cc2c98351125d0dee02a80aa86a304fc210432d915e0f7217dc36d046e099217cc7330e422c42127d0a51c62117484b424d80061f6a122c597112508d626088b28437120c2438590839b24c40e68a2b0af6288210cd0ab214e165485241cd8afa15fc54b41738b5617b2039c0732862164a075c727162503a65818b050e3a2c1a039c0eb02e60734365820501d201cc169943b04f2086c126824f048a086411a424d85de093430788bd18b503ae13c81cd0d96081403982d328760be4075919485f305cc09f94b906ea4b1c0e6820500e60b4ca1d82348437245c491821b0d3e09349d98239124d08d65688ae10cea2b5a10dc91d122e19d449141cd82e601cc0e6943b06ea14fc57b821b0d4e2c249638ae6843701cc0e6853f160614d457e821b15f22c442bd943b15ee033411a83e5083e2b3211ac13f06f5086e09f835106f505ce03982d328760dd41869407065a081433f86990d5e086c0a684110272074c11a817315ce4ecc568424f924224ac48a86751235086e23a81cc82e7081416980eb85ce1a02039c547027e01cc10d80eb0aca0be40e685fb0d7a093c2a391bf0cca1984177845728760dec2ce83e70ada47b4359870b0162156c2c88535159e0bec58d8e8502e63a52267c17f02f23ed217dc6530f11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ef40c080cd1b7a42940a48709079e15b20a4cccd19963fec1e58417015e4fcc0f692ab1fca05241c18997091e14da1e5cccd199601bc245432f87b205ec0ba8fbd030203342c390a5065e3f4c1e58ffb011a1dec4c783cf0ada1bcc6038ffe879f02343bb915109f2143c7f2843b08b63fba1e5c04529123fe42608a2e865f3334665809d082e16b42dc8ffb095e1c2414e94890b2215b41e78683065e4e041e545b9999a332c057848b89163f922d6cccd19960a542d68ffb015e3f94254803f0a1e16442e8939e8b5b12bc3849241034615ba2c3c17503023f840ba84a30b0e336c66c8591990e1c1c282839c8b0f05d42c891a10b0e05d42c885cd23423fac0ba85910b5a4cfc2f28775104615cc7fa45ada6822fd22c8c1751f9a05d42c885ab02ea16b402285b91f9e4c8406c8b4a8b7302740248fea8b5b011491f45aba49a45f22c8c4570b0e49343be45879fd614ee22d8ff48a4b0adc89d451b962e218a1ecc17503020f647f0448b870615642ad852087b305d41ec848b0706143c2ab85590ab615b428d85250c46017a292c7090a4a400480484b91a65149632a8ce10a43479c9ea451b82ea0f64287856d0e121bcc1c1855709161d8425c89bb2001122e1ec845708ba05d41c185590a1e2a642b685cb198a331c1ce43d982ea122c0ba83d92912126c7f384b912c616547f6449b8e1222b21ecc49b02ea05ec7de851b011a46941ec8ef88a37132c0378fea893705ec0ba8fbd011a1ddc3b5848b27e6046403580471fe9122e22f8fea879725a40f54397879e0f2c330829d29921e3c3139423072d10be252912a86eb1bfc3828b3c85bf0dd416f441b8dca460a206c70923f2191a203cabb034e006405543db894211021ecc4bb28d50f3627c945a838f15748ba8c4b038d0f2622e924e876b011425d845f28a101f69c881950a9e02dc03e8780871711649b7881486db11942ef43658932146c953435da40e4de21a8c46d22390d3e2ca818112bd0c9e01b809486371a7c274885886270fbc6f543078ac2162a08bc6af2855044608b8110839f1bac49a864c817700440b3405f82a605940208cf1061e02ec0b88c9718ea330a020c15302ca0c3402f816502a631a466181db1ac601046b58229039e30cc0ba8d770caa28420e7c16502a631a466181db1a920c3c1868327039e05dc1838d18808305940a9830d0082017e05e8c968083054c0b28d49061a01040ce8d18808305940a9831b1866352431480751ac652dc6b3815917fa08a4102804119863284a328c66808303340b281530636352431480751ac605641148693069a0d3c1898087141e138c02f8040863749d46a443038b5e530217fc45b009108c622d93ce82cb076c0b283da84570a7c43a416582ca076e1149186839f20bc6a441659b36352400380af188635240038521083620bc18781651a2e32346348cb9070a05dc50141659a92001c20d861f02b208a42dd81f702ca2fec22f91c90fa64a7432a82b504a6215c17f416582b20f340aec1f70b76187c3ec941b226220741d194a882b305740ac81da82bb057403a81591b3505760ae8229224235246cd8007015e073a0aec16502b9076e6a4815310fe358a0b2d1df1a910576003815d02b235ea0aecd031b520d3c6a4810b0696071c00381530d261a1c0ae8165031e08ac0ac8c3903b64d842f18d23183616ec1a88b1e8457054c6b841659a92042c63d415d9a92042c003822902ba4da4638415d809a4a243c091a50756001c114899f26d232720a9c8c302a50566114936882a7054c114836282a735241158d2d063605746cd800702ca08c4046830300ea001c18d877b0ea6054c89794e282a71dec3a98773096e10ac03a81f70c3e4d4422587f5181205640a9804726150c0e6a48007039601d41148303061a2f940fb808d0c3e1dec3b987531afa4d4415a83d9070a0e2ca718d571afe105c22582ff11ae10bc21688cf04a60d7420390fd102216e44074165861e0c4c0d381648463001c03a8bf3011a1dec3b987531042187c6be82b529c6334466284b9085611743fa934f0aee258a0fad3d5242a52320aecc6902b906fe884833c82bb35240df831b061a0c4c1b2815d03ea4e34118845d198a05d464c423197e605d45f841f59a920c6c118815d01161dcc1b6877722be441c3bd87c303960c34189938d076a2fb45f98bf917f630045f8842b009a4b3c05b83190e8e064406f81f527aa27042d78212876b11746ab8d1d198a32649ea80b7063216bc5ba436d8636022c3bd898f0ee605741b6845d18d6331428784a9115215ac2ab8d7e86db105c03a830f061a30541e4865525b50d966388ccb180a0c6c1868313271a327465081df1b2906fe18d800718e230ac1a5834f0dc2332c0df8171030e27e21b1c46509c90d4614d90a518d231c4615834b069e0c3c1868ccb037e061c1c28b230b0e0c6464e431ba2ae310a17dc0b702af07dc90580c50e961e043eb80a102ae4d42167c70d137e2f32150c4670baa18420d8c4c703624612114c2290542303c14282ce85430a846cd865305f6310c04691a51072218c6c542fb84520a846cd80070836357403a86290d221a1c187830d1b761c2c37b8a5514d629dc179839b197d0b3e1508d9b00ea18a411482d306a2073c0038a7d02b90a86332822984523e64245424b8b22) (ReplayFast.packedGroup 6 0x439c8368d091e8a07dc2dd92d1050a377c0268747042203547d34361a12a223c7a6427b892a188a082c659238503e607c848d090a041432988b884d7013450b4105820a425447a866501f1041647a82d301f2168c32f82ae81f34374874827b01f2041484a86730b4627cc76c40f98b4603e42188e9b207240bc13585011e1509ee13890e90b4203e4855817f04f610c4085837f2192023c3bb91511a1210f400d836086ff007424682e922790d862d780f9000e0dfc55a8c1706c10dfe24b8435004612346c9924b21b50d8624b8435004612349258e58820b42ac07c82d302090c6e90d82a885db057485542bb8d720cc213dc105212909c607c904884d703e4218903908b240ba082c4210209097e12b825f076a10ec21e804d0976196499e875505624cec41b883b0d7e1c4415d910710421dac1b0887923f63612125c14d0f8e0982112c005041903ee22c8bc7011503e621890c90bd2092c07d9095002a089402480f9256639b4138826b087509c607d9095008203e433085e9049608940248015256613e46278497092a121421a8023091a492c2e991a30ad103e600a87b701f642542f4824b044a01240208ed723be42540248ec71cda01346278029002a2374135843b28ee10f407c8ea90b5e1b6413c822f167a09c4462426b9d8e12542468a0707163b4a07cd0950b763aa413c88c50b6e16c462480f911f214cc2fa88e511e213a427e40f9989231341358675112e0c6c07c42718d661ae435788fd11c223e43168675267508962f4824b01f642543408485086200a400a801d091a4c1c89e810b10260ad430a82250ca60ba4176809704e208b42fd88dc84e319ac05787d31d51089630a801d091a44f415a80fb212a02b40d685e904960104112837f04e236dc3e98d3484e30074246913d058610d42f6827b23d209c4714437f803a123489e82c3086a17b4014801504f23624117860f06ee47a2112c6150bd203ec0209095090a10d4218837f0bc61b3c1128c4f1b2630846db4225803a12340568279227a0b0c0d6827b23d2106414182250d0b04e46c6437f803a123489e82c3015a06b413d867f0d6e1ab48f48271083204e41bf461581f6425400e848d015a06b42f4824b0082005495986150b5e499c76c46158cc20074246913d058610d42f68497090a192c1728d890c1e1b5c8f445e98d0203ec84a85a31d9a02bc87380410bd21852341c4950a8d18563408da3092a121421a8b3d272639ba2f4c4950c29168e00a87b681f703ec2d0c0150f6e3b6228dc1f704b63162125c68108621a0c28d40fb8d0210c434280fb0496146e68490b508ba3902125c24b1f621a1407d868111ba16842d188ed0d1223d430285f10c1223e447888c528721a742d2825b112a2274437885b0bd2146c2e24689892e10d4011848d0ca6196403a86891b7e492a344c65905a610c486390db00de14047a545a3886216bc93390c88b43125c24a8485086a10c4011848d1c82392460b8c1522ca20e49bd86530cb239648fc924a84970054013886c81f71a1434081cb086200a400a801d004e42f48688e511a12237434485a3049603ec473424b84a6092a07dc0cd117610cc462825f0d2223e4369889f0f3621843ff812b0b42239407d85750a551a4600a80270a7203c22d1c8dd0d1222ec34081cb092a12140148015003a009c7d3812511ce168c42f88990da64c6c47c46898d0243440238431217a125424286878232320a342c6950d07005400e92248d03121424689528ce710c48644613800a000c88291070c2519ae76b90c721ce0f7472c463f8caa424a182c6850609188e01381668c2b12bc37e856e8c27061c3b244d38972134a27bc79d09ed150684282b71e6103e67368ec71b9e03e43f842f18d86150203fc2f100fd08f65c8899e847708f411d874a8bbf01040b2815319e117461fb865305b60c422e6c9750e6a25ca175c3e305d6108a20fc6a9083d0b7e30f82de8b8f0f0c12045c3843a4fc22dcc7930dcd04c63cd812a805704c401545ad9232324a2a4c5c30cd6171a279cc6508e213940a3807f1266045423884e5028e01fc303854909e64f0c3be45878c0e1522243c6c918790f66247848709bd0f2e151864886cb1c241b243978ab61b942b8438d8b3605221b2d41f06ca0e320a4c4bb28f5017e066817b02ea3ef40a483cb00be1fa470283971bfa02348d288390b0e382419283d91ba601bc7004587a912381c70684b90b2a196c26c43d9811a1dec4c782918cb20a421cbc3970de61c247068e090caa4bda1cbc3971c1202bc70083cf8a1e15b21cbc417053a0e5a02fc3cb02ea3ff402f817b02ea477c7de405f879605d41e7805f07b201bc2c3865916de0c9477941518b7605449684587a0123bdc32d84bb011a469441c81631fe50f660ba83d88a6f12e42ca83d7811a256c9b8405f82ea0f3c7ea805f0caa3f6202fc17500be060483d85371f9e02348d2883902ea0f2c1e783d71dde12ec0b18fd08a6f32f4254803308da3a4422185cb0bb2142c8dd839d0add0f5e41a83d6891706b4a3e43cf830205d41e783d991863faa1ebc8c31f9d0c0e27c8302879f3f8424d84591fe90f2e0a4817b02ea3ef470584a3028e11c46328701232201fc0f884e507ca0f5c499432f8cbe13920a4c175065e05247cc8ef882930cbc1ec817b02ea)) (q (ReplayFast.packedGroup 6 0x125c24a8957054a1072121c241084e03e2120c8c9016609c407c8431078209041be895724d617a42a0897112ee1cac4b7424184e202cc1e08345012e094c32284350bda183a117c029002a488a059c8d901f202cc117873b11f908be0148015003a009c47340b3812e09c407c8431016608bc18686b30482090c59e86e307ee1492121cd3d0802354a120c30d07ee094c21883c306ea0d541ac8d3d05923e22117c09704a609c407c8431045e0904121827b05260dd469d840519e10a4e69e840519e509ee12982c6848710c413d83751a7a2ffc12d8d1a8483025c129822f04e203e421882930482090c83c840520420b1e00a801d22d1090613880f9092e121421a843100461234200850081671b0c24b8485086a008c24680b3061a4922059c6ab0d86025c12982710c5203e42188015004e02cc11782410a7e11d423780f50c2a0dd459e82430dc610042068f7b0632412a13dcd3b17fa096c68c4243a0f238c412d9052845f00a400a85d7045d09063148431091a09ea059c62908621234163409784e203e404b82410746090c05942c78a7209ee99c861506fd090e36186d7086209ec3398243213210c41a142939a7610046a84243848618a4218837505460d2c30a828905260b1a13dc9410e5e10244a440b38482025c204827b0746090404b82eb0c5203e424a8485086a008c2468361016608a487a8369128a274c30489b1196e10c43648d61089a26f21b4c3690e5227444eb869d0b4a4e9c2df40b3892e121432580b313b509ee1d1824105d603e431e84190482025c314843108661b141f886e30e3209ec19543a385d62554175824101f2190c4d083a3135a1cac4cc43a385d6090449e85c712f619144cd86a9012e18a421a84310d8a43dc1f886e3133a1c642d285bf1066225c2af89a50d562cf413dccff0c29090617580f90746090418780f905d60e8c120827b0822138405989e90e462792270c271012e174c1d1c2eb01f2138449e409785d603e404b893d074613864a3873b12810e8e07c827105d6025c49e83a30d8624e421886ab09c2250c39682d9129234ec2d144e1812e17ea1d1c93d128a1d044a0437f8d860dfa059c7350e5227ac32189e2812f0bac07c8097016625b41d1824109f90e8e07c83a312ee1b141ba834b1c3d0e8e396872912e2181c4b940b3812e0bac07c8431074602cc27086c31ae20dd2059c2710862007424686c507c20dd40598d3b056e319a270c43106c2149427089a08a4b0d84292872913b6190c4b2452593c6190c4b543e187e6387a1d1c2eb01f209042d0438b871627943a089ca871717d407c430f935226943998998812f0bac13880f90862025c12084fd0bd21502120c497090a181c3008646812f090407c827105d60c3c2428015012e09c407c8497090a10d42188023091a190c1c5852511b10e2e218907911b223d407c874305b225ba187c2a90ce625544b2874112b10906175830f04810d0e2009084861f175c07c8497090a0d0c1878497090a10d4011848d105a0d54924424185d609c407c838b0bae125c24283a30c9609041f04525880234ec280cd3d249111ce2399079080a4082239c4010806405a1f0c43111b223d446688d311a20b641cd90788747190c464438b8bae125c24283438c8e181c2d042eb84e203e424b8495090a10c421988c506f20e2c20882eb083a0d541a583e707c21bc419586470cbe18243038501068609fc10e824f11fa234c1d188d086871214154927906850bae1388431210a17f4462838b08220edc153837904e203e424b8495090a10c4219801d091a11cc21182eb06960f9c1f286f101660cac32386530a4911ce2078411054e125c2428431228e17a42a085250ca6191c30084728a4b3aec2928f308bfb10c46ba4411892e121432685fd08210e2e462837904e203e4218866b083a0f041c584e1845235d41ba438b8ce618a424b848508621234325860307160dd4270861487171b141c54673892e121430386010c9519ae1388431003a12341f183e5016618b62a088cc8c4715044a5461580ea358a2fdc643126d17d639a873b139117a600e848d2279174e1f89146868b0d148a745cd8d8a168e3718b3c8b4323f447c873511b114064d889b30e3a26da27ec5cd12d911ce4b889730e6225d2138c4311aea09c21bfc497090a0dfa213c4271392272c39889c484e309c43414427884e277c39e89e4884f1cdc39989da84e310c4138848d090a0b4c16e8435092e008c924441986c2278c39489da881b25fc397898885bb010416e438b92d62584392896486ff10d4011848d24910d861b0872d0e7e27a21b0c9ad0e4a269213dc27b13521cc44d2427b8e7e1ce44f242718cc2138a07cc0f91191058e25f88b281f3168c76c816301f2125424280270fed058e1bf836121ba09ec1388673011a469441c80f9092e12147ff84b7156a058c22c8e0d0ca6103441a437f86c2437413d8673002a0dfc99088dd09f20e2c2398e0c87170d8486e82710ce602343bb876b002a009c48793b71ede3d7a1bfcce119be115c22d93631c190d861388171117d09ee86e8673002a00741b0804908ae116c1bf827b26b637a213dc271011a1dcc8838485009a285c94292cf030a09ec477900486ff19cc07c8361053a012422b89f3052a02343bb91510ef61f0c3b98427003a) (ReplayFast.packedGroup 6 0x4fdc41c8837107616942db8711241220843b5887110ee13ac9a793b710b2214c080854c8687195474d4341a02605cc2eb8257095e0a6433082791b1240dc25b845d000e3a644b183410e9d05ce25882570d9e05cc12b9037202240341a182d3096e117443182b1298e4fdc41d82390ed64edc1b5929486c31954817434b8caa41221a1c655202905ce12b83430ca6404ca698037053e4b0c13c819d0bae08b408b8172868712cc12b862905a640dc18e86cf20190d06330922104f2175c10186270c4a314427b431d896e1174a63934d025a0ac49fb85a50d4e20ec11c876b0f920dac9db4257a06e12dc22e82570682407418e83611d150c7612b8341206e0d0c1a584cb00de0c721a1c257068240dc1a1834ba2ae405a1a1d01d09960d0a1a0c3410cb2095c8234341a06e517c81b941504ae0d041a58aed1d110d2e81b825722ae0d061ba834b06810dd622e84cb04663a5c747806f27ee097c72e434189624fdc193834084af095c80f43738a8618142a2425784ae40dc12d830b27ed095e80f903706e6095c1ba865b04de40521bac45d046609bc74442578c520c2c25b845d05624fdc12b823306d23a3a1b9d03724620c2c22e84b705624fdc12b8629205a0da6a6390f326990d8668a876086bb07dc30f85031af90d2e25b845d09960abc12d87690ece1dac9fb88171076196426a902b00de10f421d840b1e110d0e0378eff1a2a33a4673845d05a2218a1a0c45d09964034808806f04be3bf218ec4b708ba407c785912904b60ed43b3876b06ba10ec20594288617196c824417382e6183a07fc04509764fe40ff84d72676095412e8839106e24b43ea9107014203fc1ef876303ee187c9a886330c621b7435185b310b210b43a484f124110b4602284bb106e20ec883876b014602849bc927d057e0af407f82d086130c24185874680e7187c0fb87d9103a20543a987f500e61d1a17ac4ad05ea12fc023842b016e055c909904c85eb4a447bf42f3878603ca178c4af29564a02163ca7314220e8453442af88ba2632128c05f01210756915862e836b1b2417840f9896e19c497c845281df12dc56f84d4816720dc096409786920d5420e402999ba07548654027902e4b42011c6c304a1005607c8015004e236401188e8804f1a0c35588e9002a236434187430e5e23d4163890080471d0447c401d80de3ad200ac0b30d06025c2428015012a125c21a802900460074246802711ce03bc1aa834b24920abc46440ef81661a0c0da88e10d62025c07c841d06820df42e688f90e4e2402059c3430d05025e1698683012e05941b086b10b9a2404474848d06d20bd417982d3012e059434183610d62173407c8015086a00a421980270e4e23e436185f90a7a14bc3288697060e50c405980ef11760c7446888bf01ae3dd21b4c37301f20da4474437385a6025c0b2868306c21ac42e6890086d31cac47a4361836a23820eac45b1c9506d634181d503690d0e1e088c8836b13e448088e9012e03e4393872b11f223d42fc860503690c761a185750af60c74472434580de3c8a1a1c57f11810cb603790b8863b10cc08a852a84e3156413841d788b6075a187c1710c250c3632d863e85d70a9c18e42a18cbe0a82124c10b1c6d08be396822e82e709240b942dd8946467a152c16505b90a4e1438c3e819f1efc067427b8ab2535a138c68f0a4d01de2b18076845f194c4c840c9893203220e2cc6923d506d647688dd0872238207bc1951f79025e34180f704f6071436188bf045e025c07c8495090a10d421880150866009c35581b5167a0e7414941b5845209c40da42938dd205ac04a829300be3abc0bb8e7e85273e147aa81791ce503de14981c5002a009c07b42938d060714357830d0d861254242843508660e743cb856a81ef50dc07b427b8d06071445f809701f212542428431002a123435585cd061a08a46b5934516a60b7464b856b0cae14f44c180d71221071611780f9038a0c3c07c838b038b03e414981c5061a1acc2e6827b061a1acc2e6822f05d603e20e2c015004e071415242c78d8a1b8c1148b3c854b0b1c07c8097045e22fc0da82a505d726b43938998836b125421882291ad606d464b8cc3134205bc32b85de854b1b8c3628495090a0a92163c0f9086a1d0439f82c704f6271436286e304521e72163c49506e50a4e11780f9134a1254242827b13921b14371829304520a9659e86b10ad509c613887430e5a273a149c7430e82276a13dc27b139e1ca44e4427b8e821cbc4f4427193c61cbc4e2422f84e208bc47a4271812e03e42188243045e138a121d0c50caa42ea120c2f3084108be4648097002a0bcc11787b7055d08be24a83c10a8d02ce1dc8936812f025c138822e812f025c13d8241016609c412185e907c621cc196424381f2090c14982a5139e1c744e542a58e4e1ccc4f5429393ca27a439089c8848700749839460845f10c41214097848208a4059809704a61254242843100461234321863d045e50c41dc8d1b196d09ee1208229016609c421886c306fa09ec321837524d617a4311427b84821b0c114827b0daa2cf213dc241016617e424b84850c9e0df413884950862007413d83b70de245e4a30930704870b2c31642418c52125c2428431091a090432382430bfe0a4c99c86148527121412082430d8610d4643427b86fa))) (q (q (ReplayFast.packedGroup 6 0x195483b422b88b212dc096934d106e13e4883944f0c5e3f3208fc629099608ac2dd80a728ee052c40e86550f860d148a6811f1cb6042c77494030f663ca208fd477103e1dc440a8821103a1d4c0538459008e523c93d949100da1afc093811f04aa0d72115c4370c52132c78d848d00de388ca0190570c3e095c83b400b80ee002c2a341d1a2ae3fa2005c00b02da41d40c5859b21dd01e62108a7880ef002c03b807902da455c71f93610a4a455c04e854122221e1c4da916f219101e60b6807903a24d840c5859b1cb507460b6807903160274165859b08b2082c84a8e5b095a0c2c15b847525cd062e22c804d18ba332433880f9031620e441b8817220e208421d843d22224e5c2da823f048e45dc2f34079a2ae416c03c93611c4501e622c804d18ba1164711905120e241dc23a84ad078901de005804d096e10ac0b6800708ba01dc03c81d1053e4b0c9188f9313b249ec09081f71fd61da489a8ab10e91074622e804d013a149437c8767220e4444918854080f311740268c5d069619c4096859b03a216bc27e865308ba12c4a6a8501095a13dc115839680ef455c82d81af0b3641da005c07902da151c265907500163d2441a8e5680173d24023842b099601bc8a694032152138c7d681f70b2e048400590eb016e01dc8034547a2ae43122a2c30b212a100c83d453f8962020c29ec557098e0f8a077c723155901e603c80ee88e74c642b44079a4ea11cc0b6853d0a7e001c281852522ae01e471f453f88e605b4105845902da11cc29e86711072205c270842108b2151429f8e5b215611d41ff8a788a8b3604717453f8cb6101422c86711072205c21e85b50b7a10ec42087b9107e26d4403914d0a8a13ec29f8c111c6e303408145459bee14fe23a8a788a7b117402384fd0a4a082c1398527a2ae4322292d231210909ce13986f889fb082c271c04708ba12dc51e80f90ce2048441c883710760d2c40b88210ed617749ec8d05269d11ce0b6800709c611cc9b084b10a0213dc2638de688e712c428084ad000e108427e84f7098e0b2c8ab85411e6611cc2cd8b928a07379c4618f308a031c0c5e144fd88b2001c27e88390ce2166c72d8f4d1b7e323a27ec817087604ee27c813a89ef155c25880831ec20f8c275c27124c5138e0b684e3095a535414f84eb0b362932275d0ab1f620c6409088f289c7011c22e84ad29aa05b427184eb09624844287948d0c8a4512275d08509d613c62cd90c889d71be43b5883b275a0e5a271c04708ba12b4a6a8575069619c42cd8397a12a42ac12d86f91f621da40fb83191e0503be0b680ef22ae0e5c6c08e2289c31c24153812e872f0e5c0d7905a872f166c2cb9072835f011c22e84b70ce203e451e8839106e048440b882127b210f40d7845081df455c258800709c20a7c9b0866120b641dc2cd8e2308ba12dc33880ef072e1b0c2ff820304e2192a270c4ad0aae12c404184e1213e49fc4d5863b07c6131c78d44e18842020c2708fc11e1e425482b84c70b36100c1c283e3072a2eca270d077080a166c53d44ad89624d0a24fc6591d59125e6779110892b0dc4194448da0b620d478d44858cb63d2a226cf2f0216420a0a5c4b708b24df2002c005029510d635f86c1089d0d76654835c886711740268c5d096e10ac41b883b220e2084184876b222250049f4948f269e4de435f823f04ba1fec43c8855266510c60908b4c885b11640238a3d291e01b48b0843c83a324240e88070884f4f6421e82af08161d9a20dc01125c90e5e41d876b008e495c41c8837102e208421e85c108a50d2e0238459096e20e441b883b102e20843b593d9087a4d3ca48927b0b7a443a185c3ff146509ce97f93ac842b196c8644079a3ee35d401684b308ea015497a909d0cfa4af403c8f9304e6170c84c92b107fe0c6410a8a648237196c096410387fe05f418c93df02063f7c1d481e30766096411b83df0dba046a0b6d0370616230c185834b02da0e5a20cca150dea28021cbc08d0ef6263c1cb861f27aa16bc70c86308823263ca4b8568872f515470a4015802a0e5a206c0150835043e00a810e822300540884409802a17221f8c01518c50f9e00a86e4842f005410b43e3802a127a1a5c16d0696370c461830a87871dec4c786590ddd0ee632c87608743045c307437d85464522063c0c727dd0c2e81683a106fa0c2a1dbc27f12490e8e992927e86171164119830b203d0df622c80a906f90e861a58e98873b1164054438ba6ea47921bfc4b7270a22321bec16d1c2d0d2e0b68d811c2d05ce1c281f7107220dc3de880723724764106416d82e605b481b84b708ba3a641a5876084af195437b887d10c505ce0b6817304ae40dc22e837d22ae40b21bec15d204e0a6c9f1416d82da41121a1d34f00d611a45ed416d84ae19841a18173206e011c25b845d08563a6404689510ee6094c410948f269e17941be816d20590df604687770ed601ac080915112c61dcc4a89321087a41242de82090b2a1ebc4264343868641121b0c839106e20ec40b876b087a10ec03682090f5d01f60bb807c868749d412b43418afa4d3a125c3e70e3105ce0b98aed202507fe158823f08ba4fdc0ff836b049505ce1a1834120560d841a181731d1e505481b434382e60d0412b9037208a30846128c2306860dd625b845d0856218c15894c7269a) (ReplayFast.packedGroup 6 0x153c8f281f90f0106e66f78df102ba37b2097c11b022745347c140d98226072c044810301b24d4c06c8113039602240818037023612c48a691551f022a242ed81b9089213e424640d98226072c04480d90205044e8ab811301b3360408d84b1229a081401b86cf22aa3ecc7168f8121063c8406c831d211e09b427c843b061a16fa089c11b0996074412f907b0562044c9f081cc822702dc6c0811b022638b4827908303ee036428a8d45211d044e02680b71b02046c215870929120a9c1579081209a07dc089812e855f013405b842b23ca1e048838837055e036495d904a8563046c12f907b229a4f847c0425fa8064cba0e8c16d04be07420e6c1cd1e410abe713855f0ce1097e0bb83991b02046c1c2825f14060e44a50842484bf0e6471785cd20a107468a6811b1f0649d47d641b9886e2daa08dd157096e046c32c84d710761dac6c082d30372074402382af006e3ecc036825f0ac23bc212fc65905621afc12f8c5506e90abe02384b70cb2135c41d876b0c520b4c26583df00de172412f806c83a306e408d86291b020b4c2658e0100de296c6e941b98236154425b811b1b0212c4215865909ae20e440b892d106e187c2cf8dc70896152c3798571213e13e421d8e3a8237046c0dc843703a248c40dcc11b1b0206e47048fe906d2196c80441b98372455408d93e1072e3f34157825b0ed21ef440b857f0a3607dc9eb843a872f4f848aa811b1b0245341cb8f5083b30d8421341b982363604705411ba2ae046c8aa90c503b2046c8aa80371f6602dc0dc8f488237076405b8d8105a6132c08d85c100de38f428d90588b83046c0ec80b71b02170471e85551e5d17062e0851b0b623c622e0c1b91bc9046e0ec8d8127c2046c71f857f20b5046e9f08d810236388c1b481738cb641da08dc0b70a3638dc0bb831902e6046c72d45538cb60da20eccd81229a0764102803722aa3ecc6fa85c11f210766169914d099607642a9806f1f21154e6c0914d27c23de41cbc2d31bee011c7c983690cb60e5a0eccd81229a12dc2a981d90ed63bac41d865b09ad154e6c0914d0aa63dc42d88dec8aa7510c6fb4551808e187c25b842b267a19642cf8839106e20ec15893db0a9e154c2a8892d10420c243b586bf0b4a371c9a7806b0d4631da2e6c047016e10ac0fb851b0ea241ec3a98385071e16da2e4ceed1ba6296477b459f8cb22c621fccddd14b23cba1efcfe91c0229647e141f9a4123e420eccedd055e37420cbc1d91eb5047632a8047096e02dc0e5842b0b7651dc40a881f22a244144108771107619c49c7934f291e01b418487470232049408e86c1047207e42f3887710f221843fd859f032e4a640bb885703e1055e02684b70856055a0cfc86f10964cca083d2cf222215cc9cb83df047e041c0cf83f90f59170e25b842b28ee463c40a45c18b623b9a2dfc8151042523c023881f0ee201b411c938b096e4d3c08083b50cb916de0bb80b703ee0e143a587a322b9036605b81fb140e06549ec80d912f10e2e3c0882316cd07ee026838a83730134215888d0f021e0c40b8749104a10ec21e81f703f606e42b945b58856187c94f4257a0f6187c12b40b3808e10ac5039391253e10f4883862b016516ce18a80bc8b630ed444693d9087a1e0c353876b104a22249bc45a3a596314c4b4880c8b43196c72d457f83ee0abc12d8c590ed202dc3de93e71fb5109e21386708ac3296c7e74427876a109a2afc59521291556a2190588a9b12141b445478cb63cca29acf211bca0abc78c45279bba375c0ae8dda8a4b37640378e2689fb15841f144fb9c46057471b440b9e52057478d41ff808e117425b84d72676531c9a681ff106e102c664436985624fdc12d836889ef0d7410581ae891b011c090848d19a913be22e8e3e84ab131c12a44eb85464b8215ecb6903c503e60268c5d096e4cec26b934d298e0af441b840b0b62441c41080f90bce5004697939684af095c84a44e384be4fe224bc65b218d12368c5928a889b2234756442d9d7606bc6e643c589960f14037436988ba12dc9fb823906d1091e1238ea4878b0b4c2164103801605b408183c51d7612a446192911b9a39e41608c1e878b3a9c160814a8207040c1e2418b86ba3b52081c1030016062c0b644339d0e45d473c418b9d4e062c2cd8ed88207040c1e2c00b1daa002c1aed4551d75040e0058e6b00163b540058ea706ba040c1e2810b1d590f1600583c502d9040e22c816d00160d7475383c500aa3b44a2585dd107220fc42085bd0b6a1e844038817136a1ee421d8103086639e2081c4f90b2e311462084af0dda13ec7438ed90cb6040ca558eb2886711d46ef8ed904a6196c64543c59b9a3b442cb84e286bf131c12a883486bb001c735834b810a131c76a82558aae3d849564247a8aa3a72115c4af0a0213aa08fc44d1c79031615b85348017002c08f816d018a08ac12391571b0238fa123c45d08662dc429340c582da12c4062915724f238fa062c22b229a091c25b842b08ba011c93d81210ed21d9c51e88210b2e114428e91571e6243049df80c51fd5091e8ab8f928457455c82d411f801605b408f8459009a317425b842b1a5608ac2dd9477103a20548a887c30ea6441c41081f70c3e125c97d862f280215cc9cb874704224d44a0d87fd057e0af435f84ef06be1b742aa422b8456)) (q (ReplayFast.packedGroup 6 0x13a119c3190302039a0efc46903bd05d6027811b0466072c1868e3f01db013425b842b011a258c3b9910710420c249678573272e1afc2be80ed020e05d4523430d809e0a1400584b7011a1d843b98653220e444415a8b7e8467115c0b981df85a601040ef417388ba059e8ef8e3e8237059ca2a804f02ce046c0b9823305a6010425b80bf120e258c1858d79038a0aca185c59521810ace7ca90c3097a3fb2119c10b1c7d05cea2a8f3082cf046c02782d30082093c11984cb0486432208dc04f08ba046c0b3810b28aa38fa0b3d1df28aa377208dc45d009e046c0b3804f0216117472d86551cad059e8ef90e31bc9046e22e804f096e046c48382d3008202fc0858e5b1caa38fc6fb859528b2017ca72411b85a601048ef8ddd1bca2fbc25493d50a1e02342d785d90b961dec8dd8410809f013c0b3804f20a2046c5df811b009e05cc22c88ad056642546a480171e46095484842f588b2126a159c459096e34cc84a41738236116442e804f086e132c5df81cc809f013c0b9800b1d4d05ce0b9804f0cb6002c76c4173823611646a1804f06d205cc158c00b1b9905ce08d804f0206116425b934d09f205ca12bc00b1cd505ce0a3847519da161c5454079811a1ddc3b587731042116499092670d4e12dc1dc8889224d013e02780790235013e02784b7023611641e485a10ec1013e08d804f00f305cc5b7404f896e046c22c83b9011a1dec3b98761177e499c3e188210ca6196c12b88ad0e12013c0b6830b00a311d403c404f823612dc22c9321028e072c2d784f908ea150c28e8451089e000c028804f0bca237c308887704a61e6c106833513e9095e265806f1e95059e0058eac8237046c12b816684b3017c52342478aee1fd20b3d08502370ac410a82b10236091c1e4808d234a20e425b84d90566059c278816c82cf430471f8475011a1ddc8af8773220e1dec4da842b028e49a4281804d01464b3c15c818518a63e4c0b382f505c5059e6b78d731c7e094c12c841b0eb23fac02f80b702cd0bd61fb81ea8567165486442b18236091c046877b131e0f2446182b128aa395a158cc13181e12a432c850f27aa16bc2ec85cb121618da123d05b0236091ca2a9074848f07444618e228237046c0058eba8237091c08d42af8ab215a2123c00b031629644618dcc8237002c74e88c3048e516408d42aba12a097e32a850c84af3524127c46903bf143c9ea85cb0bb206d48dd838283b31ce40f141d1896e11741dc41698cb60e320b3c207029a16e20a5c4af0e12490c323411b8016371473d845d0aa102ce1c080b510d1029e1598a50814351ac0b64073896e22ca005c4b100161b3c0448103001612c493c9157229a132ca0180e300e6117446d8459049e38040e88df080173604050800b08b213ba050c98b001501de49f8dc68017360403980890016455405380a100ee3c8a005c0a1099601dc8ab8525039a02cc0b6811b001502ce265807701420734039855d096212dc67b8f1f0ad613e468a934c81433604258832700e6022405081030aba12c404184cb19ee059c26483e30aba12c433d856f0c7626ac93f40a1a2ae01cc04480a1014f33dc08140a180ee01cc2ae84b123e6029c32c80a0814f3cbc2838534814312dc053934d1e2501de0a591550c5201dc039814b01664254050909102cf1574258909f04da52240d586fd02d20fb41c9858f0a6207aa050c16701660274039855d0962020c26585750b2a13241f18619014219c484240a1809a12dc2158839106e441c41080a10b024e5a059cd8102ce052c8aa914d06fe196c7d88e5b20ee02cc8644167a8b201ca0a7d3a90f0d052e6c084b1064e455c039855d029e12c404481030396052c0b390830ad613e421d8815140e04ba0b3ce5700e61574258856b09f215541da843a8297059c68a814a82cf19640a5c0730aba12dc02684d7106e441c050818502ce00440498169096215bc1dd82aa814f18a405383f8825f441c41081068167013421581d880e712c403986cf0165047608e8f508237534c12b40738166046c039940322ae3fac7e6815d1fc104767aa815d1ea5046e059807324ea401a06cc59506c219c2059c11b1fae01ce69080730017072c005407381b24534215816d00e602dc059940322ae04bc0ef8047029604740fb8589070a42620a5c0d900e602cca0184b10d9e12dc215905702ee0e149f28a030a962f5c2b7411d823a052a124c1f70b11077e25886cf22ae500c6c085270492388c0e8c177063228040dcd40706520dc40f8412f816605b425886cf22ae01cc06c84b7085601340dc812f04da51ac27c881708760bec82d412f825e02dc0ab9070837303646c080b32806455c25886cf09f638fa097c04d0b6902ce8ab80b301b2046c31484cb068a4212059c0d9023604bc05981b903be0bd20dcc04d23ca441c41b8d1510c504be08d908500e602cc05b80d90236055c6a38d4b1a2a07fa059cd81023638ba039c16d0166360406c8629023612c48a684b7099610ac097940322ae1b3c0dc804700e6458c0e8854f229a3604a01915709621b3c0dc8cd71072218c0fcc6551f6101ce77080731db904be76f915700de3dea059c16d1b020364258914d096e04bca0191570d9e06e405981d104da51ac27c881727b23e4a0e8cf8f214e05747ba40b3809a18a425b842b0166) (q (ReplayFast.packedGroup 6 0x3fc86280ff00ea4214028804d001612dc5174051a10a013c00584b700a2115c0968f31213202146fd825502da4324105817f0cb65392028c27f02ae3cc484c805102da49a43ee90c11f260d3c8644051842a01420abc5d70332194c3b040ff80162efc07f4155835204be13f803108ea051c90d937300b21054190868481ff132c07f806f039a12145b7800a81ff01d40058bbf08b2002c25b812f212a3c8c4b180ff0b2a05b49349090825f1164005804f096e258c5b7865b1e9a03fc166816c81ff021412a820a81f348d4005405182fe470a005c04f15da002c75d80f900163aec02880ff009e081476c859b0859014600580511daa03e616080ff025e116407c405180a2046ea1a804e80a311640058ead02aa3b54028811b1b9905560058ead0c4204ba028c0ff0396001c027812d00a104be097825702ae002c0cd8ebb0c5203fc02782050016132c22c806f1da203f42cb81552895066e0058ebb001603fc76a8157009e08140cd84f701f9066e00580ff1daa013c1028db9035e373407f81cb000e013c22c8475025a15142108bb8825b11d42eb827f0c2e12bc38482a3025a068c23941998e120f2a0c5c4af2955055e0058e6b02ae002c75d86290016132c03780fd0582002c6208c4506e9055e07f81cb000e013c102800b069639b460c8e691cc6166c25785d7045611640d7812d24423704028c54500a1055641c88371076205c410876b078904ee9f7812d8546214206cc5790aee036207fc04f025a0b4c07f800b1daa3114620816d040a2bb48ef8ebb1b9a04ec73582c103fd04ee00591df1b9a04ec41b82c110c504b607f816d00163b5424f8ead009e12dc2658aed1d761164037812d1cd620dc026882108a214740aa89ef09c637320aac4f9269904ee6238c43017e07147688e870c3e17ca097caed009d03fe0278205001618a403a80ff1882311c6228e6b0bae12bc09782d305321984a1a92210406373476c845d02763aec16886710b2a09c4768413b8a1648b2097c04f0c5208140058ead02763aec22c812f0016013c09d8ebb08b2175c02684b704fe11343c19107104a20dc229812d0bca194c131413b8c5210dc0c5412f8b62373207fc16d009e002c07f87df1d5a046e314800b06ba154c76c41078c4e13f2081c625267d03fe0b6804f059a0ac207ecdcd021639aa06cc8b7259d034672b9093073a431203fc4af0a264c8c2d1404f801601fc75380d9009e01fc081811b01fe034407e84af259652242ba81cb00163acc73c8319027611749ec8815103604bc3c880b702ee0392068c1cb001603f40688ed481ff01fc07f800b06b903fe083811b00fe11740058c41188a3b5416080fe820f0364027807f020603f600582d3008202fc73540d181a211743ec8815220e208496781070b8605540ab40d1808e117425b842b140e10f4068910710420c240cf9111259e4f3c338819b03321afc11f883b0ed601b446f825d0fe5034622e8a07087a4f64353804708561d9c41b949100da19c412e820907161d2407e80d109da0e220cfd10710420d0496741658e2a1bac2ad83e281b3059408d804708ba01fc081800b08563b444838e7901b23b620b2c1650c5201fc005818a82cb01fc00581651d7201fc0058ecf023611740058ed70b2a11a45434165823601fc00581651db2195476885951539059622e800b096e194c4318ed91d763b4441b8595104228f49a781190a1e14741b9411b80fe046c158411f85a6010405f411b80fe047c08140a982ce4f5203fc04f05a601fc610811b01520234093c459096e1dcc3bb88210ed645449e79127292210ec21e823906d6169435387c88153046c027807f08b202a4711411b80fe046c55a811b011a013c03f84590092308405491a5107219c4a25859b05a6059472c808504aa395208dc07f02da046c093808c82e7011c22c805f034e06dc2ae81e909061a1a093c1c308b212dc023845108561dcc3bb876b22a2449ca48843b087a0974104810109d216f43d783888237023403f8459009e012405482d302ca469441c8671017e1ea472a407f80fe046c82d8173129e049c96294551eed05d6023845d096e1dcc3bb91a510421dac41c93cf269e01ac03684d72896135408082390b361972093c11b02e6013c023845d00fe0b4c25b808d0ee61ddc0ba88210ed615d49e7934f00d601b40808127047209840cf87c682eb117425b91a51072097ca25907282e701fc08d905b02e651544618e2082e712dc46192c51bda267c8d2883904be389208dc11b009e0b4c2ef824e82cf172c2c8411fa3be013a08dc07f20b503b614e935c80ff02343b9910701da001c0b6804f0236515408f8c95250a0c5c96781851c7e198423a828528e65154257808d0ef219a4860850104565324864859b1fd642648ba817f08060cc47c981e3063204645d3807f16b1047e08d945501da05b402784b7023e13bc4b1859b28aa432208fd45502163cc208dc0ed0236230c04684b702ce047c3bb876b0ee62084023834282cf230c22e811f811a469441c816d096e395c12f8e5a823703b40b6811b2192132c121838c823703b40b6804f096e046c2788962823702348d2883905a612dc22e811f04be39040858f3281db05d4a2a8173009e046c0e580ed02cd05ce0ba945502e6013a0efccc105762bc20bac17503be) (ReplayFast.packedGroup 6 0x40e2e78102847312bc924422f8d822122116c229196d089635f861c844343447638f3d1c9242540828a30842b0b5c52e41c98e861cac542410f821e0722104c11706ee04f49b9411189ea04420ffcfe302f2425a0f9cec10b2a3afa088c1110a55075e53d8a9d0e5a2a8a077ca7f01de2aaa0eacae915ce1c9c57141c38386075439f872d155d07565548729155907460e882d905ae2b520e8cad305b62baa0e6c7430e562f32075c1e9194607c2074c0e905f203ac58741c394fe0fec54041af996609d41cf83a714c5068e38682cf125208bc3988bca833f0e8c324419ba89620f468041998f86457c03141758b5e26020b9ca4114860e6c5224159a78a1fb20a9c18f02fe03ea0a7c4010b2a3d92098d0ab1baa3fda095c319024f05f4577411b8b36165c86b40ff8632060407f4105897212ec79b4101870a0e3c56d40ff844a039207dc59918dd03e60a982a4809f153c02740f7895e0cc435c87030ae103ce0c28381195d039e153941e81a3063c07b40a180be05e47ac407b895e191c181856880f312bc384818b0606191a039c8f71a0101b62cc81e2809f0e1456d403f84b621ac8868783019e01a2010c14f10d5006e85285452326406a00ac13f007e12a428c80c30dbe008c8f680150749002e0278aed00e6002c00d802103a2011c22e804f040a12dc21587730eee4694410876b10724d3c9e7806d00d613541b58239020209843e3886f1096179c33b861b048e148a010c00b00360084046804708ba013c10284b708561dcc3bb91a5220e2084184876b1072444421a806d09ae0b5c60540218042002c00d804708ba013c10284b700e61dcc3bb91a510421dac41c934f279e01b403584d709aa147411c836b020201e47978d6d00f60b4c0ba826102da1f3c4d781c50f3642fc7f484bd025501ee2658497039901e6027800b00360084039845d096e469441c84d50ee620849a7851d09ae4f3c02387770ed601b403581190ca601e4080836b0472094c2f2820500f6028416982610f9e1e6c09580cd0bae0e840ce40a180f605b4027800b00360084039845d096e469441c84d50ee620849a7851d09ae4f3c02387770ed601b403581190ca601e4080836b0472094c2f2843508560c2410280d10142033409587930f321e542eb875f10b61f3449d86110c1e0f442a4826109fe14e436b841d05b62eea068c5471e3d028600d845d096e1dcc410934f0a3a26bc257800b234a20e426a84d70ca64f3c02387770ed601b412985e50042013c18585d70c22183c29c9323056501ee00d845d096e01cc8d2883909aa01d4010944b0b363ccc0428255218101e603c8f2f186e3e444a7816d135e4ff203cc70906f901ce046800a8043002c0108c210036074425b845d00e620e468a84d68043002c010801b08ba12dc03981d70141008600d845d0016013c10284b700420b4c03d80730ed2208c0eb912729224d3c9e7816d06d608e4024810104c205cc03c40738eea002a010c0210036002c3ba845d0016013c10284b70ed2208c0eb912729224d3c9e7810106d608e4039907b024e0984689807982621f3a039c00b009e081403c40218016006c027820500420b4c18e865300e6207c40b877103ae449c0b68253236d01ce00d82d300f6002c0278205063a194c14a82f513e601d422e843d1be616bc1998073082e46dc0b993f303da0bf41348ca7062501ce0b6894f1f59008600582f50036132c037854d0399006e0108e3f00162efc00d405180764daa00dc00b08b2008425b80d100a2006c72b4051899601cc02840d188b20084005804f096e12bc0688299011a2dbc4b187770ca6454421e85af0c9618a403a8c131cb616541158e5481a30084717800b004216845b7407b8016013c1028127011501ce1dc852480a301bc6f24021809e0084988807301fe0084005805100e6308402780d101f10086027835100e603fc0058021133e12dc02891a51072097c0398c2121910086010800b00a201cc61084b71f0a44648d2883904be3e52010c04f06a201cc07f800b00a201cc610807b00e603fc027807304ee03e423682950bb646544ee8119276a0c54018822d03e600846288c9b088e1ae427c861701e60b4c0ac8051001612dc889808f03aa0e043b98777234a441c8af8839259e039c12f81851c223d7a07cc0730016014461084b7023503ce0278073052a042c13b8051001612dc079846d0bb6111c8ca93b509f2277418a8119011e1ddc8d2915f1072039c12f8eea81e701cc00580511842042c770899f234a20e4005805100e6308408584b704be3cca039c04f076e01ca068c17f02e2050c06886db250e3f6a068c46b0a2e495407989850442106a039c07306a2013a039c00b009e03e408280731a923dec69e80d080e703ec02880730015041607d8bbf001503ee07d8b41009d03ee07c80fb001601ec0b640fb81f20144314800b009e12dc265845900de0ee46a48edf18c2034602f818102f6034483d40f98016041407d80f92109055e0a38155025d03e607c810482ab103c0f5412da34a20e41554105820a116422b804f025a37ec798412d80a212dc005810508b205b408dc08f234a20e412f90c8820b014400584b7020a34549de40ffa3be05b2068c15502d90146028811b00160b4c03088c301a10146461805081e7145c0a180f280a3))))) (q (q (q (ReplayFast.packedGroup 6 0x391c21484af09724e8c12788370b5e441c32594670c32112c4d5819f1df103ce14f936101ce1e3c31386250b5e0bdc12781cc81db12bc75d92732109031606280a502e612e42ca810b0016329472340e58016042c3c785af049e391a062c02b000e03140728f23203e270c7eb80ed018e41ea076cd4d00f3062c288850524c601e2072c0c50056012422c816d01ca3cec0638459214103960248457095e00ac0038709053a53243c7866f093a0394142947304f61022072c04908b20a0472340c58056001c8168f31210a031484c80c782a605fc5ee40c59aea030e257870929921e3c313827b065500ae01590e10056025e00590d4808333b40a38100805700ac02080972176030c8528401018a41ac0638ecb19ee09f47fe8fa50a9e05dc18c838522ba20141d440c7a14a100416984af01ca031c72740e5a14a367c6cd80e5027a3e92072c1811a260c643bd8777075a202c8af838107662f7c3798ffd228202dc0c280e522e213e42478568818f48e486740c58082025c06190a5080242ec01580c7018a3e92063d1551d9642948ac8ffd02f20e142d983ac818b03141668e4e818b455476590a5030210048aa8ecb01221dec40584af214a175c85188eb09f219e499186f3138e3ff2061c0971b3e366c0a540978082165432d8a9c810345540ce40418056010404090bb211a030c85280c520d6025c0858e4f0852367c0778584818b1f7c01540c38056042c72790bb1b3e0a7420b80ed06020b0c1628253018641ac0fb828323e2433c43a845b1e19030e07682c505860a7420b8301010a104c0e991f100b621d433782170dfe031a040c02b0b2a12e40618081014a10a4062907b01e63ab467b827d1b023f5c7c180ef1c5d03ce6a68041194a38bc66780f3027b1f7409e8101850e122c0f3837a81e741ec1028f83063233b423a93f117590316102802b013a49d406280fd1d66117c07989071cf103ce93a81f7013a03f42148319226216bc0778e87036e101c5ef8875247a095a077c3190a9e16dc1c2817722ba1e9c0cc87a2818b00ac0858205097216546528e37018a241c6fb40c583ee042c6098d130ef61d4c08081c51c15029600590b2810300ac25c85950102029482880ef194a0312052c4b90b2a00ac93a80a50056042c65287df1c4503be8aa8eac818701040618d4d029503161668e2e814b1f7c7534081a10a1f7c82d402b818a438405280c50102366c8468f43005613048358d8127c2393c852804504b610041e340a5818a02046cd90bb211a3d0c765802b098241ac0468773220e03bc852808d0ee6441c3bd875303ee0adc481828b014a03cc7fe40ef89820adc448926f0c3201e47fe40c5810218a403a802b018a03bc6c090c1212241c47a38e550cb6117ca2640ef89721654062862900ea00ac0408d810282196c0778f311e36379c22f825b12ce531c27c85af05d6053c79440ef9b0205040df81c903ae196c2ca807f01de37dc71b831908022ebc24a8bbc83af18a403a82a716e6039c17b80ef0c4e18940e6cc130f39072632d8d8109722fa471f41bf8972165482d8e2308be01145bd93ac828316548428f2320a238bc5e28185032a03bc8ba8fd6818b02040a080c4835f44e404640c58c5201d48488ed11b563d1c32d808d0ef626d40a580c5214d0506040814082971c242578d3f0295050625c8595028216540b9865b029206760058ec482e7002c84541419e4639ac32d947a81df12e42ca842908be01149d1827306c23e0a040d27501023b2c04080ef1d763b442ca8c031cd605048ef8dcc828310a422f8bc5274601140c2819506c210ca077c08118060b4c020802b1d3a3a8c2ca91df185230b472f82d31b8a117c16893a281030b4c020802b010241ac8ef90e11e86030c1698041005603ba08bc1bf011903be85284af1c9e023403f87730eee3e94883915f06320604650833d1ffa06149918fdd17b1025e4838fa481030204140809723be395204bc0c305a60104015859505024c7c8ef8de71c6e01fc6fb8319030249c40ef8e0a810343049f580c305a601040158595012e416c84c896308ae020498994071f260c640c08a00812f12bc71f8f3120b6426404687730eee441c8af833d012e061403f932317b23e4c27c80b50632060407240c3895e1c2414e8be30add025e8608f311c7e4e447f5402ba2aa2d0401580ef0e12025c05e813f064603aa04bc02b012e43a40058220812f03bc0158097125e0504384826304c2099c1634097812e175c077870900560b2c49a82050c52070c08b80c3214a100453f81c914f5045e0158262812f175c07787090dfa12bc01589350c96189408b80970f3a2fd208bc1c30d86045c3ce81d7264608645eb81728187196c10a8aa514c2171c2fb8a69083e2a9a015c29901de175c13c819d1b12080c986892f007600ac06140ef866e03bc84a837d2156175c25786470c4a189c24c91490596073410a821d035e52cc1ca40ef8bae12bc32386eb0c4a189c24c833706fa03ba133c65b04b9098e845800b211903be07781cd812e39ba077c0ef039a075a12ec25d219d0986852800b2141085618882610ba20852130ca7f05aa298212ececb111e3d0a12bc4831469093e22f85dc848f099c1b2424384161d3a088c0110221073639b81cc820b12dc0824241895e140211fc3c10481) (ReplayFast.packedGroup 6 0x10c71c402b805601640158d811d9500ae015804180a2006411480408057360400c865300ae09740159489020a002ca3d90dd0b2a435202bc0190136015c333409b9b020972047c5bb22e501060a3804108ea121a03bc3190302037a02ccd810339015e0058f3b00fe12bc00c8653029202343bb915f0ef6202c00590a121ba025c7ce84010b2a06041d990d50de603aca46942d1fe901460a38019045231940f8840f19da11d40f28115126500ae3338019803205cc8468019803247dc00c81cd00560144934800b1e76002c32d8d8129123b148508401056e06ba028c1cd003200ac6c0926904b900664618018803b11e423f88908033360400c81730039006600c801d004f002c86c401980323aec00e8019039a009c0058f2b24d214dc857402789760274005819e803311d40a38027003200740e6865b00a2486c13f805900ae51cc0058c35039e04bc0ab81b307de0fcc0f98b9f03360dba028c027003a073441a865b001639945278e9e804f073400e8537011a1ddc8a8877b131e002c41a80190cb6009c79b8c6b18da054478a8157036604ba013c325003900660138ebb003a002c0139097028e00740058027039a196c03084010dee01dc10280312436006404d805110da023c8e18f8b0ef611849c1898f101620a430d8637076620cc35485c480a307fc02881a280ef073400e865b014d009e00e802700ee20d40058e6480ef002c75881cd080212ec0a3865b014e486c0218020804f20d40e6800b064a3c941e1808c803b42346c08027003a0cb47a0401d804e00740e6865700ee035c06d814700de49a498a8f8d1fca42dc38b8c6481b7195c06b8c7118e63cb497b86f30ada13e406d8dbd160210fc39d8f1715ea103c09740db8ada13e46398c710352238c0978f1681af051c3ab80bd186e0efc09993271e5a3c5c2dd81be803b00747334077839a429437b84010cae009c03b80d70142507206bc1470aba069498a80eb214a3cfc772818116162bd4182824b0a56054a03bd0a502664a1c9348ef502f23e1a013c1d301ce04a406b80db1d7e073403b86f30ada13e475f8eb5187630e40a5818503664b3c0978781004e3a820a5c4750ada144484f84830aae051c0aa85290b1a055c8da852f0b5101de73b8657028e077c0f5818500ee4b3a094c0e7039a195c06b92f70de6427c2b684830252075c7d24129828e06ac9ac808d0a5a1dec4da819881b7036c76540eb828e06ac0f440db839a195c06d90a481cf073432b80d70aea051c0e58061019a039c0a58abd16ee1d6c09440e7805e073432b90a508020eac9658757017a120c7b186b30e161b8c18391850366247c0e18b63163a14cc10440d783a6073432b8133028e03ac06b80e683cb051c1498cec81af27dc5288a1101ae29a41de81f083bf077c1e0892f157a2b9406b8b5a83bf2b1c5be8b0b01ae0ef45d840eb828e07c4075837919d9075e32b808d00be1dec58089b50e762202073c09d01ce3e82099c02f028e04ca0e9cec9111e43320e7c415081e0d6a0e6c11121d107260058eaa838b117ca3541bf83ca02320d1d09703023e2a0cfc8b31e5503de0b884cf1fb5031e06380f72191066e16a8bbc818f43bc87490ed018e066c0cf8659097201bc2148de908be187c2cf84d7269a153c41c84f91df624b4994419f833643a452f8e5a83373604063d0e900de031c876819b1d360914736419b8972090c1eb40c7818e01bc7a640c7a1d2031c1928a5f1b9d031e5a080c683332f640f589b90835031e8748659018d054e5808afb0af62c320a5c7570a260bca0a0c5bb25ae4b4209ec4f90de6220c968412b8fd60fbc96440f781ee044600590dc82030adc16f40e781ce39da07ec04d047903de8ab8aed11864f542d78e511d9a41b412d898081db04845f340e7846a3b92072c0250221031e1568a50818b51ec7624097a0c6428418c8f9c80f35154003c00721c2025c003c02b000e03140768079018e4294210854501ca15748aa914d01ee41ac0958fa481cb42942cc908d0eda3ff2063c70918be039c36180c680f3039407680c5000e00ac03c40c786920d543628423034501e62cc908d1b36367c765840501e63ff408080fd011a01e43bc90a50cd205fc0638c8103c63d0c0c2811922ea3e940908e4f00aa0c6a07ec4af039e03f42108b64820342340798ffd080a367c6cd8599011a1dec3bc880b0cd201e4852842102fe031c64081e31e86061408c91751f4a0484727805515ea1c7c90d91b3076503f625787090316507c324827b0d6a498a079ce1d22f64d92076c4af24e6031400380ed214a100c2cc8ecb02fe031c7a1810b1c9e022c3bc86691902078c0c2818902423ff48ba8fa481db500ca6486250c4e0a7416980f91b3e3b2c1238fa50f3a062c4f38ffc81cb001c85d40c5800e00ac81e4007818a03cc005840501ca196c169802b000e363c07380ec81e700ac07280c50cb60b4c0038d0701ce1084813840114fd0396062802b01ca196c9f68839234a002c0468ec481db108453f40e58cb612e42ca84d9107246940468e98818b031401580ed01ca05ca073c083095e039c38482a7092209ec204864881cb12bc0b680f324e6027425c859501fa117c9d1824f01ca21042d78eb30f72100c0cd8e8707d639e40908cba81e716540b68007033a4d8414f800b01e6)) (q (ReplayFast.packedGroup 6 0x3812069c00b1fdd031600590ce8187002c7cb40bf80164342053c00b1c2502960058e2a812f002c8334081801641b203ac00b201d01660058f7280a3002c835402d80163d0a00cc56f126a2f52006c3e10b15002e00c8051005a0214314807504aa003402c800b0416022486e877f0cb60312006c00d001600b4085908a805b002c79d84cb001a00b4040800b012e00ac845816d02d24372040c02d0102014204bc0970019026e2028020812f014413b82990bae1984984820100a2175c0068137297d00b604b802d0016034c84540978996026c028802d0ca6025c0038110812f029c052802d0ca60064005809d00a218a403a8d8f0aae030c850817f011a1dec3bc880b0cd20124268822b21ba01ec20186f319020ebc1d981870702025c63a8ff4805b006406f802d04160522016c0df003212ec05f80e70416136441f8837136a441c458800d00a200b495e939d214d039e00c84bb1da2063c9f68995106d02fe06f80bf003212ec028800d21223ab42cb818f005a4af426c907b10821ee484a80fb02fa044a06fc019001612ec06f8089018a166c86e40df817e006400581cb00a205cc1208ec5095a5354850809706620ffc86e84210b362e9a05fc0a70032002c1c690dc814f003402893610339014600590d9014a0034265883500a2016425d88b300b2029c00684cb0056002c80c84bb017d029e02c80a700160234057816d0976469441c825f21b902fe096808c814f016400580bf02da12ec04d80a70119036e25894b2817f477c0064019803205b202cc0590019029604d80a48033003404d84cb23be006204dc8c30019015e37991ae801b015c0058ec5001a02fa02bc08d01b61dec4c7809b001a0a4402b40db801a029204dc00b1c8e0034005809b2162455c06d809b001a002c57690b081b7026c006805700163b0c830825b216205d49ea409b801a002ca2a90b28063158c1f1400d8062026c00680df01b502ee2ae80bb0f6d037e02284bb08be20aca0640db801a026c06d4025a2b6144c09f89070076182c07881e9116a00941f2810e81b7132c169806f00a1026e04d803081af1084093409b88be0034005809b01ae05b406d80df16e6534c2708f9d20c6207c090825b2795037e06d800d0136035c0b6800b08be42848aa914d20c6025c12d87e527be002c06940db8136067206bc00b033a035c9f090a081af4554005906304b6117c86e865b0aca053c79d916321a9026e006800b01363cec25d80d68137003406d809b02d9036e04691a51072117c00590f121b9026e006800b0996026c40980d787ba034e32d90dc81370034169802680bb05e47054027a60e06c4a71805d23390036005908b004e12c4939800c80e3155c29f84c70135003626580f900ae01c4013914d2806117c06f800d02da002c08d80d32152436c8698f9b02fa100c84d944a81a712c436780da801b037c8a6940309621b3c2148cf7001a039c854400d81be500c25886cf08be003424791ed0ade13e437993d922a220ec069865509a64bbc838400d8f6e00344a685e109621b3c21b913d05860ba417280d70d8e19fc34586c30bc6183a073d0eb20ea3eb4077900681bf500c25886cf08be458c29f84c702da186445283950016037c86c800b0fb220748a8875310762dc409840df801641947e28d3720a9035e2f0813905ce07c2069d0ef05da41da013c07100ae132c07c802701a6002c26584370cc2001c86e40d3810a0952013c05701be009a038c0e724ea015c07380710bc20a6c14b845f020901c60739275008a04a4073805708be034c62e90eb01ae0a5c022845f18ba01c483840d7a586087c022845f18ba035c19c89d90ed2205c21d84f9289e40040388fc881af011422f8c5d1f5201c47ba40d38252039c02b812f02da0a5c14d8045097612c422f84292296035c07180eb087613e42b6856b0de6152c08e8ac52152034c7e5807d20dd034e85483190832034c95d411d8962117c06b914b01c60a5c14d84bb023a3614883883709ae07e47d6412f8bc2039a08ec197086e1f6408e81951ee904a6028805701ce04a422f800b025e0a7c961816d1f3a27647fa84ad0aae12c44d5927f213d04be02b80e7001604a4258816d21b201c436790628253117c93a940304da487427c93d9102e03ac082c40b1e9103ae25d81c481cf015c22f80490339037e617819c81b7002c0b690d520c616ec12740718976117c2dd87d900e220548a8910710760cea06bc4bb102e071202bc1730062015c05fd157014902e628784a906ce28dc29040a7a34a20e412f90b481373d841154057814a132c07c8057033a026ca2a816d00164f5496285af21b23e7486e817b0caa166c4c9847b29c9026ea2a800b017e516486c90d51fea153c576945900163fd428784a920c6241c0468f9d0ef623fc3a98185225e11a438980aa80af015c005809b28aa436204dc4a90c3e0674046877b131e143c0fa4057833a002c79d800b21aa002ca2c8ff5008347bc9c840318016391a015c8c300330104015801920fa0064015800b20fd00666c0802b00ae072402b809b0056006432980308137015c0158cce80af00ac8464031a40a3c8a015c02b059a00c402c809a806300c402a80b9005500c604d803100a3002c79d4031813600ac00c865304fe00c415b9205011a115c3b991072712) (q (ReplayFast.packedGroup 6 0x3fd404380310c320a3c14683810006027c0c2824101910016002888f018900160098179000a046c4cf8773220e049408992eb013a098c0528779057e08f4025818f259e1304a00866902f6066c695804902960734413859901721d7a092c01302f2029408880050236098c4cf8773220e02742ab81c9018a4b3c024818508ae32bc5ec828507da106c10d91670b1d02e609181dc814b001400981790236243c062407792ba0982002c8c3022211a49ea85cb15da0144254850f08860044009808d0ef61dcc3bb87c3220e457c002817302f2055ca3389f10225001625480cd04c201dc0908004803311a425493d50a1e16bc2e585d9036a242c31a40138032004c0228d2b033602e40cc80a50ee61ddc883910510421dac09c805f01f602dc3b281910326051408d8429018a12fc88893b708b6449c118823b024a48a49324145803202e4a2a81988273006405c819928aa006405c8199027213e466041398032046c05c8199014a1ddc8a880130876116c06240078cc2001c0e640b9803204e40a2811b002612fc2158045017211a488e82fb00a1051600c80af02c6098a09cc019018902e6a2c80fa814b00640528d1304c1029633d8250814702343bb915f0ef61f0c12d831901490066237809d268e028c00c84c30aae3d84007808d0ee6441c2a081f4801f521411484a30986143c8d4948d001e0f9c05c4019a68e0064251846f002604e4a2c850f23422a6402f81b50b5e42446d4907104b6022c3bd87c304260c640b390a68273028c00c90c08147028c9a38019002604e40a2908919fe421a0a2c145212104e605180190272223c67f90d48147128c23780a3290a194c84f86f325ed051622d81fc81474d1c00c9091028a006600c816b28b2028c9a3908480330064051c0a302d50066251816b0aba15d42378013034a116c8b2878110460cf43f885830afa00620d2d347211505ae0b58013194211bca408fd682d711bc260816b091e4ce44598138814715d4251801329664c8ca2c86f309f208d409c867b0dfa1c5405181811a261dcc883833d030a2f640728ac88147426485590a10146480a0b5c0131942128c2b5805f002613e42878feb0a7623aa0a2c16321a9015e25184c3290a155ca4683e30ca6015a09cc4a3002604e402f923521b104e6991945909f24314990845b21b102464f0897d0f02469440b83b10115004e10f84f3038e087c00980911c6e060409c8e47246a38ba09cc66306c5029607f81f1042502460528e3e8027029471f81c7043e06940e3821f08ca070c009809d06da088416584ab0baa514c67f865f0022123c12b88750dfe24d41dd83c102d6017c0488773220e08249679111030a164c0f583f5028a17ac09c401386da119411082a109561754a29865f002618341e982570dae1bfc144834d02890886363834906b20a2415041c7838e087e0528111043b230c08d41c7a68e071c05284f31c7e1194717808d0ef61d4c88e82271c45071e2798e568387198c272418da3be0862052c18d0386477c27980a48387063404e8111038638ba0c6c2d3024e13cc4478e46824f00ac08840b3830a07dc8c7874701664d42080c25b020101de130850f0952049c88e844100ea497c2d780770632084c0338a6681bf509c13040a78aae029c9b789ec814f116c053808d250a1dcc0c680de826b22d409a81c6843313cc015421791c6217412d8808842b195c527420188b612fc6c2890916ba1e0c2d78253104a080430842118a9e187c15b920d0fb61e04451420b8b32101459242099c8622a4701420399ea0ce2051c45b0982011440e8815103e20c488388210ee20cf405187f126f215f42c182d705aa1d120ecc17b0c3e478431a873703b108062f2823083ff116c0ae41e18242063ca33928d03c107ee22d84bf016e4e440ca81fb0f020f5489a41f988b612fc2148045289e036c27c86f30876207440a898f220e208418480a304621fc415c851f0c66089431b40d583ee16ec21487bd102e4aec10880d525a107d688890b283e738bc0a08e2283bf187c15b81de814b00ac05241f189f216bc1ed4177870a153c26080b702ee244c9f287a7001252a20f4c1f725f651c496041e7a86605e204cc29f0131075e83b81d71cb5079611180c483af01140eb41df8982153c126929e83af096c886806883a7195c90f41cfa0064a1486a41c981f64a140624031898600c20e2c563115632b2063c65311aa031a0e1c04908ae5202050c4c30141031e16980c681cb007c07241bf8c8208b20d9c32b085d06c60c2917501a101de689877b0eee1f0c8af800584660f340028076835f12c419886b30d72522a0d5c3990396061c50d85ad14b906a63329484834b119c2ea83da8347096c92940a185ba103484f400d801a1632005c00b0141006e005801a833f002c8c6419d801616720cdc00b1b39066600590e4832f002c7654179801640f20bac00b1b4105ce0058d9a82db002c749416980163b320abc00b1b3d055600590e682a7002c81d414f80163e8a0a5c00b08c5052600590ac828f002c85b4137801642f2099c00b1f1904c60058fa0825f002c7d2412d801639da094c00b1f4d049e0058f68823b002c7be411b801642ea089c00b21c104460058e4e821f002c7f2410580163fea07dc00b1ff903ae0058fc681cf002c7ff40df8016) (ReplayFast.packedGroup 6 0x3645cc40a7a68e005c0018ead1d320adc9758787136a06f476c40a5a5b652ca04fc0031d75024604f812f19f628747bc93471f263e0c04893c91bed027e0018e788123005c96a8f9c80bb126431286270c7239ba018cc870dfa18ec11c879d23d9005e0188013002e01746c08e56802f436400b80912125005e018809f0986005c12d84bf00ba00c450e90c521d6116c5ae8185032a02ec803409f806211bc02e84a709bd02469a3803080bb000c76a8031268e00c4252805d00ff1c242b7848f28dd0176018805d09e6005c102809d00fe024467f80031d66373473c8e8700fa3b42048c031094a4c8c2828017040a52cc37e8c690006197c9a28491188e0aa40d9408780063ab202ec00300623ab474c805d1d660ffc00b820519fe3b440c7809d05960aa415b8b15068e2d4202ec031002e000c74c83fd108639e4743870f1d8900c60018031032d012e33082468063005c0cc8031007b4f841304031806249d41318127229a011412d81f7025e0c6410687bb220e44dca20403182f249d410281cb27c20984018914d035e098c09783ff0632035a018d27527c2098401e80fa802f005c018819922aa01060018196807b0274165826307fe0adc0d54017802e00c200fc79d055e1e749f78ab2802f33ec0018ed5007a000c6e6833f003e000c76c803d1b9a13cc2388c47094a1c2400b84210082130c2ab81bf09b901060018e991d5a101404e8ed10b32063c105812b056e2e4a01ec36d0006027475d803d1d5a11bc67f865f003e24d47628ed905960adc22d8b9b17321cac5ce403d807a1244899403d80061294623866318860a64920864a801b155c25384c3274209b484f852d001900c6028801320e900be22d8430803f11bc32f85d704ae4ce2007c2b7103a20543a9910728e900162378c308007000c00780050986254c2518004803b130c22a4005800604440cd8d2b003a046c0628005097e116c3ba8030800b072c001800f000a04bc289801d0236031494280fb2646120c053401d8006003c00287ef025d000e00e8003003e477c0bc401f803a0314002812f250a4a1c07d401da906000e001801d111e00147c1401d800600147ce400380060314001888f04c5000e001865f1685000e030800309e6049a001c00300ba407a001c03d003e000c86a9285250e400a001c03d000602343b99107003a422c831878d008600bc7fa8187070d00be01e8003003a418c3c68043211600bc0468773220e11dc020401d807a000c017808d0ee6441c94292cf030a007483a8041200d007625f803d000600bc00e88b320a100760468773220e4b3c0c29285097e00f400e80418286130c6d381c4805f0edc028401f811a1dcc883826b25d60adc84540038082000c2dd9093111e4362001c03d028600bc020804b010e0234a6090fd0ef61dcc3bb84f900060c3c4c787c322a2285c109843d062a115c07a801f018203ec80380572005021e025901f03d24112025c253009501764479036809700f40a1802f00820234a60877709f2454421e8457083603c201ec0050079012694b847119ca1332020c21d008247dc02084f3000a42148168f9321664a1c1fe80f7246901060209085218a058c8594041800a512401ec66d1f0622cc7d64031808a00143b487811219004e237832e801f003c0098031007a430408d815b00823faa01ec00f00620114289803d022613045188263009202f43ab80af062a1bcc0cc82f102be037c07d40498226285c0bc403d801e00c404e815b007a00940e79042807b003c0188117030a52940d84031808a00140978fab0946045c50b8185032a3db47ae94b302c232ba00ec8b31fad004e00792c5002600140208faa8027001404e8013003a04bc250850f2645007628b803d179204d2009c0fb28923d72007c111000a37dc0ad80051bee39540078e571c160ff471b805d02b1003e0028e551bee0444a248e3f0852003c70589c31c2e02bc0ef8e2e801f00146fb815b02210016009800f206e004c0078049205a12fc2159455001e004c01880050096199400e904319423ef48d09013008a4114046877b0ee61d4c88380b31b09012e009800f000a46848098031008a00fc80f4049897e00c40078013013a0bfc22d8091056e407a018c013001e385c018800f00260124447901e8093520c0024031801e004c81b401d8942119426e400f801e001464f801d001e05ec01890d51c8e13040c78864806300140bd84bf009a4a14232850f2352004411e928324b6400a00ec8c3001f003c00e80050062013425180491c7e46440254049a50a3fac2ae804d000a0124025c23d21810126261820308ae06a2018c01d2165003e018801d02f6001400784c3246a45f4859400f801e43b407e90dc801f00c400e8005009242cc6c78465001e230c86a81e11c8d01260bd9234806300740bd9095006242148459091118601342cc89051c5d00c600284c3003a45f4842401d806200748458031003a013411e9091003a00c400284c30aae07f422b88fb0946139c1f1403180620134487823d000a128c04e804908ae23bc00294831ca900c64cf8773220e0014018804b2906391a025d46721a900c604e804908ae06a4002401d856e267c3b991070ef626d4888801d21b206f486e401d933e1dcc883911125d643546c7877b0ea60014252801d248e)))) (q (q (ReplayFast.packedGroup 6 0x2ae204dc03d002201b4131829f013205cc1cc819f0002501c038812f002e03ac073831908062d5200bc051016e005c40c878b220a4a6c0894099807a072c00b80610732124c01e8399092a0254097803d00a20c6455b4095802e021e090812e80db00f41ff801100da067c502406d85a6072c1cc8420802300f41cc855d01b649fc00887b6807b00f47cc8001812a01b4066915500024f840dc400180da021c04180370002026c03d4001801e0264020808701064554015825b012a0c54000806c813712b40228709001e210c2b6805709f21e7a04ac09527c201ea04ad155005601b418c809516ae010204ad1550056021c041825b00da0c6400794250f861dbca2b802f225201f2043d3c9001d01b68a6804880030004a12401d827e001401d941901ca21b200dc111003a0444007809b0036005c33d8260803701b40cb81110036144c097811313ce03ea036c111001e230c08d8835095e006c04284c70126155c08386251ec205cc3ce4017802e044202ac50f2609005e043800f003602540288017032e014400d800f013a0ffc0bf85110a0a022c3bc8669095e0fc402a815724c6024c089921b023201b40e6409d801e042c131409b8036025641a850f0235024e042853c810f021c289801b02210246962811a810f04446c0808702fe05f40964087801e0e64102810b0552003c08581cb0732081400d82bb15b20c6408e83ff15b9000609087c10f861e443b78183000201a2001c00318f9020e0018de680fb000c79d407b80063ca202bc0031df101360018e6a8093000c774404580063d1a020c0031e4500fe0018f4c806f000c785402f80063cc2016c0031e9100ae0018f1a804b000c63f4021800631ea00dc00f0216098c010800f1186046c41a808500360fc412a40218042003c085802b02f202343bc8669039a101400d8055022600942cc826102fe0af200dc00f021600ac0bc88c3001e021400d817306be046a00dc02100360096461800f0236044c0e6883501e6062c07d401b80420074461800f021600ac130801b08420aa45b0811b106a02343b991050226340402880fb03ee0bc4097847501ba10e45af4021832e0076007821d106a12cc93c4017a4b2003e001802c801b1244247807a8007005c001800f005e0084012800d003a3734762845b063e21ec3b3881508de4de421d8ed904a613e40848056803b003c020400d801e000c0cb800f001a0b4c10c802508e2130c9e98653001a000c74c8ec51db212fc00e4025804a000c0078ed0805f003c01280031da2003c0018c9f032d0086007809e803b013404d400f801a005c007802f04c2534c0f28050801f00742588083002e18a41cc800f0142029a007c017005e00740078111018a013425f94d5025e0034169812703ce05f41ff83990aae12c404e909f0ad61bcc27c803700a209fc16580210842074201bc1ef25a1003e00e8017001a031425f845b04da13e4007843a805f001400ec025003a044c9e48e54803b003400b80250226287486090d525aa33ec838400d800600347568003004a3b4400e8196801b00940178263001a4242017d157268e031408d802f1b020442017d40304c2005c90e81ff00a1009601b8041004a00bc0ad8017007e10a426080031d0e0654108403f807e00ba012c02f006e009401fc003032e512475d4025808a00dc01f802f0aea000c04e8197004a06c4332846f04023b12022c037010d00fe01b804100063734024802e806f4534017c045268e02cc022803f00fa00dc9e480911c5e00bc845403780fa00dc0598045007e024400b93c90126513c27c81f3024207840eb4093807e01149e480b3012a02442ba809d0382024c00b90771cb6402c2dd825b041d024e0c781e10b32382c0b78aca80fb00dc0598095002e407c8248215202500de04a803f002e18a401b807d203e02e40c280d1195e513c06d8987012502e604a8017209200fca6990270802074a03ec095007e534c21080910a8a01f484a907b0b3205f4579407d831e00fca69801703a6011401f8091215605f403e93c91cb502ce0229347008a00fc9e48095008a00fc0488a1d205a421471f81e12191025601f8045002e455c67d80950166416c8c38653268e040484240b3808a461c04a80b3007e011467d801720c60244329934720a207e40fd8fcc8167011400b80b30ca611bc2dd877d07b247b409e91d08167025402284c1002e139422b8c910fb1025601f8045012a36049a38e2e812b00fc0228d8119f6455c00b82d3012a115c3be91ed09f207cc71f4095808a00fc8ab8d8119f6461c237865307b2474437980171c7e4bbc711407d831e04843c29466808b01146c0803e808b02540888091016600fc258807d002e01140bc94670f021b3c06a8050812b00fc2588095022200fc01b807d01220114131817900a204840d19466816700fc053d157023501f603e8263007e029c048940304c203ec0bb801680fb005c3148575018e0b4c053803f0122049c07d804527221e043c1807d125a205c3b5826129a6014437c815108ae4f1c08d40a7807e02cc13184b129661bcc00b86290aea031c05340b381c600fa053c0170982049c6e3893f111500fe0018197268e024405382190006372404e8017059613047568ec51b9a0adc215861f111600fc3c08ea7234211bc75d845b0ff2) (ReplayFast.packedGroup 6 0x15ec0c08048802b12bc00a856a803b00dc02b401580261414295803506a60d5c08a8014802700b411484af0062155c00e80248023004c008405b805a197c0cb402d802600b40e640598302022c3bb915f0ed61dec3e1831904b6018c10980ff08721be2016c1730059015e00d817880a7003c01c80a6809f006c0b6404d88d601aa01bc18d00d500ce019806a803f12bc00f4005895e0012012c48900b90056012803680170054005404b91aa00ba00ec01d1ec1012600a8130807f0054097403d802a04a201dc01b02a500ae007802e804700ac2d5802e802b005406240218072046a00ac02125a60052010c11b0072004400ac197002a05e4010802f0122006c91c8050804302340178015258a046c01c805302f2006c22d803b011203343bd87730eee202c410876b22a2449c9db9203087a094c08c84f90b5e1a9c27584b5116a4e6c130803f033a0c541ff881307660eb49a793cf0dba1694117401580420054011811a802b136c00a4023804200ec01380390a2604fc3ab886d16a62fd48f6802300860394917810280434b1408d8039095e009c289813f017a314c1fe856b00424a4c1f44001807a0002023d35f000100c60498000800b00140184003800632aa022c00502c9010e002823880832734000403f8a12000201cc001000601ba01bc0ab000100d602d8000805f000c131402b80064212014c0030ccd009600182c8804306b4000401d898e000200bc4c50001002600182ac800f00048a0818522e202b4058806b00860ad400b4003a68e000400e8003000e1f7c028400780120662001c009000e000c0109455020900860008009018a10ac003810b00d6011ca2a92c50042053a003c009003a009c00381988013007416980290012000c057802508fa10ac0a492c50032030c44281a104a10096012801d001202bc08d8469005d009606280250002000c085806b008e008407d402580120074057811b258a04ba010c0090006096200ec01d268e05e200ed34700564d1c169802900420094089801d04de014403b8001021601ac00487ed0eee457c40c930f025d00969a38035004a098201ad347004200d4097829d02ae012a01ac001031200240b8810b00d61bb488287b1039a166488a4025801201cc88c402180124d1c0128021023500969a384a925220004085806b00120314023842b02e2022c3bb915f0ed61dcc097802525fa02dc0348457040e00be88e80508053076c07c401d803a046c0048021000a0954000401da2421994004811b0cc20082004c00120660074014819700120144a018261005e0662004c197005200740008027280600247d94029a43a065a004c1990002204c13080350072042c0358037007e002404b8029028d00fe0008003021601ac07580d303fe043a004c3850a9e0024443403780b204cc0ff80c28013187c3d387a50ea64d440048480805300a40ae402f800200ac0bc810b00d607dc1c293510fae457c40c914d025d00ae00180fa803b00440cb40038002000c015801d04f246dc38d401d800200bc0018abb016a2f7c1c0934702160074035402f800200ac00181b70922532438d401d818a10ac023801c805700040018407034e0bbc0f6401d833209240284003a68e05e400186530cc20664062801d0236455c96293d5032e04bc2d7817b23c1000e015934702f20b4c07c802d0332031400e811b22ae4b149ea8197004a04bc2d78003133d00760009347021601ac00e845b032e4874a018ceb00a209843da812e805b0014000825500f100ae9a381cc804b0004085806b010e05e2010c199018a0076000810b019601aa007cf9900010036000870100d500160428001803a003c2378001099a24943038b4280071dec3bc898f0cd20762000c00111860072000c001006e003c279801c800301240079347003a0004007802f000a000c9e4804c8007011401680410006195c01f400398f2000c020817b011600b43bc86690ef626d4030803f0b32101467181bd03c60b8c11b8123029a1f1c6d78264800300bc0108041001e072c000804d02f600140129345001a011401f87090b3210142108af2804b197c007402180020134007866326d201f4487806a803b01ac00e804d004200ac67d800e804300840208001005a003c50e802f04b616ec0a08b6d0f89007600e804100434d1c007401d803a0014022401d807e003c00e800f011a11bc3bc8669006e16642028e1d00ae128ca598a4d14f608fc2724005800a003a00ec4a3007e01ac036802f009e00b404686570ef6263c3e18021027e007403d8217037600aa00ec46f011e00740154021807e00b432b80210dde01ea010c03f0cae009401080270b221a3438a80a50092195c013804500ae017c2a788ff030a2b2403892db0ad901c6298852f03d603a41e081d4809f01b40358071009e01fc03d404f8092344c3bb9151004e0114041804f00ad020e017932309f2480c03e407187fa056c05e875700f6169c02b406d80d651240248465004a00848d0802b014602a403d406b81063e64088403d810a13141f14027800a003c08f8026802f02343bd8777136a1dac170918900d500468a69155002e05e4028812f007a0044918800122c6360408d80fb0226044421480ee802f026c01e801100da098c14f8099000202540b9819f025e01c400b80e70806)) (q (ReplayFast.packedGroup 3 0xcc254803b005e1dec0268445223a16bc6ad807480030004016865f02ad0006016865f28aa046c00a800502061794008805b003a00042ae803104c2002c045877310421564247802d002612bc2f885ef008a204c08682310ace03a405f4005802a00042ad848f005a08a40128043000a007a00ad4550022016c00e803104c2005408d4031807e1c242b684f9079e007401682290002156c01285590276046c2ae801100b6017c214808b11d61ddc8af803101c202dc07d403180ce01940678050802b00fc017805900a10006257856f005a08a401284af0002004402d801500261c24321893504c2292c5268a5713fa) (q (ReplayFast.packedGroup 2 0x2c09b8003000a01048174003800a00ac000902f026e000c00b9187008e194c22b8053000d0016002800b00460034007811b0952143c98293d50b5e05a401e80ed0101002e000800a801b0004029400b801e00e2003c02721da3fb475e80071f29001601b800100a60034027808d0002003400d80390236) (ReplayFast.packedGroup 1 0x780010952000a000c0010041000e0078001000600a4025805300aa002452840038002000c2d5800d02d205540ba808d0ef6263c30f80188007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32773 : (runProg 6 (evenMask 217) (s32773,get4 s32773 0) p32773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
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
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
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
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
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
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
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
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h38 h46 h52 h55 h72 h78 h85 h99 h108 h110 h112 h116 h119 h128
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
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32773 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7389,(R u1 Z9 1)⟩,⟨(R u65 Z866 65),(R (R (R Z4755 u8 8) u72 72) u78 78),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1621,(R Z5994 u99 99),Z1621,Z1621⟩,⟨(R u116 Z2688 116),Z6769,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z193 u72 72),Z3814,Z7647,(R Z193 u72 72)⟩,⟨Z1032,(R (R Z4856 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6165 u128 128),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2931 121),(R Z6923 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4048 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1253 u72 72),(R (R Z5174 u78 78) u112 112),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z6341 u55 55) u119 119),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u110 Z3194 110),Z7071,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z688,Z4454,Z688,Z688⟩,⟨Z1447,(R Z5507 u22 22),Z1447,Z1447⟩,⟨Z2395,(R Z6589 u99 99),Z2395,Z2395⟩,⟨Z3384,Z7235,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7434,(R u65 Z29 65)⟩,⟨Z924,(R (R Z4776 u8 8) u72 72),Z924,Z924⟩,⟨(R Z1656 u128 128),Z6040,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6803,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3864,(R (R (R Z7703 u55 55) u99 99) u119 119),(R (R Z322 u5 5) u8 8)⟩,⟨Z1138,(R (R (R Z4887 u8 8) u72 72) u112 112),Z1138,Z1138⟩,⟨(R u101 Z1932 101),Z6221,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2950 57),Z6951,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z576,(R Z4154 u78 78),Z576,Z576⟩,⟨Z1344,(R Z5221 u22 22),Z1344,Z1344⟩,⟨Z2188,Z6369,Z2188,Z2188⟩,⟨Z3267,Z7115,Z3267,Z3267⟩⟩,⟨⟨Z749,Z4540,Z749,Z749⟩,⟨Z1506,Z5578,Z1506,Z1506⟩,⟨(R Z2460 u44 44),(R Z6626 u128 128),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3443,Z7267,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z87,Z3696,Z7480,Z87⟩,⟨(R u91 Z964 91),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1759,(R (R Z6093 u55 55) u119 119),Z1759,Z1759⟩,⟨Z2793,(R Z6847 u128 128),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3984 u8 8) u72 72),(R (R Z7761 u55 55) u119 119),(R u65 Z437 65)⟩,⟨(R Z1173 u55 55),(R Z4972 u112 112),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u37 Z1973 37),Z6250,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7004 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z605,(R Z4288 u112 112),Z605,Z605⟩,⟨(R u91 Z1378 91),Z5361,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z6458 u99 99),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3283,Z7149,Z3283,Z3283⟩⟩,⟨⟨Z772,(R Z4654 u112 112),Z772,Z772⟩,⟨Z1541,Z5746,Z1541,Z1541⟩,⟨(R Z2563 u52 52),Z6713,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3493,Z7308,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R Z7536 u99 99),Z141⟩,⟨(R Z1011 u52 52),(R (R Z4822 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6124,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2898 116),Z6890,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z481 u2 2),(R (R Z4016 u8 8) u72 72),(R (R Z7810 u55 55) u119 119),(R Z481 u2 2)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z5093 u22 22) u78 78),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2060 u72 72),(R Z6292 u128 128),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u57 Z3123 57),Z7043,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4356 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1397 27),(R Z5455 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),(R Z6536 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3343,Z7188,Z3343,Z3343⟩⟩,⟨⟨(R Z802 u8 8),Z4718,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1580 91),Z5890,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2587,Z6740,Z2587,Z2587⟩,⟨Z3545,(R (R Z7351 u55 55) u119 119),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3602,(R Z7396 u128 128),(R u1 Z17 1)⟩,⟨Z887,(R (R (R Z4759 u8 8) u72 72) u78 78),Z887,Z887⟩,⟨Z1629,Z6010,Z1629,Z1629⟩,⟨(R u116 Z2692 116),Z6776,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z247,Z3828,(R Z7657 u99 99),Z247⟩,⟨Z1036,(R (R Z4862 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1892 101),Z6176,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2935 121),Z6932,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4078,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5180 u78 78),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2147 108),(R Z6345 u128 128),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u110 Z3204 110),Z7079,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z728,Z4468,Z728,Z728⟩,⟨(R u21 Z1461 21),Z5519,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2406,(R (R (R Z6593 u55 55) u99 99) u119 119),Z2406,Z2406⟩,⟨Z3390,Z7243,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3653,Z7448,(R u65 Z33 65)⟩,⟨Z930,(R (R Z4782 u8 8) u72 72),Z930,Z930⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6045,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2753,(R Z6820 u99 99),Z2753,Z2753⟩⟩,⟨⟨Z346,Z3874,(R (R Z7730 u55 55) u119 119),Z346⟩,⟨(R Z1142 u85 85),(R (R Z4898 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R Z6225 u55 55) u119 119),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u57 Z2955 57),(R Z6958 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4174 u78 78),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1354,(R Z5326 u22 22),Z1354,Z1354⟩,⟨(R u108 Z2203 108),Z6390,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3271,(R (R Z7126 u55 55) u119 119),Z3271,Z3271⟩⟩,⟨⟨Z753,Z4548,Z753,Z753⟩,⟨(R Z1521 u22 22),Z5605,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u121 Z2516 121),(R (R Z6682 u55 55) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3454,Z7284,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,(R (R (R Z7488 u55 55) u119 119) u128 128),(R u1 Z99 1)⟩,⟨(R u91 Z977 91),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1763,(R Z6097 u128 128),Z1763,Z1763⟩,⟨Z2801,(R (R Z6855 u99 99) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R (R Z7768 u55 55) u119 119) u128 128),(R u65 Z450 65)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z5065 u78 78),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2009 u99 99) u119 119),Z6261,(R (R Z2009 u99 99) u119 119),(R (R Z2009 u99 99) u119 119)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7013,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4312,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1382 91),Z5372,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z6486 u55 55) u119 119),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3319,(R (R Z7170 u55 55) u119 119),Z3319,Z3319⟩⟩,⟨⟨Z776,(R Z4664 u112 112),Z776,Z776⟩,⟨(R Z1549 u78 78),Z5750,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u116 Z2568 116),(R Z6722 u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3509,Z7315,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3776,Z7543,(R (R Z162 u2 2) u8 8)⟩,⟨Z1016,(R (R Z4834 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6133 u99 99),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2914 57),Z6898,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z488,(R (R (R Z4024 u8 8) u72 72) u112 112),(R (R (R Z7817 u55 55) u119 119) u128 128),Z488⟩,⟨Z1231,(R (R Z5101 u22 22) u78 78),Z1231,Z1231⟩,⟨(R u57 Z2067 57),Z6303,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3138 121),(R (R Z7051 u55 55) u119 119),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z668 u78 78),(R Z4366 u22 22),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u27 Z1401 27),(R (R Z5466 u22 22) u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u110 Z2376 110) u112 112),Z6552,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,⟨Z3352,Z7194,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u112 112),Z4728,(R (R (R Z825 u72 72) u78 78) u112 112),(R (R (R Z825 u72 72) u78 78) u112 112)⟩,⟨(R u91 Z1590 91),Z5954,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2618 u52 52),(R Z6747 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3563,Z7359,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,Z7408,(R u65 Z21 65)⟩,⟨(R (R Z908 u2 2) u22 22),(R (R (R Z4764 u8 8) u72 72) u78 78),(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨Z1640,(R (R Z6023 u55 55) u119 119),Z1640,Z1640⟩,⟨(R u116 Z2696 116),(R Z6784 u99 99),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3840,(R (R Z7680 u55 55) u119 119),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R (R Z4876 u8 8) u72 72) u112 112),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1896 101),Z6186,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2941 121),(R Z6937 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4108,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5191 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6353,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨Z3234,Z7084,Z3234,Z3234⟩⟩,⟨⟨Z735,Z4498,Z735,Z735⟩,⟨(R Z1494 u85 85),Z5532,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2432 u112 112),(R (R Z6598 u99 99) u128 128),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3417,Z7254,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R Z7453 u99 99),(R u65 Z64 65)⟩,⟨Z934,(R (R Z4786 u8 8) u72 72),Z934,Z934⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6058,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6829,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z350 u72 72),Z3881,(R Z7738 u99 99),(R Z350 u72 72)⟩,⟨(R Z1146 u85 85),(R Z4911 u78 78),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6234,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2978 121),(R Z6983 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z592,(R Z4226 u112 112),Z592,Z592⟩,⟨Z1358,Z5337,Z1358,Z1358⟩,⟨(R u108 Z2253 108),(R Z6398 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3275,(R (R Z7135 u55 55) u119 119),Z3275,Z3275⟩⟩,⟨⟨Z759,Z4580,Z759,Z759⟩,⟨(R Z1525 u22 22),Z5648,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2547,(R (R Z6702 u55 55) u119 119),Z2547,Z2547⟩,⟨Z3469,(R (R (R Z7292 u55 55) u119 119) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,(R (R Z7510 u55 55) u119 119),(R u1 Z104 1)⟩,⟨Z985,(R (R (R Z4809 u8 8) u22 22) u72 72),Z985,Z985⟩,⟨Z1787,Z6101,Z1787,Z1787⟩,⟨Z2805,(R Z6862 u128 128),Z2805,Z2805⟩⟩,⟨⟨Z463,(R (R Z4000 u8 8) u72 72),(R (R Z7775 u99 99) u128 128),Z463⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z5073 u22 22) u78 78),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2028,Z6274,Z2028,Z2028⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7029 u55 55) u119 119),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z621,(R Z4322 u22 22),Z621,Z621⟩,⟨(R u91 Z1387 91),(R Z5420 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2294 37),Z6494,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3325,Z7174,Z3325,Z3325⟩⟩,⟨⟨Z784,Z4692,Z784,Z784⟩,⟨Z1553,(R Z5761 u112 112),Z1553,Z1553⟩,⟨Z2577,Z6731,Z2577,Z2577⟩,⟨Z3515,(R Z7334 u99 99),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z175,Z3786,(R (R Z7559 u55 55) u119 119),Z175⟩,⟨(R u116 Z1022 116),(R (R (R Z4842 u8 8) u72 72) u112 112),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u108 Z1862 108),Z6138,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2921 57),Z6906,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4032 u8 8) u72 72),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1238,(R (R Z5120 u78 78) u112 112),Z1238,Z1238⟩,⟨(R u57 Z2083 57),Z6310,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z3155,Z7058,Z3155,Z3155⟩⟩,⟨⟨Z673,Z4408,Z673,Z673⟩,⟨(R u91 Z1421 91),(R Z5472 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 (R Z2380 u78 78) 110),(R (R Z6562 u55 55) u119 119),(R u110 (R Z2380 u78 78) 110),(R u110 (R Z2380 u78 78) 110)⟩,⟨Z3359,Z7205,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u112 112),(R (R (R Z4736 u8 8) u22 22) u72 72),(R (R (R Z829 u72 72) u78 78) u112 112),(R (R (R Z829 u72 72) u78 78) u112 112)⟩,⟨(R u91 Z1597 91),Z5962,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2679 116),Z6754,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3572,(R Z7365 u99 99),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7425 u99 99),(R u65 Z25 65)⟩,⟨Z914,(R (R (R Z4769 u8 8) u22 22) u72 72),Z914,Z914⟩,⟨Z1649,Z6032,Z1649,Z1649⟩,⟨Z2700,(R Z6792 u128 128),Z2700,Z2700⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3860,(R (R Z7695 u55 55) u119 119),(R (R Z297 u72 72) u78 78)⟩,⟨Z1134,(R (R (R Z4883 u8 8) u72 72) u112 112),Z1134,Z1134⟩,⟨(R u101 Z1901 101),(R Z6198 u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2946,(R (R Z6944 u55 55) u119 119),Z2946,Z2946⟩⟩,⟨⟨Z565,(R (R Z4130 u22 22) u78 78),Z565,Z565⟩,⟨Z1324,(R Z5212 u22 22),Z1324,Z1324⟩,⟨(R u110 Z2161 110),Z6362,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R Z3260 u128 128),Z7092,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z742,(R Z4528 u112 112),Z742,Z742⟩,⟨Z1500,(R Z5544 u112 112),Z1500,Z1500⟩,⟨Z2445,(R (R Z6621 u55 55) u119 119),Z2445,Z2445⟩,⟨Z3436,(R Z7260 u99 99),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R (R Z7460 u99 99) u128 128),(R u65 Z68 65)⟩,⟨(R u27 Z945 27),(R (R Z4791 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1726,Z6070,Z1726,Z1726⟩,⟨Z2781,(R Z6839 u99 99),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3974 u8 8) u72 72),Z7745,(R u1 Z415 1)⟩,⟨Z1154,(R Z4955 u22 22),Z1154,Z1154⟩,⟨(R u37 Z1960 37),Z6238,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2982 121),Z6998,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4260,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1368 27),Z5341,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2263 108),Z6450,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3279,(R Z7142 u99 99),Z3279,Z3279⟩⟩,⟨⟨Z765,(R Z4622 u112 112),Z765,Z765⟩,⟨Z1530,(R Z5710 u112 112),Z1530,Z1530⟩,⟨Z2559,(R (R (R Z6709 u55 55) u119 119) u128 128),Z2559,Z2559⟩,⟨Z3475,Z7299,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,Z7528,(R u65 Z117 65)⟩,⟨Z1000,(R (R Z4813 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1819,Z6110,Z1819,Z1819⟩,⟨Z2875,(R Z6882 u128 128),Z2875,Z2875⟩⟩,⟨⟨Z472,(R (R Z4008 u8 8) u72 72),(R (R (R Z7794 u55 55) u99 99) u119 119),Z472⟩,⟨Z1210,(R (R Z5089 u22 22) u78 78),Z1210,Z1210⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6286 u55 55) u119 119),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z3105,(R (R (R Z7036 u55 55) u119 119) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z637,(R (R Z4344 u22 22) u112 112),Z637,Z637⟩,⟨(R u91 Z1391 91),(R (R Z5436 u22 22) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6522,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3337,Z7180,Z3337,Z3337⟩⟩,⟨⟨Z796,Z4710,Z796,Z796⟩,⟨(R u27 Z1564 27),Z5870,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2581 116),Z6736,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3524,(R Z7342 u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3792,Z7633,(R Z189 u72 72)⟩,⟨(R u116 Z1028 116),(R (R Z4849 u8 8) u72 72),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1879 37),(R (R Z6161 u55 55) u119 119),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2927 57),(R (R Z6915 u55 55) u119 119),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4040 u8 8) u72 72),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1249,(R (R Z5165 u78 78) u112 112),Z1249,Z1249⟩,⟨Z2117,Z6318,Z2117,Z2117⟩,⟨(R Z3179 u46 46),(R (R Z7066 u55 55) u119 119),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z679,Z4426,Z679,Z679⟩,⟨(R u91 Z1425 91),(R (R Z5493 u22 22) u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2386,(R Z6568 u128 128),Z2386,Z2386⟩,⟨Z3376,(R (R Z7213 u55 55) u119 119),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z840 1),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1608,Z5974,Z1608,Z1608⟩,⟨(R u116 Z2684 116),Z6764,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3578,Z7372,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R (R Z7390 u55 55) u119 119),(R u1 Z10 1)⟩,⟨(R Z878 u85 85),(R (R (R Z4756 u8 8) u72 72) u78 78),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1622,(R Z5996 u99 99),Z1622,Z1622⟩,⟨(R u116 Z2689 116),(R Z6770 u99 99),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3816,Z7649,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1033 116),(R (R Z4857 u8 8) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1889 101),(R Z6166 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2932 121),Z6924,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4062 u22 22),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1254,(R (R Z5175 u78 78) u112 112),Z1254,Z1254⟩,⟨(R (R Z2143 u44 44) u46 46),(R (R Z6342 u55 55) u119 119),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u110 Z3201 110),(R Z7073 u99 99),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R Z694 u46 46),Z4456,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1450,Z5509,Z1450,Z1450⟩,⟨Z2401,(R Z6590 u99 99),Z2401,Z2401⟩,⟨Z3385,(R (R Z7236 u55 55) u119 119),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R Z7435 u99 99),(R u65 Z30 65)⟩,⟨Z925,(R (R (R Z4777 u8 8) u72 72) u112 112),Z925,Z925⟩,⟨(R Z1657 u128 128),Z6041,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6804 u55 55) u119 119),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3866,(R (R Z7704 u99 99) u128 128),(R (R Z323 u5 5) u8 8)⟩,⟨Z1139,(R (R (R Z4888 u8 8) u72 72) u112 112),Z1139,Z1139⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6222,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u57 Z2951 57),Z6954,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z577,(R Z4156 u78 78),Z577,Z577⟩,⟨Z1347,Z5235,Z1347,Z1347⟩,⟨(R Z2193 u44 44),Z6370,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3268,(R (R Z7116 u55 55) u119 119),Z3268,Z3268⟩⟩,⟨⟨Z750,Z4542,Z750,Z750⟩,⟨Z1507,Z5579,Z1507,Z1507⟩,⟨(R (R Z2461 u44 44) u46 46),(R Z6628 u128 128),(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,⟨Z3445,Z7269,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R (R Z7481 u55 55) u119 119),Z88⟩,⟨(R u91 Z967 91),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1760,(R (R Z6094 u55 55) u119 119),Z1760,Z1760⟩,⟨Z2794,(R Z6851 u99 99),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3986 u8 8) u72 72),(R Z7762 u128 128),(R u65 Z441 65)⟩,⟨Z1180,Z4978,Z1180,Z1180⟩,⟨(R u101 Z1986 101),Z6254,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7006 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4300,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1379 91),(R Z5366 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z6460 u99 99),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3284,(R (R Z7150 u55 55) u119 119),Z3284,Z3284⟩⟩,⟨⟨Z773,(R Z4658 u112 112),Z773,Z773⟩,⟨Z1544,Z5747,Z1544,Z1544⟩,⟨(R Z2564 u52 52),Z6716,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3495,Z7310,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z149,Z3763,(R (R (R Z7537 u55 55) u99 99) u119 119),Z149⟩,⟨(R Z1012 u52 52),(R (R Z4826 u8 8) u72 72),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6125,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2901,Z6891,Z2901,Z2901⟩⟩,⟨⟨(R Z483 u2 2),(R (R Z4018 u8 8) u72 72),(R Z7811 u128 128),(R Z483 u2 2)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R (R Z5095 u22 22) u78 78) u112 112),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R (R Z2061 u72 72) u112 112),Z6293,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,⟨(R u121 Z3132 121),(R Z7044 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4358 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1398 27),(R Z5460 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),Z6538,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3345,Z7191,Z3345,Z3345⟩⟩,⟨⟨(R Z803 u8 8),Z4720,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),Z5910,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2592,Z6743,Z2592,Z2592⟩,⟨Z3546,(R Z7353 u99 99),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3603,(R (R (R Z7397 u55 55) u119 119) u128 128),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z898,(R (R (R (R Z4761 u8 8) u72 72) u78 78) u112 112),Z898,Z898⟩,⟨Z1631,Z6018,Z1631,Z1631⟩,⟨(R u116 Z2693 116),(R (R Z6777 u55 55) u119 119),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3830,(R (R (R Z7658 u55 55) u99 99) u119 119),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z4864 u8 8) u72 72),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1893 101),Z6177,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2936 121),Z6934,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4082,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5188 u78 78),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 Z2148 110),(R Z6346 u128 128),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R Z3206 u128 128),(R (R Z7080 u55 55) u119 119),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z729,Z4470,Z729,Z729⟩,⟨(R u21 Z1467 21),Z5521,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2429 u112 112),(R (R (R Z6594 u55 55) u99 99) u119 119),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3412,(R Z7248 u99 99),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,Z7450,(R u65 Z34 65)⟩,⟨Z931,(R (R Z4783 u8 8) u72 72),Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6046,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2754,Z6821,Z2754,Z2754⟩⟩,⟨⟨(R Z347 u72 72),Z3875,(R (R (R Z7732 u55 55) u119 119) u128 128),(R Z347 u72 72)⟩,⟨(R Z1143 u85 85),(R (R Z4899 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1937 101),(R (R Z6226 u55 55) u119 119),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2973 121),(R Z6973 u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4178 u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1355,Z5327,Z1355,Z1355⟩,⟨(R Z2222 u99 99),(R (R Z6393 u55 55) u119 119),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3272,(R Z7128 u99 99),Z3272,Z3272⟩⟩,⟨⟨Z754,Z4550,Z754,Z754⟩,⟨(R Z1522 u22 22),Z5607,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u121 Z2529 121),(R (R Z6684 u55 55) u119 119),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3462,(R (R Z7285 u55 55) u119 119),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,Z7502,(R u1 Z100 1)⟩,⟨(R u91 Z979 91),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1772,(R Z6098 u128 128),Z1772,Z1772⟩,⟨Z2802,Z6858,Z2802,Z2802⟩⟩,⟨⟨Z455,(R (R Z3994 u8 8) u72 72),(R Z7771 u99 99),Z455⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R Z5066 u78 78) u112 112),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2011,Z6262,Z2011,Z2011⟩,⟨Z3052,(R (R Z7014 u55 55) u119 119),Z3052,Z3052⟩⟩,⟨⟨(R u108 Z611 108),(R Z4316 u22 22),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1383 91),(R Z5375 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,(R (R Z6487 u55 55) u119 119),Z2276,Z2276⟩,⟨Z3321,(R Z7171 u128 128),Z3321,Z3321⟩⟩,⟨⟨Z777,(R Z4668 u112 112),Z777,Z777⟩,⟨(R Z1550 u78 78),Z5751,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u116 Z2570 116),Z6723,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3510,Z7317,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3780,(R (R Z7544 u55 55) u119 119),(R (R Z163 u2 2) u8 8)⟩,⟨Z1018,(R (R Z4836 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u108 Z1859 108),(R Z6134 u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2916 57),(R (R Z6899 u55 55) u119 119),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z499,(R (R Z4026 u8 8) u72 72),(R (R Z7846 u55 55) u119 119),Z499⟩,⟨Z1232,(R Z5104 u78 78),Z1232,Z1232⟩,⟨(R u57 Z2070 57),Z6305,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z3142 121),(R Z7052 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4368 u22 22),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u27 Z1402 27),(R Z5467 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u110 (R Z2377 u78 78) 110) u112 112),Z6558,(R (R u110 (R Z2377 u78 78) 110) u112 112),(R (R u110 (R Z2377 u78 78) 110) u112 112)⟩,⟨Z3353,Z7199,Z3353,Z3353⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),Z4732,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R u91 Z1591 91),Z5957,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2624 116),Z6748,(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3564,(R (R Z7360 u55 55) u119 119),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R Z7409 u55 55) u119 119),(R u65 Z22 65)⟩,⟨(R (R Z909 u2 2) u22 22),(R (R (R Z4765 u8 8) u72 72) u78 78),(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,⟨Z1643,(R (R Z6024 u55 55) u119 119),Z1643,Z1643⟩,⟨(R u116 Z2697 116),Z6785,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3854,(R (R Z7685 u55 55) u119 119),(R (R Z294 u72 72) u78 78)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4880 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1897 101),Z6189,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2943 121),Z6938,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4118,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5192 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6354,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R Z3237 u55 55),Z7085,(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩,⟨⟨Z738,Z4502,Z738,Z738⟩,⟨(R Z1495 u85 85),(R Z5535 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2433 u112 112),(R (R Z6600 u99 99) u128 128),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3432,(R (R Z7255 u55 55) u119 119),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R Z7456 u99 99),(R u65 Z65 65)⟩,⟨Z935,(R (R Z4787 u8 8) u72 72),Z935,Z935⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6062,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6830 u99 99),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z352,Z3883,(R (R (R Z7739 u55 55) u99 99) u119 119),Z352⟩,⟨Z1147,(R Z4922 u22 22),Z1147,Z1147⟩,⟨(R u101 Z1941 101),Z6235,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2979 121),(R (R Z6990 u55 55) u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z593,Z4242,Z593,Z593⟩,⟨(R u27 Z1362 27),Z5338,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2257 108),(R Z6399 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3276,(R Z7136 u128 128),Z3276,Z3276⟩⟩,⟨⟨Z760,Z4584,Z760,Z760⟩,⟨(R Z1526 u22 22),(R Z5656 u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2548,(R (R Z6704 u55 55) u119 119),Z2548,Z2548⟩,⟨Z3470,Z7296,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z113,Z3722,Z7512,Z113⟩,⟨Z989,(R (R (R Z4810 u8 8) u22 22) u72 72),Z989,Z989⟩,⟨Z1788,Z6102,Z1788,Z1788⟩,⟨Z2859,Z6875,Z2859,Z2859⟩⟩,⟨⟨Z466,(R (R Z4004 u8 8) u72 72),(R Z7788 u99 99),Z466⟩,⟨Z1201,(R Z5074 u78 78),Z1201,Z1201⟩,⟨(R Z2032 u38 38),Z6276,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7030 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z628,(R Z4326 u22 22),Z628,Z628⟩,⟨(R u91 Z1388 91),(R Z5431 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2296 37),Z6496,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3326,Z7177,Z3326,Z3326⟩⟩,⟨⟨Z787,Z4700,Z787,Z787⟩,⟨(R u27 Z1554 27),(R Z5768 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2578 116),Z6732,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3517,Z7335,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z176,Z3787,(R Z7560 u128 128),Z176⟩,⟨(R u116 Z1025 116),(R (R Z4845 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1863 116),Z6140,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2924 57),Z6907,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4034 u8 8) u72 72),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1242,(R (R Z5141 u78 78) u112 112),Z1242,Z1242⟩,⟨(R u121 Z2093 121),Z6312,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3158,(R Z7059 u99 99),Z3158,Z3158⟩⟩,⟨⟨Z674,Z4412,Z674,Z674⟩,⟨(R u91 Z1422 91),(R (R Z5481 u22 22) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u110 (R Z2381 u78 78) 110) u112 112),(R (R Z6563 u55 55) u119 119),(R (R u110 (R Z2381 u78 78) 110) u112 112),(R (R u110 (R Z2381 u78 78) 110) u112 112)⟩,⟨Z3372,Z7207,Z3372,Z3372⟩⟩,⟨⟨Z830,(R (R Z4739 u8 8) u72 72),Z830,Z830⟩,⟨(R u91 Z1598 91),Z5966,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2680 116),Z6756,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3574,(R Z7367 u99 99),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z7426,(R u65 Z26 65)⟩,⟨Z918,(R (R Z4770 u8 8) u72 72),Z918,Z918⟩,⟨Z1653,Z6034,Z1653,Z1653⟩,⟨(R u37 Z2706 37),Z6796,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z298 u78 78),Z3861,(R Z7697 u99 99),(R Z298 u78 78)⟩,⟨Z1135,(R (R (R Z4884 u8 8) u72 72) u112 112),Z1135,Z1135⟩,⟨(R u101 Z1902 101),Z6201,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2947 57),(R Z6945 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z566,(R Z4134 u78 78),Z566,Z566⟩,⟨Z1329,(R Z5214 u22 22),Z1329,Z1329⟩,⟨(R u110 Z2162 110),Z6364,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R (R Z3262 u119 119) u128 128),(R (R Z7093 u55 55) u119 119),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨Z744,Z4532,Z744,Z744⟩,⟨Z1501,Z5547,Z1501,Z1501⟩,⟨Z2455,(R (R Z6622 u55 55) u119 119),Z2455,Z2455⟩,⟨Z3437,(R Z7262 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,Z7465,(R u65 Z69 65)⟩,⟨(R u27 Z947 27),(R (R (R Z4792 u8 8) u72 72) u112 112),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R Z1734 u2 2) u38 38),Z6072,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2788,Z6843,Z2788,Z2788⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z3976 u8 8) u72 72),(R (R Z7746 u55 55) u119 119),(R u1 Z417 1)⟩,⟨Z1156,(R Z4956 u22 22),Z1156,Z1156⟩,⟨(R u37 Z1962 37),Z6245,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6999 u55 55) u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4270,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1369 27),Z5342,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2264 108),Z6454,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3280,(R (R (R Z7143 u55 55) u99 99) u119 119),Z3280,Z3280⟩⟩,⟨⟨Z768,Z4634,Z768,Z768⟩,⟨Z1535,Z5719,Z1535,Z1535⟩,⟨Z2560,(R (R (R Z6710 u55 55) u119 119) u128 128),Z2560,Z2560⟩,⟨Z3488,Z7302,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3750,(R (R Z7529 u55 55) u119 119),(R u65 Z125 65)⟩,⟨Z1001,(R (R Z4814 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1822,Z6113,Z1822,Z1822⟩,⟨Z2879,(R (R (R Z6883 u55 55) u119 119) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z475,(R (R Z4010 u8 8) u72 72),(R (R Z7795 u99 99) u128 128),Z475⟩,⟨Z1219,(R (R Z5090 u22 22) u78 78),Z1219,Z1219⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6288 u55 55) u119 119),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z3111 57),Z7038,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4346 u22 22),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1393 91),(R Z5439 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R Z6525 u55 55) u119 119),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3339,Z7185,Z3339,Z3339⟩⟩,⟨⟨(R Z798 u8 8),Z4712,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1565 27),Z5871,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2583 116),Z6737,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3525,Z7343,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3810,(R (R Z7641 u55 55) u119 119),(R Z190 u72 72)⟩,⟨Z1029,(R (R (R Z4852 u8 8) u72 72) u112 112),Z1029,Z1029⟩,⟨(R u37 Z1880 37),(R (R Z6162 u55 55) u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2928 57),Z6918,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z512,(R (R Z4042 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1250 u72 72),(R Z5168 u78 78),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2126,Z6337,Z2126,Z2126⟩,⟨(R Z3181 u46 46),(R Z7067 u128 128),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z682,Z4428,Z682,Z682⟩,⟨(R u91 Z1426 91),(R Z5502 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R Z6570 u99 99),Z2388,Z2388⟩,⟨Z3378,Z7228,Z3378,Z3378⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z4752 u8 8) u72 72) u78 78),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1617,Z5986,Z1617,Z1617⟩,⟨(R u116 Z2685 116),Z6765,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3579,Z7374,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3598,(R Z7391 u128 128),(R u1 Z15 1)⟩,⟨Z883,(R (R (R Z4757 u8 8) u72 72) u78 78),Z883,Z883⟩,⟨Z1626,Z5998,Z1626,Z1626⟩,⟨(R u116 Z2690 116),Z6771,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3817,(R (R Z7650 u55 55) u119 119),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 Z1034 116),(R (R Z4858 u8 8) u72 72),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1890 101),Z6172,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2933 121),Z6927,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4066,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5176 u78 78) u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 (R u108 Z2144 108) 110),(R (R Z6343 u55 55) u119 119),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨Z3202,Z7074,Z3202,Z3202⟩⟩,⟨⟨Z724,Z4458,Z724,Z724⟩,⟨(R u21 Z1455 21),Z5510,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2402,(R Z6591 u99 99),Z2402,Z2402⟩,⟨Z3386,Z7238,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,Z7439,(R u65 Z31 65)⟩,⟨Z927,(R (R Z4780 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1658 u128 128),Z6043,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u101 Z2732 101),(R Z6805 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3868,(R (R Z7710 u55 55) u119 119),(R (R Z324 u5 5) u8 8)⟩,⟨Z1140,(R (R Z4890 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u101 Z1934 101),Z6223,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2953 57),Z6956,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z579,(R (R Z4162 u78 78) u112 112),Z579,Z579⟩,⟨Z1350,(R Z5261 u112 112),Z1350,Z1350⟩,⟨(R Z2194 u44 44),Z6381,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3269,(R Z7119 u99 99),Z3269,Z3269⟩⟩,⟨⟨Z751,Z4544,Z751,Z751⟩,⟨Z1512,Z5584,Z1512,Z1512⟩,⟨(R u57 Z2490 57),Z6678,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3446,(R (R Z7270 u55 55) u119 119),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R (R Z7486 u55 55) u119 119),(R u1 Z89 1)⟩,⟨(R u91 Z970 91),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1761,(R (R Z6095 u55 55) u119 119),Z1761,Z1761⟩,⟨Z2797,(R Z6853 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3988 u8 8) u72 72),(R (R Z7766 u55 55) u119 119),(R u65 Z443 65)⟩,⟨Z1182,(R Z5014 u112 112),Z1182,Z1182⟩,⟨(R u101 Z1988 101),(R Z6258 u99 99),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7007 u55 55) u99 99) u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z608,Z4304,Z608,Z608⟩,⟨(R u91 Z1380 91),Z5370,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u108 Z2272 108) u112 112),Z6461,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3288,(R Z7151 u128 128),Z3288,Z3288⟩⟩,⟨⟨Z774,(R Z4660 u112 112),Z774,Z774⟩,⟨(R Z1547 u78 78),Z5748,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2565 u52 52),Z6717,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3496,(R Z7311 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z150,Z3764,(R (R Z7538 u99 99) u128 128),Z150⟩,⟨(R Z1013 u52 52),(R (R Z4827 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u108 Z1855 108),Z6126,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2904 116),(R Z6892 u99 99),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z4020 u8 8) u72 72),(R (R Z7815 u55 55) u119 119),(R Z484 u2 2)⟩,⟨Z1228,(R (R Z5098 u22 22) u78 78),Z1228,Z1228⟩,⟨(R (R Z2062 u72 72) u112 112),Z6294,(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,⟨(R u121 Z3136 121),Z7045,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4360 u22 22),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1399 27),(R Z5463 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),Z6540,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3347,Z7192,Z3347,Z3347⟩⟩,⟨⟨Z809,Z4724,Z809,Z809⟩,⟨(R u91 Z1585 91),(R Z5919 u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2594,Z6745,Z2594,Z2594⟩,⟨Z3547,Z7354,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3604,Z7401,(R u65 Z19 65)⟩,⟨(R (R Z904 u2 2) u22 22),(R (R (R Z4762 u8 8) u72 72) u78 78),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨Z1634,(R (R Z6021 u55 55) u119 119),Z1634,Z1634⟩,⟨(R u116 Z2694 116),(R Z6778 u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3835,(R (R Z7665 u55 55) u119 119),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z4867 u8 8) u72 72),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1894 101),Z6178,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2939 121),Z6935,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4094 u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5189 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 Z2150 110),(R Z6347 u128 128),(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨Z3211,(R Z7081 u128 128),Z3211,Z3211⟩⟩,⟨⟨Z732,Z4472,Z732,Z732⟩,⟨Z1470,Z5529,Z1470,Z1470⟩,⟨(R Z2430 u112 112),(R (R (R Z6595 u55 55) u99 99) u119 119),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3413,Z7249,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R (R Z7451 u55 55) u119 119),(R u65 Z62 65)⟩,⟨Z932,(R (R (R Z4784 u8 8) u22 22) u72 72),Z932,Z932⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6047,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2764,Z6826,Z2764,Z2764⟩⟩,⟨⟨(R Z348 u72 72),Z3876,(R Z7733 u99 99),(R Z348 u72 72)⟩,⟨(R Z1144 u85 85),(R (R Z4900 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1938 101),(R Z6229 u128 128),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2974 121),(R (R Z6980 u55 55) u119 119),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4186 u78 78),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1356,Z5329,Z1356,Z1356⟩,⟨(R u108 Z2251 108),(R (R Z6394 u55 55) u119 119),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3273,Z7129,Z3273,Z3273⟩⟩,⟨⟨Z755,Z4552,Z755,Z755⟩,⟨Z1523,(R Z5610 u112 112),Z1523,Z1523⟩,⟨Z2537,(R Z6688 u128 128),Z2537,Z2537⟩,⟨Z3463,(R (R Z7290 u55 55) u119 119),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,Z7507,(R u1 Z101 1)⟩,⟨(R u91 Z980 91),(R (R (R (R Z4806 u8 8) u22 22) u72 72) u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1773,(R Z6099 u128 128),Z1773,Z1773⟩,⟨Z2803,Z6860,Z2803,Z2803⟩⟩,⟨⟨Z459,(R (R Z3996 u8 8) u72 72),(R Z7773 u99 99),Z459⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z5070 u78 78),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2016,Z6264,Z2016,Z2016⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7015 u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z612,(R Z4318 u22 22),Z612,Z612⟩,⟨(R u91 Z1384 91),(R Z5399 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2290 37),(R (R Z6488 u55 55) u119 119),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3322,(R (R (R Z7172 u55 55) u119 119) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z781,(R Z4670 u112 112),Z781,Z781⟩,⟨(R Z1551 u78 78),Z5752,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u116 Z2571 116),(R (R Z6729 u55 55) u119 119),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3512,(R (R Z7318 u55 55) u119 119),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3782,(R Z7545 u128 128),(R (R Z164 u2 2) u8 8)⟩,⟨(R u116 Z1019 116),(R (R Z4838 u8 8) u72 72),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1860 116),(R Z6136 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2917 57),(R Z6900 u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z501,(R (R Z4028 u8 8) u72 72),(R (R (R Z7848 u55 55) u119 119) u128 128),Z501⟩,⟨Z1234,(R Z5115 u78 78),Z1234,Z1234⟩,⟨(R u57 Z2074 57),Z6306,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z3144 121),Z7054,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z670,Z4380,Z670,Z670⟩,⟨(R u27 Z1403 27),(R Z5469 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u110 (R Z2378 u78 78) 110) u112 112),Z6560,(R (R u110 (R Z2378 u78 78) 110) u112 112),(R (R u110 (R Z2378 u78 78) 110) u112 112)⟩,⟨Z3355,(R (R Z7200 u55 55) u119 119),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),(R (R Z4734 u8 8) u72 72),(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,⟨(R u91 Z1592 91),Z5958,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2646 u99 99) u119 119),Z6750,(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,⟨Z3566,(R Z7361 u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z7410 u128 128),(R u65 Z23 65)⟩,⟨Z911,(R (R (R Z4766 u8 8) u72 72) u78 78),Z911,Z911⟩,⟨Z1644,(R Z6026 u128 128),Z1644,Z1644⟩,⟨(R u116 Z2698 116),Z6790,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3858,(R (R (R Z7687 u55 55) u119 119) u128 128),(R (R Z295 u72 72) u78 78)⟩,⟨Z1132,(R (R Z4881 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1898 101),Z6190,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2944 121),Z6941,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4126 u78 78),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1307,(R Z5208 u22 22),Z1307,Z1307⟩,⟨(R u108 Z2157 108),Z6357,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7086 u99 99),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z739,Z4510,Z739,Z739⟩,⟨(R Z1498 u85 85),Z5537,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2443,Z6610,Z2443,Z2443⟩,⟨Z3433,(R Z7256 u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R Z7458 u99 99),(R u65 Z66 65)⟩,⟨Z936,(R (R Z4788 u8 8) u72 72),Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6066 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6836,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z406,Z3891,(R (R Z7740 u99 99) u128 128),Z406⟩,⟨Z1148,Z4927,Z1148,Z1148⟩,⟨Z1958,Z6236,Z1958,Z1958⟩,⟨(R u121 Z2980 121),Z6993,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4254 u22 22),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1365 27),Z5339,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2258 108),(R Z6400 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3277,(R Z7137 u99 99),Z3277,Z3277⟩⟩,⟨⟨Z761,Z4586,Z761,Z761⟩,⟨Z1527,Z5660,Z1527,Z1527⟩,⟨Z2551,(R Z6706 u128 128),Z2551,Z2551⟩,⟨Z3472,Z7297,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R Z7513 u99 99),(R u65 Z115 65)⟩,⟨Z992,(R (R (R Z4811 u8 8) u22 22) u72 72),Z992,Z992⟩,⟨Z1789,Z6105,Z1789,Z1789⟩,⟨Z2873,(R (R Z6876 u55 55) u119 119),Z2873,Z2873⟩⟩,⟨⟨Z469,(R (R Z4006 u8 8) u72 72),(R (R (R Z7789 u55 55) u99 99) u119 119),Z469⟩,⟨Z1206,(R Z5077 u78 78),Z1206,Z1206⟩,⟨(R (R Z2033 u8 8) u38 38),Z6282,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7034 u55 55) u119 119),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z631,(R Z4328 u22 22),Z631,Z631⟩,⟨(R u91 Z1389 91),(R Z5432 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2299 u46 46),(R Z6497 u99 99),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3327,Z7178,Z3327,Z3327⟩⟩,⟨⟨Z789,Z4706,Z789,Z789⟩,⟨(R u27 Z1558 27),(R Z5773 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2579 116),Z6733,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3519,Z7340,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z177,Z3789,(R (R Z7564 u55 55) u119 119),Z177⟩,⟨Z1026,(R (R Z4846 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6149,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2925 57),(R Z6908 u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z509,(R (R Z4036 u8 8) u72 72),Z509,Z509⟩,⟨Z1245,(R Z5144 u78 78),Z1245,Z1245⟩,⟨(R u121 Z2106 121),(R Z6314 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3167,Z7060,Z3167,Z3167⟩⟩,⟨⟨Z676,Z4416,Z676,Z676⟩,⟨(R u91 Z1423 91),(R Z5487 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,(R (R Z6564 u55 55) u119 119),Z2382,Z2382⟩,⟨Z3373,Z7210,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z833 1),(R (R Z4741 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1603,Z5970,Z1603,Z1603⟩,⟨(R u116 Z2681 116),Z6761,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3575,(R (R (R Z7368 u55 55) u99 99) u119 119),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,Z7431,(R u65 Z27 65)⟩,⟨Z920,(R (R Z4772 u8 8) u72 72),Z920,Z920⟩,⟨(R Z1654 u128 128),Z6036,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u37 Z2708 37),(R Z6797 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z300,Z3862,(R Z7700 u99 99),Z300⟩,⟨Z1136,(R (R (R Z4885 u8 8) u72 72) u112 112),Z1136,Z1136⟩,⟨(R u101 Z1903 101),Z6202,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2948 57),Z6949,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z567,(R Z4136 u78 78),Z567,Z567⟩,⟨Z1330,(R (R Z5215 u22 22) u112 112),Z1330,Z1330⟩,⟨Z2170,(R Z6366 u99 99),Z2170,Z2170⟩,⟨Z3265,(R Z7094 u128 128),Z3265,Z3265⟩⟩,⟨⟨Z745,Z4536,Z745,Z745⟩,⟨Z1503,Z5550,Z1503,Z1503⟩,⟨(R (R Z2457 u44 44) u46 46),(R (R Z6623 u55 55) u119 119),(R (R Z2457 u44 44) u46 46),(R (R Z2457 u44 44) u46 46)⟩,⟨Z3439,(R (R (R Z7263 u55 55) u99 99) u119 119),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3692,(R (R Z7466 u55 55) u119 119),(R u65 Z70 65)⟩,⟨(R u27 Z953 27),(R (R Z4795 u8 8) u72 72),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R (R Z1735 u2 2) u38 38),Z6082,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨Z2790,Z6845,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z3978 u8 8) u72 72) u78 78),(R Z7747 u128 128),(R u1 Z424 1)⟩,⟨(R u21 Z1160 21),(R Z4962 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1969 37),Z6248,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7000 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z602,Z4272,Z602,Z602⟩,⟨(R u27 Z1376 27),Z5350,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2265 108),Z6456,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3281,(R (R Z7144 u99 99) u128 128),Z3281,Z3281⟩⟩,⟨⟨Z770,Z4640,Z770,Z770⟩,⟨Z1537,(R Z5734 u112 112),Z1537,Z1537⟩,⟨Z2561,(R (R (R Z6711 u55 55) u119 119) u128 128),Z2561,Z2561⟩,⟨Z3489,(R (R Z7305 u55 55) u119 119),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7531 u99 99),(R u65 Z126 65)⟩,⟨Z1003,(R (R Z4815 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1825,Z6114,Z1825,Z1825⟩,⟨(R (R Z2881 u52 52) u55 55),Z6886,(R (R Z2881 u52 52) u55 55),(R (R Z2881 u52 52) u55 55)⟩⟩,⟨⟨Z478,(R (R Z4012 u8 8) u72 72),(R (R (R (R Z7796 u55 55) u99 99) u119 119) u128 128),Z478⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z5091 u22 22) u78 78),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2058 u112 112),(R Z6289 u128 128),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u57 Z3112 57),Z7039,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4348 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1395 27),(R Z5443 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z6526 u55 55) u119 119),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3340,(R (R Z7186 u55 55) u119 119),Z3340,Z3340⟩⟩,⟨⟨(R Z799 u8 8),Z4714,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1566 27),Z5872,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,Z6738,Z2585,Z2585⟩,⟨Z3538,(R Z7344 u99 99),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z191,Z3811,(R Z7643 u99 99),Z191⟩,⟨(R u116 Z1030 116),(R (R Z4853 u8 8) u72 72),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1883 37),(R (R Z6163 u55 55) u119 119),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2929 57),Z6921,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4044 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1251 u72 72),(R Z5169 u78 78),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2137,Z6338,Z2137,Z2137⟩,⟨(R u110 Z3192 110),Z7068,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z683,(R Z4442 u112 112),Z683,Z683⟩,⟨(R u91 Z1427 91),(R Z5504 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R Z6572 u99 99),Z2389,Z2389⟩,⟨Z3380,Z7230,Z3380,Z3380⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R (R (R Z4753 u8 8) u22 22) u72 72) u78 78),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1618,Z5990,Z1618,Z1618⟩,⟨(R u116 Z2686 116),Z6767,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3583,(R (R Z7375 u55 55) u119 119),Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3599,(R (R Z7395 u55 55) u119 119),(R u1 Z16 1)⟩,⟨Z885,(R (R (R Z4758 u8 8) u72 72) u78 78),Z885,Z885⟩,⟨Z1627,Z6000,Z1627,Z1627⟩,⟨(R u116 Z2691 116),Z6774,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,(R Z7655 u99 99),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 Z1035 116),(R (R (R Z4861 u8 8) u72 72) u112 112),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1891 101),Z6173,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2934 121),(R (R Z6930 u55 55) u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4068,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5177 u78 78) u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2145 108),(R (R Z6344 u55 55) u119 119),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u110 Z3203 110),Z7077,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z726,Z4466,Z726,Z726⟩,⟨Z1457,Z5518,Z1457,Z1457⟩,⟨Z2404,(R Z6592 u99 99),Z2404,Z2404⟩,⟨Z3388,(R Z7239 u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,(R (R Z7442 u55 55) u119 119),(R u65 Z32 65)⟩,⟨Z929,(R (R Z4781 u8 8) u72 72),Z929,Z929⟩,⟨Z1659,Z6044,Z1659,Z1659⟩,⟨(R u101 Z2734 101),Z6819,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3873,(R (R Z7725 u55 55) u119 119),(R Z326 u5 5)⟩,⟨Z1141,(R (R Z4894 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 Z1935 101),Z6224,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2954 57),(R (R Z6957 u55 55) u119 119),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z582,(R Z4172 u78 78),Z582,Z582⟩,⟨Z1351,(R Z5270 u112 112),Z1351,Z1351⟩,⟨(R u108 Z2197 108),Z6382,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3270,Z7125,Z3270,Z3270⟩⟩,⟨⟨Z752,Z4546,Z752,Z752⟩,⟨Z1513,(R Z5601 u112 112),Z1513,Z1513⟩,⟨(R u57 Z2493 57),(R (R Z6681 u55 55) u119 119),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3447,(R Z7271 u128 128),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3712,(R Z7487 u128 128),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1762,(R (R Z6096 u55 55) u119 119),Z1762,Z1762⟩,⟨Z2800,(R (R (R Z6854 u55 55) u99 99) u119 119),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R Z7767 u128 128),(R u65 Z447 65)⟩,⟨(R Z1195 u85 85),Z5052,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1999 101),(R Z6260 u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7008 u99 99) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4308,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1381 91),Z5371,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z6485 u55 55) u119 119),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3317,(R (R Z7165 u55 55) u119 119),Z3317,Z3317⟩⟩,⟨⟨Z775,(R Z4662 u112 112),Z775,Z775⟩,⟨Z1548,Z5749,Z1548,Z1548⟩,⟨(R Z2567 u52 52),Z6721,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3508,Z7312,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z161,Z3775,Z7541,Z161⟩,⟨(R Z1014 u52 52),(R (R Z4828 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1856 116),Z6130,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2909 u119 119) u128 128),Z6893,(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨(R Z485 u2 2),(R (R (R Z4022 u8 8) u72 72) u112 112),(R Z7816 u128 128),(R Z485 u2 2)⟩,⟨Z1229,(R (R Z5099 u22 22) u78 78),Z1229,Z1229⟩,⟨(R (R Z2063 u72 72) u112 112),Z6301,(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,⟨(R u121 Z3137 121),Z7050,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z666 u78 78),(R Z4362 u22 22),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u27 Z1400 27),(R Z5465 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 Z2361 110),Z6550,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3351,(R Z7193 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4726,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u91 Z1586 91),Z5943,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2616 u52 52) u55 55),(R (R Z6746 u55 55) u119 119),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,⟨Z3550,Z7357,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7403,(R u65 Z20 65)⟩,⟨(R (R Z906 u2 2) u22 22),(R (R (R Z4763 u8 8) u72 72) u78 78),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨Z1635,(R (R Z6022 u55 55) u119 119),Z1635,Z1635⟩,⟨(R u116 Z2695 116),Z6782,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3837,Z7679,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R (R Z4869 u8 8) u72 72) u112 112),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1895 101),Z6185,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2940 121),Z6936,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4106,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5190 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 (R u108 Z2154 108) 110),(R Z6348 u128 128),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R Z3233 u55 55),Z7083,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z733,(R Z4486 u112 112),Z733,Z733⟩,⟨Z1476,Z5530,Z1476,Z1476⟩,⟨(R Z2431 u112 112),(R (R (R Z6596 u55 55) u99 99) u119 119),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3415,Z7252,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R Z7452 u128 128),(R u65 Z63 65)⟩,⟨Z933,(R (R Z4785 u8 8) u72 72),Z933,Z933⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6048,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2774 u38 38),(R (R Z6827 u55 55) u119 119),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z349 u72 72),Z3880,(R Z7736 u99 99),(R Z349 u72 72)⟩,⟨(R Z1145 u85 85),(R (R Z4902 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6233,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 Z2976 121),Z6982,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z591 u44 44),Z4210,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1357,(R Z5333 u112 112),Z1357,Z1357⟩,⟨(R u108 Z2252 108),(R Z6397 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3274,Z7134,Z3274,Z3274⟩⟩,⟨⟨Z758,(R Z4562 u112 112),Z758,Z758⟩,⟨(R Z1524 u22 22),(R Z5634 u112 112),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2541,(R (R Z6701 u55 55) u119 119),Z2541,Z2541⟩,⟨Z3464,(R Z7291 u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,Z7509,(R u1 Z103 1)⟩,⟨(R u91 Z982 91),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1786,(R Z6100 u128 128),Z1786,Z1786⟩,⟨Z2804,(R (R Z6861 u55 55) u119 119),Z2804,Z2804⟩⟩,⟨⟨Z462,(R (R Z3999 u8 8) u72 72),(R (R (R Z7774 u55 55) u99 99) u119 119),Z462⟩,⟨(R Z1199 u119 119),(R Z5072 u78 78),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2019,Z6273,Z2019,Z2019⟩,⟨(R Z3074 u52 52),Z7028,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z618,(R Z4320 u22 22),Z618,Z618⟩,⟨(R u91 Z1385 91),(R Z5402 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),(R Z6489 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3323,Z7173,Z3323,Z3323⟩⟩,⟨⟨Z783,(R Z4672 u112 112),Z783,Z783⟩,⟨(R Z1552 u78 78),(R Z5754 u112 112),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2574,(R Z6730 u128 128),Z2574,Z2574⟩,⟨Z3514,Z7333,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3784,Z7558,(R (R Z167 u2 2) u8 8)⟩,⟨Z1021,(R (R Z4839 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6137,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z2918 57),Z6902,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4030 u8 8) u72 72),(R (R (R Z7852 u55 55) u119 119) u128 128),(R Z506 u78 78)⟩,⟨Z1236,(R Z5116 u78 78),Z1236,Z1236⟩,⟨(R u57 Z2080 57),Z6307,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z3149 121),Z7056,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z672,(R Z4396 u112 112),Z672,Z672⟩,⟨Z1420,(R Z5470 u22 22),Z1420,Z1420⟩,⟨(R (R u110 (R Z2379 u78 78) 110) u112 112),(R (R Z6561 u55 55) u119 119),(R (R u110 (R Z2379 u78 78) 110) u112 112),(R (R u110 (R Z2379 u78 78) 110) u112 112)⟩,⟨Z3357,Z7204,Z3357,Z3357⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R (R Z4735 u8 8) u72 72),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u91 Z1596 91),Z5960,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2678 116),Z6753,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3568,(R Z7362 u99 99),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7424,(R u65 Z24 65)⟩,⟨Z913,(R (R (R Z4767 u8 8) u72 72) u78 78),Z913,Z913⟩,⟨Z1646,(R Z6028 u128 128),Z1646,Z1646⟩,⟨(R u116 Z2699 116),(R (R Z6791 u55 55) u119 119),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z296 u72 72),Z3859,(R Z7688 u99 99),(R Z296 u72 72)⟩,⟨Z1133,(R (R Z4882 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u101 Z1899 101),Z6194,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2945 121),Z6943,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4128 u78 78),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1319,(R Z5209 u22 22),Z1319,Z1319⟩,⟨(R u108 Z2158 108),Z6358,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R (R Z3259 u119 119) u128 128),Z7087,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z740,(R Z4526 u112 112),Z740,Z740⟩,⟨(R Z1499 u85 85),Z5540,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2444,Z6618,Z2444,Z2444⟩,⟨Z3434,(R Z7257 u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R (R (R Z7459 u55 55) u99 99) u119 119),(R u65 Z67 65)⟩,⟨(R u27 Z941 27),(R (R Z4789 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,(R Z6068 u99 99),Z1712,Z1712⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6837 u55 55) u119 119),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3915 u22 22),Z7743,(R u1 Z411 1)⟩,⟨(R u21 Z1151 21),(R Z4953 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1959 37),Z6237,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2981 121),Z6996,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z596,(R Z4256 u22 22),Z596,Z596⟩,⟨(R u27 Z1367 27),Z5340,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2259 108),Z6449,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3278,(R Z7140 u99 99),Z3278,Z3278⟩⟩,⟨⟨Z764,Z4588,Z764,Z764⟩,⟨Z1528,Z5662,Z1528,Z1528⟩,⟨Z2558,(R Z6708 u128 128),Z2558,Z2558⟩,⟨Z3473,(R Z7298 u99 99),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R (R Z7520 u55 55) u119 119),(R u65 Z116 65)⟩,⟨Z995,(R (R (R Z4812 u8 8) u22 22) u72 72),Z995,Z995⟩,⟨Z1818,Z6109,Z1818,Z1818⟩,⟨Z2874,(R (R Z6881 u55 55) u119 119),Z2874,Z2874⟩⟩,⟨⟨Z471,(R (R Z4007 u8 8) u72 72),(R (R Z7790 u99 99) u128 128),Z471⟩,⟨Z1208,(R (R Z5088 u22 22) u78 78),Z1208,Z1208⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6285 u55 55) u119 119),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7035 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z634,(R (R Z4342 u22 22) u112 112),Z634,Z634⟩,⟨(R u91 Z1390 91),(R Z5433 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z6498 u99 99),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3331,(R Z7179 u99 99),Z3331,Z3331⟩⟩,⟨⟨Z790,Z4708,Z790,Z790⟩,⟨(R u27 Z1559 27),Z5869,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2580 116),Z6734,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3521,(R (R Z7341 u55 55) u119 119),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3791,(R (R (R Z7566 u55 55) u119 119) u128 128),(R Z188 u72 72)⟩,⟨Z1027,(R (R Z4847 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u37 Z1878 37),Z6158,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2926 57),Z6909,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4038 u8 8) u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1248 u72 72),(R Z5162 u78 78),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2112,Z6317,Z2112,Z2112⟩,⟨Z3173,Z7065,Z3173,Z3173⟩⟩,⟨⟨Z677,Z4420,Z677,Z677⟩,⟨(R u91 Z1424 91),(R (R Z5490 u22 22) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2383,(R Z6566 u128 128),Z2383,Z2383⟩,⟨Z3375,Z7212,Z3375,Z3375⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4747 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1606,Z5973,Z1606,Z1606⟩,⟨(R u116 Z2682 116),(R (R Z6762 u55 55) u119 119),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3577,(R (R Z7369 u99 99) u128 128),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R (R Z7432 u55 55) u119 119),(R u65 Z28 65)⟩,⟨Z923,(R (R Z4774 u8 8) u72 72),Z923,Z923⟩,⟨(R Z1655 u128 128),Z6038,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6798,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3863,(R Z7702 u99 99),(R (R Z321 u5 5) u8 8)⟩,⟨Z1137,(R (R (R Z4886 u8 8) u72 72) u112 112),Z1137,Z1137⟩,⟨(R u101 Z1904 101),Z6214,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2949 57),(R Z6950 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z570,(R Z4146 u78 78),Z570,Z570⟩,⟨Z1331,(R Z5216 u22 22),Z1331,Z1331⟩,⟨Z2181,(R Z6368 u99 99),Z2181,Z2181⟩,⟨Z3266,Z7108,Z3266,Z3266⟩⟩,⟨⟨Z747,Z4538,Z747,Z747⟩,⟨Z1504,(R Z5568 u112 112),Z1504,Z1504⟩,⟨(R (R Z2458 u44 44) u46 46),(R (R Z6624 u55 55) u119 119),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3441,(R (R Z7264 u99 99) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3694,(R Z7467 u128 128),(R u65 Z71 65)⟩,⟨(R u27 Z954 27),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1737 u2 2) u38 38),Z6084,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2792,(R (R Z6846 u55 55) u119 119),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z3980 u8 8) u72 72) u78 78),Z7760,(R u65 Z434 65)⟩,⟨(R u21 Z1162 21),Z4968,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1971 37),Z6249,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7001 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4286 u112 112),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1377 27),Z5352,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2269 108),(R Z6457 u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3282,Z7147,Z3282,Z3282⟩⟩,⟨⟨Z771,Z4646,Z771,Z771⟩,⟨Z1539,(R Z5737 u112 112),Z1539,Z1539⟩,⟨(R Z2562 u52 52),(R (R (R Z6712 u55 55) u119 119) u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3491,(R Z7306 u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3760,(R Z7534 u99 99),(R Z139 u99 99)⟩,⟨Z1006,(R (R Z4816 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1831,Z6121,Z1831,Z1831⟩,⟨(R u116 Z2897 116),Z6887,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z480 u2 2),(R (R Z4014 u8 8) u72 72),Z7809,(R Z480 u2 2)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z5092 u22 22) u78 78),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R (R Z2059 u72 72) u112 112),(R Z6290 u128 128),(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,⟨(R u57 Z3118 57),Z7041,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4354 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1396 27),(R Z5454 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),(R Z6534 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3341,(R Z7187 u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z801 u8 8),Z4716,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),Z5882,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2586,(R Z6739 u99 99),Z2586,Z2586⟩,⟨Z3539,Z7348,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3813,Z7644,(R Z192 u72 72)⟩,⟨(R u116 Z1031 116),(R (R Z4855 u8 8) u72 72),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1885 37),(R (R Z6164 u55 55) u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2930 121),Z6922,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4046 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1252 u72 72),(R Z5171 u78 78),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6339,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨Z3193,Z7070,Z3193,Z3193⟩⟩,⟨⟨Z685,(R Z4444 u112 112),Z685,Z685⟩,⟨Z1446,(R Z5505 u22 22),Z1446,Z1446⟩,⟨Z2392,(R Z6582 u99 99),Z2392,Z2392⟩,⟨Z3382,Z7233,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4754 u8 8) u72 72) u78 78),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1620,Z5992,Z1620,Z1620⟩,⟨(R u116 Z2687 116),Z6768,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3589,(R Z7376 u128 128),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32773 ok32773)
