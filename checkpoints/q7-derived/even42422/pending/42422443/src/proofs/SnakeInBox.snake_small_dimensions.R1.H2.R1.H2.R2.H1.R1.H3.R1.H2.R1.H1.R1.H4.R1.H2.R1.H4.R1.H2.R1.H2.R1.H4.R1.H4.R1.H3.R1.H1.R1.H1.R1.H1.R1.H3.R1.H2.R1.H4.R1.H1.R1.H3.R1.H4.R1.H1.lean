import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s30406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 59927477723149) (lf 9150593959243499175976) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376054855) (lf 1044949469739221043) (lf 6376054855) (lf 6376054855)) (node (lf 9372026984762365821102) (lf 8560226102284798001212) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1695903) (lf 3359103) (lf 1695903) (lf 1695903)) (node (lf 8120639541) (lf 9298023803242437673012) (lf 8120639541) (lf 8120639541)) (node (lf 1135028616763703452) (lf 8560136001704948105224) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141303956185273) (lf 9445804944504986124382) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537051025421) (lf 1008922874964869204) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401632412) (lf 1080990369707769956) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772442787) (lf 999902477677985804) (lf 15772442787) (lf 15772442787)) (lf 141304358985919)) (node (node (lf 99517413499013) (lf 1035937875927810076) (lf 99517413499013) (lf 99517413499013)) (node (lf 647235) (lf 122057803939852) (lf 647235) (lf 647235)) (node (lf 136905372803273) (lf 1044925280483098660) (lf 136905372803273) (lf 136905372803273)) (lf 3227925))) (node (node (node (lf 1335429) (lf 3178845) (lf 1335429) (lf 1335429)) (node (lf 3154485289) (lf 7896017206044386557996) (lf 3154485289) (lf 3154485289)) (node (lf 189122443133012) (lf 1062977067421630568) (lf 189122443133012) (lf 189122443133012)) (node (lf 1153054011597586640) (lf 9445795918614033694780) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5704687635) (lf 954848893110747164) (lf 5704687635) (lf 5704687635)) (node (lf 34638576050203) (lf 8265105220901695832128) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162911) (lf 8191345235418162102280) (lf 123710025162911) (lf 123710025162911)) (lf 16980598971)) (node (node (lf 120958896808090) (lf 138554572472444) (lf 120958896808090) (lf 120958896808090)) (node (lf 12819226783) (lf 693629117391912968) (lf 12819226783) (lf 12819226783)) (node (lf 15369789605) (lf 1071971067906097164) (lf 15369789605) (lf 15369789605)) (lf 70927023611969)) (node (node (lf 15503515811) (lf 9150611967044938924060) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 891811142845382682) (lf 7449862223) (lf 7449862223)) (node (lf 15906726115) (lf 8560226089090658467876) (lf 15906726115) (lf 15906726115)) (lf 3277089))) (node (node (node (lf 4764803079) (lf 3424615) (lf 4764803079) (lf 4764803079)) (node (lf 1466531) (lf 131954818514988) (lf 1466531) (lf 1466531)) (node (lf 14967070931) (lf 1071931485486940168) (lf 14967070931) (lf 14967070931)) (node (lf 1728691) (lf 9445732873716808532038) (lf 1728691) (lf 1728691))) (node (node (lf 14429708439) (lf 1008898685709058088) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860085) (lf 1008923977697722454) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 84665214124044) (lf 6510338129) (lf 6510338129)) (lf 114852675792889672658419772)) (node (node (lf 6510092319) (lf 6641602571436743295004) (lf 6510092319) (lf 6510092319)) (node (lf 581699) (lf 1044933528968298504) (lf 581699) (lf 581699)) (node (lf 108203214782563847118569510) (lf 1153052355081388044) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 141304224751809)) (node (node (lf 101716168319113) (lf 900814494748737576) (lf 101716168319113) (lf 101716168319113)) (node (lf 184724396580942) (lf 120958292295722) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091621) (lf 9445804912619148918820) (lf 139104396091621) (lf 139104396091621)) (lf 3440943))) (node (node (node (lf 145138219294724) (lf 3482023) (lf 145138219294724) (lf 145138219294724)) (node (lf 1564857) (lf 9372080991117006307372) (lf 1564857) (lf 1564857)) (node (lf 105181121531399715726983196) (lf 8117306057544056471560) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16443547829) (lf 8781695128555888640080) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421711769747) (lf 963865987970154542) (lf 87421711769747) (lf 87421711769747)) (node (lf 139100906021045) (lf 1080987070233313366) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212113) (lf 1044925280483049484) (lf 123710025212113) (lf 123710025212113)) (lf 139104127525053)) (node (node (lf 1017911383462019235) (lf 8264952078723155656732) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 118210990497927) (lf 90167939727372) (lf 118210990497927) (lf 118210990497927)) (node (lf 57731273498665) (lf 9445624763136495632410) (lf 57731273498665) (lf 57731273498665)) (lf 3318163)) (node (node (lf 3020251173) (lf 1080969474959999016) (lf 3020251173) (lf 3020251173)) (node (lf 14698602707) (lf 936857586157355078) (lf 14698602707) (lf 14698602707)) (node (lf 132507192090855) (lf 1153035862406725674) (lf 132507192090855) (lf 132507192090855)) (lf 3391803)))) (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 15839232173) (lf 1080990365681238056) (lf 15839232173) (lf 15839232173)) (node (lf 122609976631495) (lf 1062963868517138483) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363565) (lf 8191345264005464424508) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1704072) (lf 3309953) (lf 1704072) (lf 1704072)) (node (lf 12416622761) (lf 1080987067951611956) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 7674737322161552801800) (lf 53332690001951) (lf 53332690001951)) (lf 1121531563521933496)) (node (node (lf 761885) (lf 1144030863786229844) (lf 761885) (lf 761885)) (node (lf 8523358271) (lf 1144050660901109880) (lf 8523358271) (lf 8523358271)) (node (lf 57731139264549) (lf 1153024867290284044) (lf 57731139264549) (lf 57731139264549)) (lf 140204578824415)) (node (node (lf 8412490009117514285188) (lf 8412670146501176623132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876635) (lf 127555362160652) (lf 876635) (lf 876635)) (node (lf 9150634525732254580904) (lf 8191201135623248773156) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227927))) (node (node (node (lf 89070240841860) (lf 3293533) (lf 89070240841860) (lf 89070240841860)) (node (lf 1369129474180087848) (lf 9297996777246626889772) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6376104027) (lf 1153051258992459884) (lf 6376104027) (lf 6376104027)) (node (lf 2007267) (lf 8560226107782356140102) (lf 2007267) (lf 2007267))) (node (node (lf 1243039680132513810) (lf 131951865561116) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 138001394393243) (lf 1080987068756918336) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612319) (lf 9445723832432693313544) (lf 140202699612319) (lf 140202699612319)) (lf 16846250171)) (node (node (lf 6375596059) (lf 7895918118056491204636) (lf 6375596059) (lf 6375596059)) (node (lf 532543) (lf 135798813179912) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 1062970465587003404) (lf 16443580645) (lf 16443580645)) (lf 70926620958785)) (node (node (lf 8486285992611741450374) (lf 1117024659453181980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712335) (lf 1112497970618089508) (lf 1712335) (lf 1712335)) (node (lf 1126030764565946594) (lf 8560280132286187012132) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3457387) (lf 11208302727) (lf 11208302727)) (node (lf 4094074917) (lf 1080981569856520236) (lf 4094074917) (lf 4094074917)) (node (lf 16846119067) (lf 6936669400828223897608) (lf 16846119067) (lf 16846119067)) (node (lf 8389566565) (lf 9445795924111591833670) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268885128) (lf 810742501127651372) (lf 10268885128) (lf 10268885128)) (node (lf 35738221977645) (lf 1117015866312949856) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510338129) (lf 990876586591076364) (lf 6510338129) (lf 6510338129)) (lf 141304224768189)) (node (node (lf 1297089473536049180) (lf 7822194192156302082076) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 15369576581) (lf 1062947927477813256) (lf 15369576581) (lf 15369576581)) (node (lf 131407277777095) (lf 936833390257455130) (lf 131407277777095) (lf 131407277777095)) (lf 141303956250849)) (node (node (lf 1044936279962468516) (lf 1080958479843557416) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 132506252353737) (lf 140749501890602) (lf 132506252353737) (lf 132506252353737)) (node (lf 1135039063399416036) (lf 1062952873400696874) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244337))) (node (node (node (lf 110512261243017) (lf 3473779) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564851) (lf 9298023799943902789678) (lf 1564851) (lf 1564851)) (node (lf 123709890978005) (lf 9445471630853560107016) (lf 123709890978005) (lf 123709890978005)) (node (lf 991351) (lf 9445804936808404729936) (lf 991351) (lf 991351))) (node (node (lf 981871590655615122) (lf 131953476173876) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557138605) (lf 1080990368768245846) (lf 106115557138605) (lf 106115557138605)) (node (lf 1153045214564942032) (lf 103358119886860) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445872513899808129212)) (node (node (lf 88255274414894044227608610) (lf 900822190524940316) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035941177416278150) (lf 108856349188108) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1621361843598311464) (lf 8707800036183045177370) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3211529)) (node (node (lf 24741897609229) (lf 1026930677478359080) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1044943977214443590) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 1044957166320730154) (lf 132507192058031) (lf 132507192058031)) (lf 3309885)))) (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 4228243499) (lf 9372062974519473537064) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568553951382) (lf 1112519963803762768) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419363537) (lf 9445723861019995635772) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 679955) (lf 131952938606636) (lf 679955) (lf 679955)) (node (lf 12953526425) (lf 1135017069743407162) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664186958) (lf 8781541966586139164680) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8389615723)) (node (node (lf 4093878285) (lf 1135024764043100246) (lf 4093878285) (lf 4093878285)) (node (lf 8523341855) (lf 12013461516) (lf 8523341855) (lf 8523341855)) (node (lf 64328477483045) (lf 1044943972181000204) (lf 64328477483045) (lf 64328477483045)) (lf 9445881521099733975230)) (node (node (lf 3154452519) (lf 9371909845535072895004) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 129754385448972) (lf 1925339) (lf 1925339)) (node (lf 7449976939) (lf 7674737337554715590692) (lf 7449976939) (lf 7449976939)) (lf 3244315))) (node (node (node (lf 2483101701) (lf 3244383) (lf 2483101701) (lf 2483101701)) (node (lf 167130062749736) (lf 8486367059599694495788) (lf 167130062749736) (lf 167130062749736)) (node (lf 6376087635) (lf 74769609359368) (lf 6376087635) (lf 6376087635)) (node (lf 2023651) (lf 8191345269503022563398) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 963857191877132318) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126004372998078618) (lf 1080989267780206656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161129118) (lf 9445732839631948070920) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889607277)) (node (node (lf 10671579287) (lf 7822176177757792567324) (lf 10671579287) (lf 10671579287)) (node (lf 532537) (lf 936847137911209992) (lf 532537) (lf 532537)) (node (lf 15906676901) (lf 1062971565098647564) (lf 15906676901) (lf 15906676901)) (lf 141304359002337)) (node (node (lf 7046766629) (lf 9372062967922403770396) (lf 7046766629) (lf 7046766629)) (node (lf 16040845519) (lf 1112503468176310308) (lf 16040845519) (lf 16040845519)) (node (lf 1639378441399517228) (lf 8707863092075386617892) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3375401))) (node (node (node (lf 1630343) (lf 3309933) (lf 1630343) (lf 1630343)) (node (lf 134702859460773) (lf 9371954890327439704108) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725718605909) (lf 8559982879317617229832) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980582645) (lf 8707854109065387671632) (lf 16980582645) (lf 16980582645))) (node (node (lf 12349284488) (lf 963864888458526764) (lf 12349284488) (lf 12349284488)) (node (lf 68723839311917) (lf 1117018065336205412) (lf 68723839311917) (lf 68723839311917)) (node (lf 794717) (lf 1071941381091704844) (lf 794717) (lf 794717)) (lf 141304224719069)) (node (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 125358554284164) (lf 1071955126732570632) (lf 125358554284164) (lf 125358554284164)) (node (lf 131407143526567) (lf 8191201130125690634266) (lf 131407143526567) (lf 131407143526567)) (lf 9482770506747171700960)) (node (node (lf 32438747504683) (lf 9150368779262130241576) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898670280) (lf 936852084572684348) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1135039063399366828) (lf 999907975236206634) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3424565))) (node (node (node (lf 352267) (lf 3408249) (lf 352267) (lf 352267)) (node (lf 1564823) (lf 1035937877135769646) (lf 1564823) (lf 1564823)) (node (lf 121510733455517) (lf 999873890375516168) (lf 121510733455517) (lf 121510733455517)) (node (lf 2040055) (lf 9445732885811436437596) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 1008911879848591424) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 1080989269927690336) (lf 139101174472861) (lf 139101174472861)) (node (lf 140752589668560) (lf 122052099260428) (lf 140752589668560) (lf 140752589668560)) (lf 70927023824991)) (node (node (lf 99517145063587) (lf 7822284264148849655836) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638012103) (lf 114354578415628) (lf 15638012103) (lf 15638012103)) (node (lf 128108608659657) (lf 8781641055673546145818) (lf 128108608659657) (lf 128108608659657)) (lf 3326217)) (node (node (lf 4094009381) (lf 7896161319033439420456) (lf 4094009381) (lf 4094009381)) (node (lf 7852499029) (lf 1071965574978715718) (lf 7852499029) (lf 7852499029)) (node (lf 140203773485287) (lf 8117459208518689669180) (lf 140203773485287) (lf 140203773485287)) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3227993) (lf 548899) (lf 548899)) (node (lf 11142328850567594852390) (lf 8264925065921484406828) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120885333) (lf 1071977669606621276) (lf 8120885333) (lf 8120885333)) (node (lf 141303419314385) (lf 9445732868219250393148) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161207443) (lf 756690509506084892) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 1135017070146060352) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424395685918) (lf 8560226073697495678984) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 8523833403)) (node (node (lf 121508719730843) (lf 1144037460855996512) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114341567) (lf 74774776741896) (lf 17114341567) (lf 17114341567)) (node (lf 15638241507) (lf 990906273405468684) (lf 15638241507) (lf 15638241507)) (lf 70927023841377)) (node (node (lf 11745435815) (lf 9150593952646429409308) (lf 11745435815) (lf 11745435815)) (node (lf 6376005711) (lf 130853897093132) (lf 6376005711) (lf 6376005711)) (node (lf 7449960491) (lf 8707755005684329529380) (lf 7449960491) (lf 7449960491)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 9371810775139363586092) (lf 417827) (lf 417827)) (node (lf 14967087323) (lf 990866690986311688) (lf 14967087323) (lf 14967087323)) (node (lf 2056403) (lf 9445723866517553774662) (lf 2056403) (lf 2056403))) (node (node (lf 14429659287) (lf 774711505085366312) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 1144046259633373248) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 8781713103371979554824) (lf 6510338141) (lf 6510338141)) (lf 70926889492541)) (node (node (lf 14966841503) (lf 8486258964412544385052) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231151800) (lf 999897532694511624) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273482311) (lf 1071984262045827084) (lf 57731273482311) (lf 57731273482311)) (lf 141304358904001)) (node (node (lf 7046766601) (lf 1080958479172468766) (lf 7046766601) (lf 7046766601)) (node (lf 184724396580942) (lf 108863664209962) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057873069) (lf 8781695104366632828964) (lf 132507057873069) (lf 132507057873069)) (lf 3195179))) (node (node (node (lf 1188972292462395396) (lf 3244399) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1098979476296319140) (lf 1135039059036438572) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057693) (lf 738665108498317320) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549861) (lf 8707863116264642429008) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738740763) (lf 1135001674298916908) (lf 50031738740763) (lf 50031738740763)) (node (lf 95509714830349899919622172) (lf 136355549610104) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8657838161) (lf 891802890870751244) (lf 8657838161) (lf 8657838161)) (lf 141304224522429)) (node (node (lf 2886000675) (lf 1080959578549895196) (lf 2886000675) (lf 2886000675)) (node (lf 12027664488512300269574) (lf 1152996279988445192) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 8191246166121964421146) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9482770504547611443392)) (node (node (lf 90068884478223274941366282) (lf 900825489865179176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102157552558725185994768402) (lf 1062952878165819452) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13503584176538450182190) (lf 999913472794427434) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3408183))) (node (node (node (lf 9887652997285959254020) (lf 3375485) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2023575) (lf 1080987067548958766) (lf 2023575) (lf 2023575)) (node (lf 139103053717661) (lf 1152996279987814408) (lf 139103053717661) (lf 139103053717661)) (node (lf 2039929) (lf 8781695136252470034526) (lf 2039929) (lf 2039929))) (node (node (lf 6241361947) (lf 123158725328992) (lf 6241361947) (lf 6241361947)) (node (lf 139100905906333) (lf 1144046261780856928) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772459235) (lf 140746078633996) (lf 15772459235) (lf 15772459235)) (lf 115457138711704186634616894)) (node (node (lf 125906229436579) (lf 9150449837458353291292) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638077641) (lf 120952453488652) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 8781713113267584204826) (lf 136904835915977) (lf 136904835915977)) (lf 3260685)) (node (node (lf 7315365933) (lf 8265105207707556298792) (lf 7315365933) (lf 7315365933)) (node (lf 16443482325) (lf 999913472794427443) (lf 16443482325) (lf 16443482325)) (node (lf 140203773255855) (lf 8781541995173441486908) (lf 140203773255855) (lf 140203773255855)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 90117) (lf 90117)) (node (lf 130304812884133) (lf 9298167911833444024360) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839052823) (lf 1044949474772582480) (lf 5839052823) (lf 5839052823)) (node (lf 9372026984762097385646) (lf 8707800054874742849596) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 4362543145) (lf 131954818580532) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232471708) (lf 8707709954294892953608) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153058410315284712) (lf 8781713156148537688168) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51129237069837) (lf 131955623657556) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298010295745849426076) (lf 1117024664285020260) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1053968771944571042) (lf 1044938474622779404) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304358887647)) (node (node (lf 125906229436549) (lf 131954818383900) (lf 125906229436549) (lf 125906229436549)) (node (lf 745551) (lf 122053777408012) (lf 745551) (lf 745551)) (node (lf 9150666052579048063176) (lf 1062939679261016100) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277077))) (node (node (node (lf 1204359) (lf 3195229) (lf 1204359) (lf 1204359)) (node (lf 4362461229) (lf 1080962878158569516) (lf 4362461229) (lf 4362461229)) (node (lf 189124053827670) (lf 1071984266676387944) (lf 189124053827670) (lf 189124053827670)) (node (lf 111830139851395718072385586) (lf 9445804925813288452156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5704687645) (lf 963856092365504540) (lf 5704687645) (lf 5704687645)) (node (lf 67623924883483) (lf 8486466149786613104704) (lf 67623924883483) (lf 67623924883483)) (node (lf 140202833862863) (lf 8560280116893024223240) (lf 140202833862863) (lf 140202833862863)) (lf 17114816747)) (node (node (lf 14765490333) (lf 139654084100222) (lf 14765490333) (lf 14765490333)) (node (lf 17114325167) (lf 1112473779482869768) (lf 17114325167) (lf 17114325167)) (node (lf 134706081112293) (lf 1153035862406725644) (lf 134706081112293) (lf 134706081112293)) (lf 70926889590881)) (node (node (lf 11745419399) (lf 9298185919634883772444) (lf 11745419399) (lf 11745419399)) (node (lf 14027448519) (lf 936847139119169562) (lf 14027448519) (lf 14027448519)) (node (lf 16846266603) (lf 8707800041680603316260) (lf 16846266603) (lf 16846266603)) (lf 3293473))) (node (node (node (lf 4764917767) (lf 3539303) (lf 4764917767) (lf 4764917767)) (node (lf 1466515) (lf 1135017068803883052) (lf 1466515) (lf 1466515)) (node (lf 16846151899) (lf 1152996279987568648) (lf 16846151899) (lf 16846151899)) (node (lf 9224480056518695862450) (lf 8707908146763358076998) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642887) (lf 131952670867496) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 1035945575461994582) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838175) (lf 846761396367736844) (lf 8657838175) (lf 8657838175)) (lf 114852675792889672658288700)) (node (node (lf 6510092317) (lf 6862963500321660567580) (lf 6510092317) (lf 6510092317)) (node (lf 680003) (lf 1044909888327450632) (lf 680003) (lf 680003)) (node (lf 108203214782563297027211302) (lf 7305649328194964455450) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 141304224686305)) (node (node (lf 128105521160357) (lf 7895981175048344272936) (lf 128105521160357) (lf 128105521160357)) (node (lf 22549364817) (lf 127555362160682) (lf 22549364817) (lf 22549364817)) (node (lf 132507057823917) (lf 891816085010481194) (lf 132507057823917) (lf 132507057823917)) (lf 3522863))) (node (node (node (lf 11342651529) (lf 3359091) (lf 11342651529) (lf 11342651529)) (node (lf 1515687) (lf 900818893197967406) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 8191093033839028895752) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443416757) (lf 9445777915210640457808) (lf 16443416757) (lf 16443416757))) (node (node (lf 102815008792731) (lf 131953073520686) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399599773) (lf 9150593984532266614870) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345490653) (lf 1062939679260966924) (lf 141302345490653) (lf 141302345490653)) (lf 9445872513900345131228)) (node (node (lf 1351717) (lf 1080962877084827676) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 135800692178956) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500754985) (lf 8117504225823265783834) (lf 66527500754985) (lf 66527500754985)) (lf 3547567)) (node (node (lf 4094009387) (lf 9150449844055423057960) (lf 4094009387) (lf 4094009387)) (node (lf 14430134419) (lf 1112503470458011718) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735787) (lf 999920069864292394) (lf 140203907735787) (lf 140203907735787)) (lf 3522875)))) (node (node (node (node (lf 90119) (lf 3244369) (lf 90119) (lf 90119)) (node (lf 129754989961380) (lf 1117024660258488360) (lf 129754989961380) (lf 129754989961380)) (node (lf 122609976631447) (lf 1062963873282097232) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192107217) (lf 8560280145480326545468) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1204243) (lf 131952670171176) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 1117024661063794740) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 8117459179931387346952) (lf 69825498701855) (lf 69825498701855)) (lf 1153058410315186360)) (node (node (lf 4093878285) (lf 1008923974476496982) (lf 4093878285) (lf 4093878285)) (node (lf 4228341807) (lf 1144052859924365436) (lf 4228341807) (lf 4228341807)) (node (lf 59930162520101) (lf 936857579513495564) (lf 59930162520101) (lf 59930162520101)) (lf 140203773386943)) (node (node (lf 8412526037914533249156) (lf 8265105201110486532124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12175328519692063621130) (lf 127551335628812) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9150666052579047833768) (lf 8560136017098110894116) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3277079))) (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (node (lf 167128854790184) (lf 900825490133614636) (lf 167128854790184) (lf 167128854790184)) (node (lf 6241869907) (lf 1153052358504087662) (lf 6241869907) (lf 6241869907)) (node (lf 2007251) (lf 8707800060372300988486) (lf 2007251) (lf 2007251))) (node (node (lf 1243039680132431876) (lf 864778000074801182) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 855787295844221082) (lf 9150593972437638709312) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194702) (lf 8560289124092278980616) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 16846119099)) (node (node (lf 6375596055) (lf 8264852999531353325596) (lf 6375596055) (lf 6375596055)) (node (lf 532541) (lf 846775145363636232) (lf 532541) (lf 532541)) (node (lf 15638241445) (lf 1071977664975962124) (lf 15638241445) (lf 15638241445)) (lf 14167680482238152835136)) (node (node (lf 1384489) (lf 1135039057962696732) (lf 1384489) (lf 1384489)) (node (lf 14966972615) (lf 936838887815667748) (lf 14966972615) (lf 14966972615)) (node (lf 1941613) (lf 8707854084876131860516) (lf 1941613) (lf 1941613)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337380) (lf 9371909854331165917228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675162) (lf 7305604282303086018568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566549) (lf 9445804931310846591046) (lf 8389566549) (lf 8389566549))) (node (node (lf 12349284502) (lf 864785696656195628) (lf 12349284502) (lf 12349284502)) (node (lf 35738221977629) (lf 1135030264822464608) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838175) (lf 999883785980035084) (lf 8657838175) (lf 8657838175)) (lf 139105067180253)) (node (node (lf 1297089473536049180) (lf 7895981168451274506268) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 15302557896) (lf 1062924286836965384) (lf 15302557896) (lf 15302557896)) (node (lf 131407277777063) (lf 7305757414586021543962) (lf 131407277777063) (lf 131407277777063)) (lf 141303956250817)) (node (node (lf 1044928033423917192) (lf 9150359772062875484200) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101206729) (lf 891816088298897468) (lf 15101206729) (lf 15101206729)) (node (lf 1080994218402152620) (lf 1153024867290284074) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3309873))) (node (node (node (lf 7379454317793297612932) (lf 3539315) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466535) (lf 9371810776238875213870) (lf 1466535) (lf 1466535)) (node (lf 139103322218715) (lf 846751500763217928) (lf 139103322218715) (lf 139103322218715)) (node (lf 1040503) (lf 8560289170271767347292) (lf 1040503) (lf 1040503))) (node (node (lf 981886983952629915) (lf 109964048924736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139101174472885) (lf 1117024663345496150) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709958095056) (lf 108856349114380) (lf 123709958095056) (lf 123709958095056)) (lf 9335178535360133824700)) (node (node (lf 88255274378863047984037892) (lf 8264979100320919928860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575462789254) (lf 108863664209932) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1621361843598295080) (lf 8781587012478017601562) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3227913)) (node (node (lf 59926403964965) (lf 1035937876733116456) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241820755) (lf 1112516664597741638) (lf 6241820755) (lf 6241820755)) (node (lf 140203907735759) (lf 1153043558988234794) (lf 140203907735759) (lf 140203907735759)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3195219) (lf 155659) (lf 155659)) (node (lf 7449468971) (lf 9372080988917983051816) (lf 7449468971) (lf 7449468971)) (node (lf 1108003719927611542) (lf 1153035865829670992) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419347177) (lf 8560289152679581302844) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1812127763) (lf 1135001672419401772) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 1080987068354265146) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 9445624753240890982408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8389615707)) (node (node (lf 6241361933) (lf 1144031963297857622) (lf 6241361933) (lf 6241361933)) (node (lf 12953575611) (lf 135803645329459) (lf 12953575611) (lf 12953575611)) (node (lf 64328745918501) (lf 1062958370958917644) (lf 64328745918501) (lf 64328745918501)) (lf 9445881518900173848766)) (node (node (lf 6912548903) (lf 8412724189696705167388) (lf 6912548903) (lf 6912548903)) (node (lf 15705260238) (lf 129750358917132) (lf 15705260238) (lf 15705260238)) (node (lf 7315742819) (lf 8117459195324550135844) (lf 7315742819) (lf 7315742819)) (lf 3277083))) (node (node (node (lf 106501) (lf 3277151) (lf 106501) (lf 106501)) (node (lf 1466419) (lf 1080969475228434476) (lf 1466419) (lf 1466419)) (node (lf 8255168603) (lf 846751500762972168) (lf 8255168603) (lf 8255168603)) (node (lf 2023635) (lf 8560280150977884684358) (lf 2023635) (lf 2023635))) (node (node (lf 10268893331) (lf 1008893188150919198) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 1080990367291850816) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 8707908112678497615880) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889607261)) (node (node (lf 12819095707) (lf 7895963154052764991516) (lf 12819095707) (lf 12819095707)) (node (lf 1056833) (lf 1112503466297262088) (lf 1056833) (lf 1056833)) (node (lf 16443547813) (lf 1071978764487606284) (lf 16443547813) (lf 16443547813)) (lf 141304359002305)) (node (node (lf 57727112224777) (lf 9372080982320913285148) (lf 57727112224777) (lf 57727112224777)) (node (lf 1827023) (lf 1044933530847346724) (lf 1827023) (lf 1827023)) (node (lf 13429788191944845590572) (lf 8781650068370359042084) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408169))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 846777897163571364) (lf 8486529189186280128556) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725718605853) (lf 8707556831907562078216) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114405) (lf 8781641085360360095824) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 1008900884732313644) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 1144039663100477540) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313297) (lf 1153006175592333324) (lf 70925010313297) (lf 70925010313297)) (lf 141304224719037)) (node (node (lf 2617548835) (lf 9297933718055750565916) (lf 2617548835) (lf 2617548835)) (node (lf 15302557828) (lf 1071931486091722760) (lf 15302557828) (lf 15302557828)) (node (lf 9076870068535266394310) (lf 8707709964190497603610) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9482770506747171700928)) (node (node (lf 58827831877675) (lf 9297942731852075089960) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 1112503469786923068) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 1062958370958917674) (lf 1957999) (lf 1957999)) (lf 3473717))) (node (node (node (lf 1206980094170578948) (lf 3449251) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023615) (lf 1117002670428586030) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 1044909887320309768) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089207) (lf 9445777921807710224476) (lf 2089207) (lf 2089207))) (node (node (lf 237595) (lf 131954281480256) (lf 237595) (lf 237595)) (node (lf 103915996946589) (lf 9298185957018279116896) (lf 103915996946589) (lf 103915996946589)) (node (lf 140752589652176) (lf 127550328487948) (lf 140752589652176) (lf 140752589652176)) (lf 70927023726687)) (node (node (lf 125905424130211) (lf 8265006121918684200988) (lf 125905424130211) (lf 125905424130211)) (node (lf 13490512009) (lf 114361222430732) (lf 13490512009) (lf 13490512009)) (node (lf 128108608659625) (lf 9445723842328297963546) (lf 128108608659625) (lf 128108608659625)) (lf 3178765)) (node (node (lf 3020201997) (lf 8265096200508301541416) (lf 3020201997) (lf 3020201997)) (node (lf 761941) (lf 1153030368271532102) (lf 761941) (lf 761941)) (node (lf 131407411994799) (lf 8191246184813662093372) (lf 131407411994799) (lf 131407411994799)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 6862999537914772619308) (lf 16040452263) (lf 16040452263)) (node (lf 8120967255) (lf 1153042462899437660) (lf 8120967255) (lf 8120967255)) (node (lf 1085498367919587536) (lf 8707908141265799938108) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161240211) (lf 774704908015599644) (lf 14161240211) (lf 14161240211)) (node (lf 9150449853405299277976) (lf 8265096213702441074752) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025195735) (lf 8707800026287440527368) (lf 123710025195735) (lf 123710025195735)) (lf 17114833147)) (node (node (lf 12617752730) (lf 131956697399396) (lf 12617752730) (lf 12617752730)) (node (lf 12819325103) (lf 135798812934152) (lf 12819325103) (lf 12819325103)) (node (lf 128108474425509) (lf 999913472794427404) (lf 128108474425509) (lf 128108474425509)) (lf 70927023841345)) (node (node (lf 11342766215) (lf 9371954881531346681884) (lf 11342766215) (lf 11342766215)) (node (lf 7449747535) (lf 130849870561292) (lf 7449747535) (lf 7449747535)) (node (lf 8255266859) (lf 9445624768634053771300) (lf 8255266859) (lf 8255266859)) (lf 3178785))) (node (node (node (lf 1122437) (lf 3391845) (lf 1122437) (lf 1122437)) (node (lf 417811) (lf 963880282963492908) (lf 417811) (lf 417811)) (node (lf 14832853203) (lf 999873890375270408) (lf 14832853203) (lf 14832853203)) (node (lf 2056371) (lf 8560289158177139441734) (lf 2056371) (lf 2056371))) (node (node (lf 10671546515) (lf 109962438311976) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311931) (lf 9298276011418640646208) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051153) (lf 9445795890026731372552) (lf 53332690051153) (lf 53332690051153)) (lf 70926889361469)) (node (node (lf 999903581552459926) (lf 1080956280014962716) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922748) (lf 999873892053663752) (lf 140750441922748) (lf 140750441922748)) (node (lf 61029942616135) (lf 1153049056546455564) (lf 61029942616135) (lf 61029942616135)) (lf 141304358772929)) (node (node (lf 89464347826474012186542088) (lf 9371720695450234617886) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 184724396580942) (lf 135802974158890) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127639781) (lf 9445777891021384646692) (lf 139104127639781) (lf 139104127639781)) (lf 3244331))) (node (node (node (lf 145136138895364) (lf 3285391) (lf 145136138895364) (lf 145136138895364)) (node (lf 1098981675319574692) (lf 1144046258291195948) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725718556701) (lf 6936714436824497684488) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549845) (lf 8781650092559614853200) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590831888008332066826) (lf 1144008873553674284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 95509714830349899516968988) (lf 8412724220483030745172) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 794705) (lf 936838887815544844) (lf 794705) (lf 794705)) (lf 139104664527069)) (node (node (lf 6644129827) (lf 6862999529118679597084) (lf 6644129827) (lf 6644129827)) (node (lf 12027736546106338197510) (lf 135800021008396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 8560181047596826542106) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482761497348356702400)) (node (node (lf 90068884532267570048622602) (lf 7822284270745919422504) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430150867) (lf 1112518862949941308) (lf 14430150867) (lf 14430150867)) (node (lf 13503516619794991923246) (lf 1044949469739221034) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3424567))) (node (node (node (lf 1302663) (lf 3391869) (lf 1302663) (lf 1302663)) (node (lf 9076653869361316282518) (lf 7084387492795500675124) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232520916) (lf 7305757404690416893960) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034793) (lf 9445777922907221852254) (lf 8658034793) (lf 8658034793))) (node (node (lf 1946378253) (lf 16107765912) (lf 1946378253) (lf 1946378253)) (node (lf 7084401006900703232156) (lf 9298276029010826690656) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789603) (lf 891816085010481164) (lf 15369789603) (lf 15369789603)) (lf 115457101795695841518534718)) (node (node (lf 99517413531813) (lf 9298023790048298139676) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399305) (lf 120954265763852) (lf 14027399305) (lf 14027399305)) (node (lf 136905372803301) (lf 891802890870800420) (lf 136905372803301) (lf 136905372803301)) (lf 3293453)) (node (node (lf 7315234829) (lf 1080981569588084776) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283858) (lf 999913478498795600) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372026984762366017742) (lf 9445624781828193304636) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (node (lf 12617883812) (lf 9371954888128416448552) (lf 12617883812) (lf 12617883812)) (node (lf 47834326425623) (lf 1044949470746050640) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372022478413690945710) (lf 8781587031169715273788) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113261375897734) (lf 3408255) (lf 113261375897734) (lf 113261375897734)) (node (lf 8120705081) (lf 1135017069340753972) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 8781496930589865377800) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360888) (lf 9445804952201567518828) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 237581) (lf 1117009266021957716) (lf 237581) (lf 237581)) (node (lf 9298023808193998979228) (lf 1117024664419237990) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 1062952873400696844) (lf 1876069) (lf 1876069)) (lf 141304358887615)) (node (node (lf 6641602578041397330052) (lf 1117002669220626460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876623) (lf 135804584968204) (lf 876623) (lf 876623)) (node (lf 9150666052579048063144) (lf 7305757420083579682852) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293461))) (node (node (node (lf 1335431) (lf 3244381) (lf 1335431) (lf 1335431)) (node (lf 4362461225) (lf 9297969755648862617644) (lf 4362461225) (lf 4362461225)) (node (lf 189124053827668) (lf 1153057309863182440) (lf 189124053827668) (lf 189124053827668)) (node (lf 2023669) (lf 8117504250012521594950) (lf 2023669) (lf 2023669))) (node (node (lf 1243022086335774724) (lf 1008892088639291420) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 94905178124558541550665754) (lf 1080981571198697536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 8707854069482969071624) (lf 140202699612375) (lf 140202699612375)) (lf 17114816731)) (node (node (lf 1302559) (lf 1135043455740772472) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 806234502379896840) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 999920069864292364) (lf 15906709733) (lf 15906709733)) (lf 70926889590849)) (node (node (lf 15503581351) (lf 1080990364875931676) (lf 15503581351) (lf 15503581351)) (node (lf 14966989007) (lf 1112503467505221658) (lf 14966989007) (lf 14966989007)) (node (lf 16040943843) (lf 8781587017975575740452) (lf 16040943843) (lf 16040943843)) (lf 3326241))) (node (node (node (lf 1122439) (lf 3228009) (lf 1122439) (lf 1122439)) (node (lf 1482805) (lf 1144024268058640428) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 6051225685288554807304) (lf 14967070875) (lf 14967070875)) (node (lf 8389599349) (lf 8781695123058330501190) (lf 8389599349) (lf 8389599349))) (node (node (lf 7895918115861830975622) (lf 1116985076766146600) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860077) (lf 131955758268502) (lf 68723570860077) (lf 68723570860077)) (node (lf 794719) (lf 891797393312530444) (lf 794719) (lf 794719)) (lf 141304224768237)) (node (node (lf 158333969612828) (lf 7084324429206577840156) (lf 158333969612828) (lf 158333969612828)) (node (lf 15369674953) (lf 1112516660436992008) (lf 15369674953) (lf 15369674953)) (node (lf 131407277777123) (lf 7674584209669826576410) (lf 131407277777123) (lf 131407277777123)) (lf 141304224686273)) (node (node (lf 128104447385737) (lf 8264916056523206393896) (lf 128104447385737) (lf 128104447385737)) (node (lf 15101206735) (lf 129754385449002) (lf 15101206735) (lf 15101206735)) (node (lf 139104396091565) (lf 936852081955274794) (lf 139104396091565) (lf 139104396091565)) (lf 3178801))) (node (node (node (lf 13490135177) (lf 3391859) (lf 13490135177) (lf 13490135177)) (node (lf 1515671) (lf 900825490267832366) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 8560027915313891016712) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9298276040562678857908) (lf 8781713142954398154832) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120407194837147) (lf 1116988375301029934) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021037) (lf 9371954913417183887446) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345490641) (lf 1071946878649925644) (lf 141302345490641) (lf 141302345490641)) (lf 9445872513900345131196)) (node (node (lf 55528894308389) (lf 9297969746852769595420) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575865450695) (lf 12012830732) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66527500738601) (lf 8191291202118238208026) (lf 66527500738601) (lf 66527500738601)) (lf 3383707)) (node (node (lf 3020251149) (lf 9371810772940340330536) (lf 3020251149) (lf 3020251149)) (node (lf 14698569875) (lf 999907980940656710) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090799) (lf 1062970465587003434) (lf 132507192090799) (lf 132507192090799)) (lf 3178813)))) (node (node (node (node (lf 155655) (lf 3260753) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 1144046258022760488) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 1062963869255565392) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363561) (lf 8707854098070271393852) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 188435) (lf 1008900880973791243) (lf 188435) (lf 188435)) (node (lf 16711622837) (lf 9298023806540972556346) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451415) (lf 8191246156226359771144) (lf 69825364451415) (lf 69825364451415)) (lf 2056315)) (node (node (lf 6241361933) (lf 131955757875286) (lf 6241361933) (lf 6241361933)) (node (lf 8523341883) (lf 9372081032898448162936) (lf 8523341883) (lf 8523341883)) (node (lf 64328745951333) (lf 990900775847247884) (lf 64328745951333) (lf 64328745951333)) (lf 9445881521099734106334)) (node (node (lf 8412526040113556504708) (lf 1080981568782778396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794255) (lf 135805256138764) (lf 1794255) (lf 1794255)) (node (lf 9150666052578913616040) (lf 8707709969688055742500) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162395))) (node (node (node (lf 872488965) (lf 3162463) (lf 872488965) (lf 872488965)) (node (lf 167130062766124) (lf 8265006130714777223212) (lf 167130062766124) (lf 167130062766124)) (node (lf 8255152219) (lf 693629111150673928) (lf 8255152219) (lf 8255152219)) (node (lf 2007219) (lf 8781587036667273412678) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645553131524) (lf 109961767223326) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1126004373065261234) (lf 9298167925027583557696) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265145767599913156766) (lf 8707863076682223829000) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9372081034554964132026)) (node (node (lf 6375858207) (lf 9371657643955939688476) (lf 6375858207) (lf 6375858207)) (node (lf 8657575997) (lf 891811141637423112) (lf 8657575997) (lf 8657575997)) (node (lf 16443613413) (lf 1153042459476590604) (lf 16443613413) (lf 16443613413)) (lf 141304359002361)) (node (node (lf 7046766631) (lf 1144046257217454108) (lf 7046766631) (lf 7046766631)) (node (lf 16040714439) (lf 936847139790258212) (lf 16040714439) (lf 16040714439)) (node (lf 1639378441399517284) (lf 8781641061171104284708) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309861))) (node (node (node (lf 1237127) (lf 3195245) (lf 1237127) (lf 1237127)) (node (lf 103916265447589) (lf 1080987067414741036) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 8117261021547782684680) (lf 1810525) (lf 1810525)) (node (lf 8389566517) (lf 8191345275000580702288) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165338640520) (lf 109962706747436) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311925) (lf 1035953272043389028) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321745) (lf 1044919782924828684) (lf 6510321745) (lf 6510321745)) (lf 139105067049149)) (node (node (lf 158336117375006) (lf 8264916049926136627228) (lf 158336117375006) (lf 158336117375006)) (node (lf 14228717700) (lf 1112518859460280328) (lf 14228717700) (lf 14228717700)) (node (lf 128108608413863) (lf 7674692296060883664922) (lf 128108608413863) (lf 128108608413863)) (lf 141303956119745)) (node (node (lf 1044936279962468488) (lf 900815594260381736) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16174948553) (lf 936852081955274803) (lf 16174948553) (lf 16174948553)) (node (lf 1135039063399415980) (lf 936857579513495594) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3375413))) (node (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 1466519) (lf 1008916279371497518) (lf 1466519) (lf 1466519)) (node (lf 123709890977949) (lf 936823494652805128) (lf 123709890977949) (lf 123709890977949)) (node (lf 974951) (lf 8707863122861712195676) (lf 974951) (lf 974951))) (node (node (lf 981886983818403986) (lf 954868684320047168) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115557073053) (lf 1135039061855010902) (lf 106115557073053) (lf 106115557073053)) (node (lf 140752589668572) (lf 114354578341900) (lf 140752589668572) (lf 140752589668572)) (lf 9445872510601273245884)) (node (node (lf 88255274414894044026257412) (lf 9297996768450533867548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575865442438) (lf 108859637678092) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132506789404901) (lf 9445669799132769419290) (lf 132506789404901) (lf 132506789404901)) (lf 3260681)) (node (node (lf 59927477723179) (lf 131954818482216) (lf 59927477723179) (lf 59927477723179)) (node (lf 696403) (lf 1062958375723958342) (lf 696403) (lf 696403)) (node (lf 140203907735727) (lf 1071986461069115434) (lf 140203907735727) (lf 140203907735727)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3227987) (lf 286739) (lf 286739)) (node (lf 7449468967) (lf 7084333445201925619756) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553853078) (lf 1153057308252569680) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507057856721) (lf 8707863105269526151228) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5570256915) (lf 131956428505155) (lf 5570256915) (lf 5570256915)) (node (lf 12416524441) (lf 1008916280579457088) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186910) (lf 8117504215927661133832) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 8389615675)) (node (node (lf 6241624093) (lf 131956428963936) (lf 6241624093) (lf 6241624093)) (node (lf 12953575599) (lf 74770213339144) (lf 12953575599) (lf 12953575599)) (node (lf 13134604255219359170596) (lf 1071965570347876364) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 2105473)) (node (node (lf 6912598055) (lf 8486511165991677591580) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 135805524606988) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 8191246171619522560036) (lf 8255283307) (lf 8255283307)) (lf 3293467))) (node (node (node (lf 2483134469) (lf 3293535) (lf 2483134469) (lf 2483134469)) (node (lf 434227) (lf 9150449846254446313516) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 891787497707765768) (lf 6376087579) (lf 6376087579)) (node (lf 2023603) (lf 8707854103567829532742) (lf 2023603) (lf 2023603))) (node (node (lf 10671562903) (lf 131951999778846) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026805) (lf 1117024661869101120) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 8781695088973470040072) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 68727732019293)) (node (node (lf 14966579355) (lf 8264898035527627112476) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744829) (lf 990890333439754248) (lf 141300197744829) (lf 141300197744829)) (node (lf 9003074085041039229092) (lf 1153043558988234764) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304358969585)) (node (node (lf 3825541129) (lf 7895981169550786134046) (lf 3825541129) (lf 3825541129)) (node (lf 1958095) (lf 1112516662316040228) (lf 1958095) (lf 1958095)) (node (lf 1639378441399468076) (lf 9445732855025110859812) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3457321))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 9150611975841031946284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057749) (lf 8781343808202534502408) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114389) (lf 9445723872015111913552) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437673631771) (lf 131952939302956) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810925) (lf 131956832010342) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321745) (lf 90162772344844) (lf 6510321745) (lf 6510321745)) (lf 141304224653533)) (node (node (lf 2885984291) (lf 9371720694350722990108) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1152996279987888136) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 7674737332057157451802) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9482770506747171569856)) (node (node (lf 58827831894059) (lf 9371729708147047514152) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107619411) (lf 999902483382517820) (lf 6107619411) (lf 6107619411)) (node (lf 61030076833839) (lf 1153030364848504874) (lf 61030076833839) (lf 61030076833839)) (lf 3522869))) (node (node (node (lf 1206988890263601156) (lf 3187075) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1368215) (lf 1135017068938100782) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 1062924286098227208) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023655) (lf 8781713149551467921500) (lf 2023655) (lf 2023655))) (node (node (lf 1946378253) (lf 116561655562324) (lf 1946378253) (lf 1946378253)) (node (lf 139100905971885) (lf 1117024664016584800) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 129749620178956) (lf 6913040483) (lf 6913040483)) (lf 115457138711704186634747998)) (node (node (lf 99517413499043) (lf 8486367050803601473564) (lf 99517413499043) (lf 99517413499043)) (node (lf 128107132035271) (lf 114357195898892) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 8781650062872800903194) (lf 132506789404873) (lf 132506789404873)) (lf 3195149)) (node (node (lf 7315234853) (lf 9150539916047970631720) (lf 7315234853) (lf 7315234853)) (node (lf 958549) (lf 990906279244038224) (lf 958549) (lf 958549)) (node (lf 140203773485231) (lf 8560181066288524214332) (lf 140203773485231) (lf 140203773485231)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 1106053) (lf 1106053)) (node (lf 16040583343) (lf 7084360466799689891884) (lf 16040583343) (lf 16040583343)) (node (lf 8120967253) (lf 1153043562411065438) (lf 8120967253) (lf 8120967253)) (node (lf 1153054011731837136) (lf 9445777904215524180028) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 945853788618670227) (lf 864776900563173404) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1531963) (lf 8486457142587358347328) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 8781587002582412951560) (lf 140202833862875) (lf 140202833862875)) (lf 16980599019)) (node (node (lf 14765236378) (lf 131956831617126) (lf 14765236378) (lf 14765236378)) (node (lf 12819325087) (lf 693629112828510216) (lf 12819325087) (lf 12819325087)) (node (lf 15906676963) (lf 1044949469739221004) (lf 15906676963) (lf 15906676963)) (lf 70927023808609)) (node (node (lf 15503532199) (lf 8486529180390187106332) (lf 15503532199) (lf 15503532199)) (node (lf 6375989319) (lf 135805658841100) (lf 6375989319) (lf 6375989319)) (node (lf 109412288176133265261609002) (lf 8117504231320823922724) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3211553))) (node (node (node (lf 1351813) (lf 3359079) (lf 1351813) (lf 1351813)) (node (lf 1482931) (lf 1008916279237279788) (lf 1482931) (lf 1482931)) (node (lf 16846135515) (lf 1044909887320064008) (lf 16846135515) (lf 16846135515)) (node (lf 1859795) (lf 8707863110767084290118) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 954855490180513832) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504365) (lf 9372062987713613070400) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329693) (lf 9445804897225986129928) (lf 70925010329693) (lf 70925010329693)) (lf 68727329366109)) (node (node (lf 4362330141) (lf 9150341751067296202780) (lf 4362330141) (lf 4362330141)) (node (lf 140750441922744) (lf 1112511162878771208) (lf 140750441922744) (lf 140750441922744)) (node (lf 108203214782563847118798886) (lf 1071986461069115404) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224751857)) (node (node (lf 92919941079177) (lf 131954818400286) (lf 92919941079177) (lf 92919941079177)) (node (lf 22549241934) (lf 114361222430762) (lf 22549241934) (lf 22549241934)) (node (lf 130307900350637) (lf 8781713118765142343716) (lf 130307900350637) (lf 130307900350637)) (lf 3309867))) (node (node (node (lf 1188972292462395396) (lf 3309935) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93696104730989123072213014) (lf 9298276000423524368428) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 7305649318299359805448) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549813) (lf 9445732879214366670928) (lf 16980549813) (lf 16980549813))) (node (node (lf 85232590957989897477251082) (lf 109962840965166) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557187741) (lf 1080987070099095636) (lf 106115557187741) (lf 106115557187741)) (node (lf 1056865) (lf 990882084149297164) (lf 1056865) (lf 1056865)) (lf 139104664527037)) (node (node (lf 11208532131) (lf 7084360458003596869660) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504384708614) (lf 90163376324620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 8707755000186771390490) (lf 1908841) (lf 1908841)) (lf 3162371)) (node (node (lf 90068884532266470469812234) (lf 7896071247040891846696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14698586323) (lf 1153024870713393212) (lf 14698586323) (lf 14698586323)) (node (lf 13503584176538449985582) (lf 1062963868517138474) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3522871))) (node (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (node (lf 4362543157) (lf 900822192135553076) (lf 4362543157) (lf 4362543157)) (node (lf 1008927827197329564) (lf 8117414143935113560072) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 113643749955258445950943288) (lf 8781713150650979549278) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 4093878299) (lf 136352864862328) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808194401697964) (lf 9372063005305799114848) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772475619) (lf 936852081955274764) (lf 15772475619) (lf 15772475619)) (lf 141304358985967)) (node (node (lf 125905692598437) (lf 954873082634993692) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012041) (lf 135804450734092) (lf 15638012041) (lf 15638012041)) (node (lf 132506789388457) (lf 936838887815594020) (lf 132506789388457) (lf 132506789388457)) (lf 3326221)) (node (node (lf 33538124849165) (lf 9150548923247225389096) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 999913474472263760) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017710) (lf 8117504244514963456060) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 15839109284) (lf 1080989266169593896) (lf 15839109284) (lf 15839109284)) (node (lf 52232641372183) (lf 1112516665268830288) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192107241) (lf 9445669817824467091516) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1712265) (lf 3441023) (lf 1712265) (lf 1712265)) (node (lf 12953526453) (lf 1080981570393391156) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 9445579717244617195528) (lf 69825498701911) (lf 69825498701911)) (lf 1153058410315284664)) (node (node (lf 499741) (lf 1135023664531472468) (lf 499741) (lf 499741)) (node (lf 4362592287) (lf 1135043461646352504) (lf 4362592287) (lf 4362592287)) (node (lf 59930430972003) (lf 1071960072789655564) (lf 59930430972003) (lf 59930430972003)) (lf 141304358756543)) (node (node (lf 8412526040113757855906) (lf 1135017067730141212) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 647179) (lf 127550328561676) (lf 647179) (lf 647179)) (node (lf 8855486620552901755048) (lf 7674692301558441803812) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3326229))) (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 4362444841) (lf 7084387488397454164012) (lf 4362444841) (lf 4362444841)) (node (lf 1794139) (lf 1071986465699643500) (lf 1794139) (lf 1794139)) (node (lf 2056437) (lf 8191291226307494019142) (lf 2056437) (lf 2056437))) (node (node (lf 1243039678521819140) (lf 1035913686403563548) (lf 1243039678521819140) (lf 1243039678521819140)) (node (lf 105016045559963) (lf 8486511185782886891584) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245099679) (lf 8781641045777941495816) (lf 122610245099679) (lf 122610245099679)) (lf 17114816699)) (node (node (lf 2080595991) (lf 1144050654995529848) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 98415417835528) (lf 1581121) (lf 1581121)) (node (lf 130307766132901) (lf 1044956066809085964) (lf 130307766132901) (lf 130307766132901)) (lf 70926889394241)) (node (node (lf 15503515783) (lf 9150620974244193681436) (lf 15503515783) (lf 15503515783)) (node (lf 16040730831) (lf 98417296883748) (lf 16040730831) (lf 16040730831)) (node (lf 16846282987) (lf 9445669804630327558180) (lf 16846282987) (lf 16846282987)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 3825639461) (lf 8265105209906579554348) (lf 3825639461) (lf 3825639461)) (node (lf 14698569883) (lf 693629112224530440) (lf 14698569883) (lf 14698569883)) (node (lf 8121131061) (lf 9445777909713082318918) (lf 8121131061) (lf 8121131061))) (node (node (lf 101165338640520) (lf 783720903363379244) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860061) (lf 131956429357152) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329681) (lf 936833390257324044) (lf 70925010329681) (lf 70925010329681)) (lf 141304224768221)) (node (node (lf 158336117096476) (lf 900814493943431196) (lf 158336117096476) (lf 158336117096476)) (node (lf 14295834757) (lf 1062924286098300936) (lf 14295834757) (lf 14295834757)) (node (lf 128108608643271) (lf 8560027925209495666714) (lf 128108608643271) (lf 128108608643271)) (lf 141304224555201)) (node (node (lf 828755251310133384) (lf 8412490009113151242280) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174948559) (lf 130853897093162) (lf 16174948559) (lf 16174948559)) (node (lf 139104127590573) (lf 999902477677985834) (lf 139104127590573) (lf 139104127590573)) (lf 3211569))) (node (node (node (lf 13490266249) (lf 3424627) (lf 13490266249) (lf 13490266249)) (node (lf 2023609) (lf 8265006131814288850990) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441811996) (lf 8781388844198808289288) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023543) (lf 9445795929609149972560) (lf 2023543) (lf 2023543))) (node (node (lf 837756402579759250) (lf 864790094702706740) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021021) (lf 1080989269256601686) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474257) (lf 1153011673150554124) (lf 141302345474257) (lf 141302345474257)) (lf 9445872513900345000124)) (node (node (lf 88253503491431971867082756) (lf 7084387479601361141788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 963883583378350214) (lf 16576233484) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1621353597059760168) (lf 8560226083593100328986) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3178761)) (node (node (lf 7315234859) (lf 963880282695057448) (lf 7315234859) (lf 7315234859)) (node (lf 981902380739747986) (lf 1112511167039520838) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140203907735783) (lf 1071977664975962154) (lf 140203907735783) (lf 140203907735783)) (lf 3277117)))) (node (node (node (node (lf 286727) (lf 3293521) (lf 286727) (lf 286727)) (node (lf 3154468903) (lf 9298275998224501112872) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951430) (lf 1112518864292118608) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507192074449) (lf 8781641074365243818044) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 221203) (lf 131952938418187) (lf 221203) (lf 221203)) (node (lf 12953526441) (lf 131954818629690) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 8707754990291166740488) (lf 69825364418591) (lf 69825364418591)) (lf 8523849851)) (node (node (lf 6241624093) (lf 1117010365533585494) (lf 6241624093) (lf 6241624093)) (node (lf 8523341871) (lf 16576307212) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 999907975236206604) (lf 59930430971941) (lf 59930430971941)) (lf 9445881521099734106302)) (node (node (lf 8412526040113757855876) (lf 9298122869240100470812) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925327) (lf 129749620252684) (lf 1925327) (lf 1925327)) (node (lf 1925227) (lf 9445579732637779984420) (lf 1925227) (lf 1925227)) (lf 3195163))) (node (node (node (lf 73733) (lf 3211615) (lf 73733) (lf 73733)) (node (lf 167130062766120) (lf 8412580083304722071596) (lf 167130062766120) (lf 167130062766120)) (node (lf 6241869851) (lf 738665108095467528) (lf 6241869851) (lf 6241869851)) (node (lf 2056439) (lf 9445669823322025230406) (lf 2056439) (lf 2056439))) (node (node (lf 1243039680132513796) (lf 954849992622374942) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 1126003273486450842) (lf 9371954901322555981888) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194654) (lf 8781650052977196253192) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2072701)) (node (node (lf 10551960982613777399830) (lf 900812294920142876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8657575997) (lf 1112497968739041288) (lf 8657575997) (lf 8657575997)) (node (lf 134706081079461) (lf 1044957166320730124) (lf 134706081079461) (lf 134706081079461)) (lf 141304359002353)) (node (node (lf 2751766537) (lf 9298275991627431346204) (lf 2751766537) (lf 2751766537)) (node (lf 1695943) (lf 936838890433151012) (lf 1695943) (lf 1695943)) (node (lf 1639370194860933164) (lf 8560289139485441769508) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3326245))) (node (node (node (lf 1368199) (lf 3260781) (lf 1368199) (lf 1368199)) (node (lf 134702591025317) (lf 9150593961442522431532) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057755) (lf 8191047997842755108872) (lf 68725987057755) (lf 68725987057755)) (node (lf 7852564533) (lf 8560280156475442823248) (lf 7852564533) (lf 7852564533))) (node (node (lf 101165338640520) (lf 954857689203769388) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221912093) (lf 131956697792612) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838173) (lf 1062934181702746124) (lf 8657838173) (lf 8657838173)) (lf 141304224719085)) (node (node (lf 158336117375004) (lf 1080958479038251036) (lf 158336117375004) (lf 158336117375004)) (node (lf 15302459524) (lf 1071931485487259656) (lf 15302459524) (lf 15302459524)) (node (lf 131407143526599) (lf 8117414153830718210074) (lf 131407143526599) (lf 131407143526599)) (lf 141303419248833)) (node (node (lf 1044936279962452104) (lf 8264925063722461151272) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16175079633) (lf 936852088599216188) (lf 16175079633) (lf 16175079633)) (node (lf 1135037413930598572) (lf 990900775847247914) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3391797))) (node (node (node (lf 221195) (lf 3375481) (lf 221195) (lf 221195)) (node (lf 1564839) (lf 1026930677881012270) (lf 1564839) (lf 1564839)) (node (lf 139103053766869) (lf 990866690986557448) (lf 139103053766869) (lf 139103053766869)) (node (lf 974935) (lf 8781650099156684619868) (lf 974935) (lf 974935))) (node (node (lf 981886983952621714) (lf 963875883574804544) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139101174472877) (lf 1144046261109768278) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564942032) (lf 120952453414924) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 2089087)) (node (node (lf 88255274414894044227608580) (lf 900825489059872796) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027399367) (lf 135802974158860) (lf 14027399367) (lf 14027399367)) (node (lf 136904835916005) (lf 8560280126788628873242) (lf 136904835916005) (lf 136904835916005)) (lf 3293449)) (node (node (lf 59926403964941) (lf 1117002670025932840) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820755) (lf 1112518863621029958) (lf 6241820755) (lf 6241820755)) (node (lf 132507191861423) (lf 7674737350748855124028) (lf 132507191861423) (lf 132507191861423)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3277139) (lf 548883) (lf 548883)) (node (lf 7449600047) (lf 900815594528817196) (lf 7449600047) (lf 7449600047)) (node (lf 6510272597) (lf 1044956071842349148) (lf 6510272597) (lf 6510272597)) (node (lf 141303419347153) (lf 8781650081564498575420) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403111059) (lf 711654513232298012) (lf 10403111059) (lf 10403111059)) (node (lf 16711622825) (lf 131954818678848) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 8191291192222633558024) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8523833435)) (node (node (lf 51131384569869) (lf 1117015863091724384) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575583) (lf 98415417589768) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132963) (lf 1153030364848504844) (lf 130307766132963) (lf 130307766132963)) (lf 70927023841401)) (node (node (lf 11342766243) (lf 1080987066340999196) (lf 11342766243) (lf 11342766243)) (node (lf 5436465223) (lf 130849266098188) (lf 5436465223) (lf 5436465223)) (node (lf 7315742763) (lf 8560181053094384680996) (lf 7315742763) (lf 7315742763)) (lf 3326235))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (node (lf 483379) (lf 9298023798844391161900) (lf 483379) (lf 483379)) (node (lf 104576584825608357357961242) (lf 936823494652559368) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056419) (lf 8781641079862801956934) (lf 2056419) (lf 2056419))) (node (node (lf 10268893319) (lf 1116979579208007710) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026797) (lf 1135039060378615872) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 9445777875628221857800) (lf 1843297) (lf 1843297)) (lf 70926889492573)) (node (node (lf 14966579351) (lf 8412471988117571960860) (lf 14966579351) (lf 14966579351)) (node (lf 106115624304824) (lf 999873890375589896) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 1062977062656868364) (lf 1892455) (lf 1892455)) (lf 141304358904033)) (node (node (lf 7046897705) (lf 8264916051025648255006) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 103366105989162) (lf 1712209) (lf 1712209)) (node (lf 132507057873125) (lf 8707908128071660404772) (lf 132507057873125) (lf 132507057873125)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (node (lf 1098981675520925874) (lf 1117024660526923820) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332555767837) (lf 9445426594857286320136) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114357) (lf 8560289163674697580624) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738724379) (lf 1116987275789402156) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810909) (lf 1117019164847833190) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838173) (lf 846766893925957644) (lf 8657838173) (lf 8657838173)) (lf 141304224653501)) (node (node (lf 6644080675) (lf 8264925057125391384604) (lf 6644080675) (lf 6644080675)) (node (lf 12027736550504854511682) (lf 1153019920025387016) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076843046387410583718) (lf 8117459189826991996954) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9482770506746634698944)) (node (node (lf 90067113590792198824411146) (lf 9371783751342576058408) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107586579) (lf 1112511166368432188) (lf 6107586579) (lf 6107586579)) (node (lf 13503584176538450182222) (lf 990906273405468714) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3359031))) (node (node (node (lf 1206988891270258698) (lf 3219847) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 2023591) (lf 1144024268192858158) (lf 2023591) (lf 2023591)) (node (lf 139103322218653) (lf 1071931485487185928) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023639) (lf 9445795936206219739228) (lf 2023639) (lf 2023639))) (node (node (lf 4093878299) (lf 117661167190102) (lf 4093878299) (lf 4093878299)) (node (lf 139100905971869) (lf 1135039062526099552) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 130849266024460) (lf 15504023779) (lf 15504023779)) (lf 115457138711704186634747966)) (node (node (lf 125905692565667) (lf 1080969474154692636) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147913) (lf 135803645329420) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 9445732849527552720922) (lf 132506789404841) (lf 132506789404841)) (lf 3244301)) (node (node (lf 4094009357) (lf 9298113868637915480104) (lf 4094009357) (lf 4094009357)) (node (lf 14832804051) (lf 1112510068198965328) (lf 14832804051) (lf 14832804051)) (node (lf 140203773452463) (lf 8707755018878469062716) (lf 140203773452463) (lf 140203773452463)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 130854635823270) (lf 900818893063749676) (lf 130854635823270) (lf 130854635823270)) (node (lf 1549304248956272724) (lf 1153057309192093790) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153054011731804368) (lf 8781713131959281877052) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3557007379) (lf 109961633005596) (lf 3557007379) (lf 3557007379)) (node (lf 33539064422427) (lf 1080980471687053376) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202833862871) (lf 9445669789237164769288) (lf 140202833862871) (lf 140202833862871)) (lf 16980599003)) (node (node (lf 120958896808090) (lf 136355549216888) (lf 120958896808090) (lf 120958896808090)) (node (lf 17114325179) (lf 806229004821676040) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681061) (lf 1062963868517138444) (lf 130307497681061) (lf 130307497681061)) (lf 70927023808577)) (node (node (lf 11745419427) (lf 1080989265364287516) (lf 11745419427) (lf 11745419427)) (node (lf 7449731143) (lf 140749501890572) (lf 7449731143) (lf 7449731143)) (node (lf 16040960235) (lf 8191291207615796346916) (lf 16040960235) (lf 16040960235)) (lf 3244321))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 1532083) (lf 1026930677746794540) (lf 1532083) (lf 1532083)) (node (lf 14832853147) (lf 1062924286097981448) (lf 14832853147) (lf 14832853147)) (node (lf 1859763) (lf 8781650087062056714310) (lf 1859763) (lf 1859763))) (node (node (lf 10671546503) (lf 963862689435271208) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504349) (lf 9372081002112122585152) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338141) (lf 738675003700232204) (lf 6510338141) (lf 6510338141)) (lf 68726792364093)) (node (node (lf 6509813789) (lf 9297915703657241051164) (lf 6509813789) (lf 6509813789)) (node (lf 140750441906360) (lf 1044909887320383496) (lf 140750441906360) (lf 140750441906360)) (node (lf 108203214755541699262988326) (lf 1153051255569743884) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304224751841)) (node (node (lf 128104447402149) (lf 7084324435803647606824) (lf 128104447402149) (lf 128104447402149)) (node (lf 184724396580942) (lf 135803645329450) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127639725) (lf 9445795905419894161444) (lf 139104127639725) (lf 139104127639725)) (lf 3326251))) (node (node (node (lf 1188972292462395396) (lf 3342703) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1515699) (lf 9372062976718496792620) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 7674584199774221926408) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547861) (lf 8707908152260916215888) (lf 16443547861) (lf 16443547861))) (node (node (lf 85232590957988797898440714) (lf 954858788715397166) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399665309) (lf 9298185950421209350228) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657838161) (lf 999889283538255884) (lf 8657838161) (lf 8657838161)) (lf 139104664395965)) (node (node (lf 15235063971) (lf 900818891990007836) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 98417296834572) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 8781541976481743814682) (lf 66527500755045) (lf 66527500755045)) (lf 3195139)) (node (node (lf 1417261) (lf 8265006128515753967656) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1153057306910392380) (lf 14295916691) (lf 14295916691)) (node (lf 13503584176538181550126) (lf 1071971067906097194) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3359035))) (node (node (node (lf 1433759) (lf 3539325) (lf 1433759) (lf 1433759)) (node (lf 3825639465) (lf 9297996781644673400884) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520860) (lf 8191201120230085984264) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141303956283577) (lf 9445795937305731367006) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6241361947) (lf 963886878691082324) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808194401697948) (lf 9372081019704308629600) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 990895278289027084) (lf 15504007331) (lf 15504007331)) (lf 141304358985951)) (node (node (lf 125905424130181) (lf 1008916278163537948) (lf 125905424130181) (lf 125905424130181)) (node (lf 1044949476249747592) (lf 122052099334156) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899561) (lf 990882084149346340) (lf 136904835899561) (lf 136904835899561)) (lf 3195157)) (node (node (lf 59926403915789) (lf 1080987067146305576) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839151175) (lf 1112511167710609488) (lf 5839151175) (lf 5839151175)) (node (lf 8855513644349823500462) (lf 8191291220809935880252) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p30406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc3ce81449f0f216c3f34f758fd61df27b5c1251f0d3da61c38f749abb0a7c6e84d4b9ed204947be83991aba37cc6fb81351a960e142d8884b10ea1e340798f0b870e0e0c7854d5d9aba0e647b5832b109a21dc3ce8f69024a3e6a3d0c85b0f4135767b481351ab93e5e3e3822c8f6f1edc43a87c49abb0cac7b481251efa3574784c10b01ee33126aec387070a3c246628f471ab93c261c383851e1216c468980771f2e1dd2784c3870706212c78488750f1a037414f8cea9f3f21dc4114f9d853e373a7cdc10702893e661db80889f2f21dc3ce8f8789b6052a7b4c39b1efa3da41cc8395070a3e1c6f98dfb1bee37e42d88f7f109e37c442d88270706135408484629f2b01342094841908221cc4434f938cee104a7c3cf7d1f0d3e464048f8f89b60f0a7c6c84f1d72118a7c5c29f03b53e2621c84b09f0f0edc1ca832b1eee21dc3e3822d041a3e160428f83808a02227bbc385109a16c47bb4f7f88721c0c7bf4f8188723dfe27184b09efb3dcc6fb81e71b853dce0fc81e31ba53dc632d86e49ed30e147b485b1109a21dc4048f789ebf00b47af4f699bee0cb41ca8f71073238f438a83b70676137c7b98e3508723da2080cdf7072a344c7bb88770f8e08b4118820d03560214011801d004a0114647802d035e01d46cc877b106e1fa47bd80f1022e040471a86ed1ab93dee16d8245041206127bcc4d907853dde68983870eea3dd27b8cdf7070e3dc442888371a261dec7bac10b00ed3dce6fb81150706118c413885b101a0f0a7b8c4b7070a16c46fb83871a26042c7b7c0771edb1df43f5881107853dae1c28e3d1be607e42d84f6989622aa42f1861c9ecf1dd442683850b62323c6898f65805a01d27b1c3c304623d8679d880e9ebf0e147a54f5d8cee19cc25a4f5b8cee19cc2554f5983ee07ec70f4f5784d618fc2aa4f55848a062a7a9c02d00b93c3607a8f0d1e691e4e42d87929ea31c0c25846d3807601aa364c6c90da6190a7a7c04b06e60da27a6c1b11d8d3c26425885110ea20dc3c6877b1e113d2e7a080749e931afc10081171e8f16c474b80769e8b3cb44144f43848609040144f419d2e16c2762c02d03723b1279fc54906e20da279ec75b0bda1d5279dc8370f953ce6408882b07760e0c22f4f379e6e3ce426084cd1ce13ce679b8e550972397279bc4c309b2133c7264f3580da00cc08280729e6700ec1a74f3189aa0f0a797c03300f23a5c2d74f2d906e2142795c03d06a112ce14a80ce895f12cc1c684ae9e530e3c1c884ac8bc717ac2f183929e4f02f42084edf8ce60c7c76f47118ce61c42792c23d0516095a155c23f05553c8e0aa8e949e4301d478fc77510ee1da402d4805900a0e2a78ec3bb1e371df43f5881085570c7415546878ce21a1a78cc05d110321b43b5468b8ce21a2a437c86f11013c5e43b884c9d4f19c47534f1586321ce419e4f13816a032a152c23705493c4644188809e1f09c419e4f0d8ee621d43c68f0b811e036a784c073000a036a783c0db1d321dca782c0c11e070f6c2094f01905a21d440347d190e61f423efc8830fbd3bfe0ce85569dfb145c3214edd8ce23b7277dc6590b821b8a77cc3230bfd3bb632c8eec8fab197412c47638ec61f5277bc23d05d60a1c32e825690df220c43747b590c21ed277ac23f0d4e0ac2779cd8b03ee338212dc23d04b53bc634d86e49ddf08f414382569ddb17043724eeb8ce60c6438747cf8f9e21c2774c1471dcf1dd4772c8770f393b8e32e86e69adf35bc07a8d2690c719c432b828d0d091d963b288630c453b8627b85568f9f21f43e74edf8d4e1c423ebc7650fae097241ec88310793b7632886849db7198412c4255847a095212cc23d04b13b6634d870e9daf235c20e88ce835305740d4478390b61e0a376c43f01d1094e11e82528dd31bb431386e89dab19dc05c83db08213b4e3388653121d3b4631b853493eb19c476849e38cb61baa4eec67113e9276e33a81a109fe155219fc9e313ba10644ed40d18c4e18e41fd40c981a20994064433b867e098419d4ed1852e19543444b07956a2c1c38d8b08908f28b438f8a508ec31d844234ecf85261a2a3e0c7c110e61f6a766c671052e1a2a493c92704e21c4a4fec70309ca18041c884aa924f19cc20886390e19073e0ce85588397072c13181ce921f0a5c3444905924e24144878417122d27e614c868a93eb0a6434449f193e227f4500841713e927c64f889f9083227ca4f8c41b083a27c2493c9271216106448049278836107447f4909924e244c20c89089d97069427b85549d93194c3414ec7806a07cc762c0751d8708ac760c77510ee1f1a75fc07103b13af643a87b69d771de475cc85b104d3ade2cf8eb7004205842ab85310bf60d4c2e486a50cb60f743214eb78342067c2ff4eb58ec21ef2759c59f07251eb641b87ac9d6311043214eaf8c16167c2e547b990ee1ee2756c44507253a5601a8e9500eb01b403a4eab80820172754c59904260762753c6510d0d3a9614b81c69d470a540e44ea185220cf274fc8750fdd3a762cb85ae9d371edc43a87729d3321d43c64e9790a220dc3bd4e9582d61ddc3d5c86d0f553a4e28785ae9d230ec43014e8f8cea067413d417f876a02120b9c17302fe00a2746c29101953a2e14880ce9d1306942ad4b05960a15845054e87833a155229ec4f50a79) (ReplayFast.packedGroup 6 0x8b41068f850d6304940a245418e061ac2080c54117de37dc08086ff1be233ec1c3838303f6043403b877d0fd620ac6c284b71efb0fcc22f4d85870a04341c380770ef620dc42885af0efa1fac41586b71bf614141ca83831ff237d42878d85007a0d4c1f484d108bd1bfe5f785410dfe139c6fd833b06663dce1e783cb152d1bfe5f78cfb02021abc6fb85410dfe37cc7be8f731bf60cec19984cb15520f3454a4f73872a021c63d802d00ea1dd443b87691ff23f0c6fa4f6f82523d1e26281468dff138421c847f01e20e1c1c28cfb03f601dc3bd8775106e21dc428879d0b5e1bfc6fd8e4b866613740a746ff89c210e423d847f072a3fe41fc83f71bea046c28781351b0a00f437f4df99f3e20225e5c3e906a52856426887710111ac63ab875105260cdc09c821d09620e44300454197de37bc2a08f7d0d6121063ab8f470c011bee106822c8d6333ec6f8838709aa04347b7454197de37bc1cc8df308720e6c6fc8f7d179637dc08083951c96138c6fd833b0d620ccc7dd86210aba0e4c2f185e50bc208246e18a15146228e410782110a82210437d4e4b97de37bc1cc8df3073637e47be81010d5e38d46fd8def06760ccc26f8209145938d61ca8d4b9efe04dc7e74bef82022fbc6a58e351f8a0e1c7b98fc71c96045c35f8e4909ca3f4c1958ff09c973f1c7b98fc5070e38e42728e4b1c613ece3b4877f90ee1dfa3b5c86d0ed63e5271ac10117de352c7f98fc71c6a045c7e28e49072a3fe47218fc71ee60e1c03b877b1e763eca7fcc3791fb13ece7b9832b046206e40438fb29fef04d408f4ff382022fbc7e286bf1c723f1c6a58f73072a0e141958f690ef620dc42887cb0b5e08c42828ff30c3238cc0dc8fb31feb0dec7994ff387a2021c1bc8c8b037238ca7f5ce8b05223566138833680c30cac0dc802f00c208c43b5886d0f912fbe7b98bef070e35646898e4b1c793f867f5847a9e130fe41fb8fc89ab33dcc5f78d4b02020e1c35c8d5909ce345c7208e4b8656042c7f84d598202352c5f78f730d720cac6ac82091c96184419d8e41098a28b2725c0871abf032446a4d598d5e1ae419583871c963f8421f8f091abe0e846ac8d0e9abf0e1c1c18d151c7e357c0948f0c9fc30e1c1c2847f01e23f8430c8ff30742343c71d80771e5e1dec282850f106e36543e5803d04620d3c0dc837b19193fce1c38d151c7e3fc603b84c51fdb1de43d0814e9fc30e541c383d1010e0de40648fe11fe20e846878e3b191a01dc0dc8fec9fe338fc7f7c4c512293fb63bb888100c13fae1fc8fe987ee3f42782c6771e091bfe7ae84ad082602f437f4fe78eae1d4414983369fcb183c1e84fe3895619dc06084128dff3d7425684b108261bfc13680c30c860e4c28080289fc300cc0178c348f0321b43c04fdb8332087a7e1c1b91f2b00bc0304bef9ee604043578d4b09c210e423d847f01e20e541c38fdb1a260cac03b877b106e1f2c116820d1f862fbc21c84e1095a02141ed8f949fb704043578d4b09c210e423f8fc302021ae47b98d4b09c21abc21c847f01e211ec1ca8387070a12b4258832b010e3f6c68b8c9300ee1dec41b88510f9616bc11682310a0a08340d581af010a3dac6cd4fdb872a10e47ae8f7f0e0f1c1c7ed4fdf810a3f7601180ef055b08fc1564fdb87b6104c13a804d043e02127ecc61907a13f5e3c68fd590ea1e6a7e9ce310d7e38f23d2c7eb0f493f467e483929f9f10e4271870308f63f362558fcb8cee3c0a7e4c5a70b4a190a7cec78d10ea1e6c0a24d57872617940424d4b8202352c6ab8f9c9f8b1ae435d8e349f3b38ac35f8e249aaf04046a58fc71ee60e541c383830656042c7b4877b0ee61dd441b887510ee1f2c3c6879d045a08347e28f85024a04d46ae84d51aae3e7406e4fc79a261afc6864d5d8656052a6accd5900ee1dcc43a878d070e0e0c0478d5d01bd3dae00e8025041206226a5cf731ed63f146a58d0a9f8b3dcc1cc8d4b1a1d3dae7b981010d5e10e47b58e2b1a161ae47b4832b1c5e1dec271883708fe1f2c116820d072a3ee604480451f8602127b5cfb901120cac7b98d131ed21dec41b87cb045a08343ba88770f3a041c1ca80451ed53ee608086b907363dcc3578395011201147dc84391a2e34542718f7f1f8611fa7dcc32b020e0e547dc4fc3826a046a6a5c10b1a953f0619d8fb7841225126a5c089008a0e541c38fb71a16389c03b832b0ef61dd441b88770f961e74116820d010a04946a54fb7808a0e541c383991f6e343a7dfc39b073238fa7dbc32b1f6e01da7dec5ed1f7708245194fb99ed23ede3bd8775106e21dc3e5879d045a08347b5cf6b01093bc621c8f7f1de212c27dac70b09613ece1c38385186a323c7a48c8a9f6318447d7c7030c013eb63088fab8412253a7d4c65b0c851a8635082ac9f4b21dc7d24fa7853e0b62725ce410742392a7d2c84d0b613e6e14883369f1712f42314f7b870e0e147c54f7787e611927b3c02f00b53d1e10683270459352e262814a8203352c0808df719f637bc0fd8f5f010e31ea080c1071a963dcc7a3832b020204940438f9b1ecd3d1e1c383851c563d1c68541019ee60e541c28f7710ee1f1c1168231041a021400e8025008a04040d58f73070e213c428885b106e1f9c3bd8077186a06bc7bd8cd8820316c40804fa387d211927d0c7751f37)) (q (ReplayFast.packedGroup 6 0x1826bcc33705261d443578fbc9ae7049419581f9026a047c7d6833b0dd225ec35c86bf1a5a36146b94061865607e41ca80871a96139419d86e9065607e47dd87070c1e1ae435f8e7300c232a26a5c7e7067628bc222811f12ee28c61e6896e945f2f4425847ef8726169c10486e5145a28e4328871d14691e366bc809509c210e419581f9012604041ca8385026a0d7419d8fbb0c1e0e0435785b110a220dc3bd87e5041228b41c985e30b4e178451c86e51dda28c43288a2f146a1c742af8d3a870310e45e6435d826a04942708439072a0e1c1c2838307021c0c6a5861109561abc1fe85b1010e01fc42588511d2221d441b85370f1a1fbc3bd835d0fca003402080db185935e604a84e108720cac0fc8093072a3dfc258833b17a3178c7dd4a9989ca1f9e38186110962111408f8faa8e0f082451b409382020e7c38380930fcd219655b83c915311f9e09288651a7a04d43f34865824a04d40fc838510ca1afc2d8884b10a221d441b878d0ef61f947858cd090cb34ac6c28d708127040404a80930e0d2136131821e8127138421c8125073e04d40498d3d0fcf36146bc409383f20e7c1c28bcd0d5e16c4432884b109a213c5cd8cd110ea21dc42d832b0f1a1f1c3f38827012608c25e6c11b08fd25560dc8230904f0cac11647078e0e0254080839f070e021c4138e751a7a32e419581f700ee1dec3be88370fd61f2c415823103723a0c5e686bb12aa13947424bcd87063dda4aac39f072a1aec7fc8e84904f1c1c04a8101073e25540fc8385070616c4432884f1a56216c4138f7692ab07e41ca8087073e0e1c1c286bf1a56329c19580770ef620dc42887cb0b5e08b41188505041a06ac0d780851ed636b2383c39508723d7404a84e1095a04041cf8387010e1c1c69e8cb9065607dc03b877b106e1f2c3f4822d046208340d581b9035e02147418dbd003a009402689550d5e0b6c1228df092ab3c0c23d4707872a02540438101073e0e140fc87070b622134427887710b61f1c3f3886518820cac16d822d0462091410681ab037206bc0428d391ea23392432c3850b62214441b877b0fc91c1e1ca809508723d7427084b1095a04041cf86af0d7211ec43287071a8121961ca809509c210e425686af08f61ae40438f5d096204041cf88650e0e32f2432c395012a138421c84ad0d5e11ec35c81f9096204041cf8387070a01dc3bd883710a21f2c2d7850510ca0cac1168231041a06ac0d780851ed63702432c4391eba1c1a37ac3db0c8507667c685b0832306e4755409582020e5c0c88cfd020a04041cb819119fa380c0fd839f1c0a2f341ce8dff17a20e1c1c2838300ee1dec3b9883710ea21443c685b10b5e19240ec8125026a353406d80dd012a1a544328dfd023e1adc7038703041225544a786f50c1a2214700887d0a0e1ef2432c38503f60e1c03b877b106e21442d886af0eea21dc3ce8e351c0e0ccc0a247bd90ca188a0ecc3851c0633f40fd88510b5e14143de87cb072a0e1c7c2820d045608246e281ab03b205440aa8d87031200e40444f51803a00946f8c52b03151f0607b810f1ac51bfe106829d0c3b021416cc02301dd09fe6b6829f1bc1064616c8101073a0e5c1c383850322393468d8f491cb10646080839706560e5413f8101072e0b641c281f90322049409a861d0d7e16c4425885110ea20dc3c6877b1be1187668c8d851ac50646080839705b207e43e0832b0412064430e833b0dd228dc35c86bf1ca9187609189450e9e253a0c8c397073e18741ca8f85041208740fc87c106561bfc08f84451ea206423e0c10b021e346237fc945066e0a4444d461d870e0e147298f491a410b66080861d05b105263c68fd50291187625b8397072a0cac30e8d1f03ee042c37f8f688c3b0e5c1cf84b70f82138c1958439072a0e140fc861d024a04d47e286b90b6221344288877106e1e743bd8f691aba3ee607b8cc68c3b0cec7c281070c3a08245198fa18bca0e4a30ece690c3a1ae44bb8477156d1f061ce8397072a346c72c81fb02160cac7dc86ff8ef61dd441b88770f961e74116814b041a04947c242d982021bfc16c430b8bea0e4a16cc2d9073a0e5c1c28d1b1cba39640fd86b91e823ee216cc397072a10e4195819104ff347c0fb8f690ef620dc3e5822d041a3e1409281351b0a35a20c8c32b072e0e140fc8fa1024a04d47e286b90b62212c426884f10a221d443b885b106e1e343e387e70ef63da4118822d16ea331c07b809383220e7c1c3838305b20b6c11b827f0616036c14f80930f813f166918d851ad93e860fc832b073e0e5c1ca83851f0a12c41068fa10d723ef62d8884d10ee3e5a7d0c33b1f7a39a23f2c38700ed1bfe080839f073a0e5c1ca86ff1cb239947bf832b024a04d46b480f71a961abc785878d10ea37743f281e31f4d361607b832b03ee3e847b447c184ba1f0410c46ff870a07e437f85b110a220dc3bd81011b0a3ee61ce83971ed2346a6c2c10103f20e1437f85b110a220dc3bd8d85109621d43c68397072a0e1c1c18f7f024a04d47b48cc701ee037414f8cec9be33da466380f71e1536161cf83971ed234825f7c5050b5d1bfe08086af03f20e7c1ce8397072a2fbc68d832b02161bfc7b44bef872a10e423f8d4b1a420e541958f690ef620dc3e5822d041a3ee237fc77b0eea20dc43b87cb0f3a) (ReplayFast.packedGroup 6 0x1b403b407980da01e2350c23f0d4120ee1cb8fbe90070eb479f47ed87623dfa3f1c7ed0fc51f0e3f687c28fd721cc401425d90e609723dfc7eb0f7d1ebe3f587ae8f2f1fac3cb47878fd61e1a1ecc87707b11f6e43b87da803721dc00d47a990ee1ea22cec8610b391ef643e87bc906f21f443d482d90fa20ea3f0c87d0fc110de4418436903f20dc44447e9906e1fa23ffc85b0ffd02c642d80b09037216c40d47fd90da1ff23afc86d0ebd20664368844902f21b440c47f390da1fca3c5c8750f151d7643a875c902b21d442a481390ea20b2311c86b0c45200e4338622900321a4311459d9092167221bc81f086d0f6640983d88fff205c1ec47fd902a0f621c5c80107151fee3ff838a8fb71ff41c547d990060e2a3c5c7fb071509763ed825c8f131f6412e40b18f1602c23afc7890161006e3af801a8ebb1d7400d4eff8cea3bfa781c3e31e4d3b663398ed89dc319d477049f98ce227e2764c6711d913b3e3388ece921f19c44874ecb8cea3b2a0e7c675039d1c36339870c856308fc15842af847e0aba387c6730e1d1a2633886888d0b19c434246838ce21a0a389c6730e250276121809c84af08f412b45578cea155a744c6751d11156e33a855a8aa719d42a94e878cea3a1a2aac6750aa9156633a855882c309040b0440f8cee103a208c6770821105633b84149da718d47ab457f8afe3b4a419c85b10653bc603680fb011e3c1c03c4eed807a0fe4772c53306a53a461d68392945710f45154e8588020e2c1ac87fd10ee1fc242ec83710b93a0e28c85290c8539ce1bf834e9c3f3714707c06d0b2e07bc7974df18de61772024c047009209ea6dec5910bb91dc63f587708efb1df43f588110779361635f84629ae701047a9418f89a2053a0c3c18f0042061a6a7c3dd0895330e098827a945710ec3214823801e01623f3c10b1f711f7612e87ed0fb91e3e43b878e8e130a3c19b44139dca208a1c3c0c911390d76104818e8203169c1c9406180c20254080839d06ba0e1c70a80f1070234040438c7f1ebe03d408686af1aa2382421f847f09ce0f3c3f34387872a0d74078806102020e7c1c3870910a2111409a80e91eba008c04d8097082605fc1c985f5096921464288cc301f233fa428c0f5021a353a384cd07021a383a1c3c095010e0e541ae80f100c204041cf843909c211f423f865b0d5e0e1c3848ef0870307ec1c043879c3e341c6428f591ebd0d76030809502020d741c347ef8ed21dd643b8774870f0e7470a8d0103f60e1c0438077145631fa3f3cdf11c3105f60be81ca8e0f01047b3454183f61fba1aec35d00c2025408083951b0a150467f8d0507021f9c19d86e91a120ccc35b87068fcf13943f3454182020254030835d0a811fbe0f28dc88fcf3eb47fb87e68a83021c1c385410fde320a2a0c087070e07ec03b877510ee1da42a084e5079e35ca2a0c3951b0a0e1c0fd80770eea21dc3b483850ef620dc42885b10b5e1414043854107a218443078dbd0a1e382c62d8e35807a0d3a705c02d032136f670e86b71c15150635781fb010e0f342a08d7386763eec1998d73190d28be020805a86bb040404a8061070e021c1ae8c831a0a1fbe020802d1e3e01ca1aec0611b7a0d741c0c1e719d10d7604a80611b7a0e54080843909c236141ae8d09067638d41998a2f0bc604d43f7838086bb0e541ae8f7e9c6b34246f8c33b06663eea6dec0950202018427083951b0a0e1c1c281fb00ee1dec41b88510b621abc21c847f0726046c2d3813509623ed42fa8fde9b0b0e7c70f8d0703f61f943ba88770ed235cc0438c849ae701046c24d4b887211f25e8c6a50e21284e01681b900ea283e760823092ab283c501871d14251f2e1f980a68f1b098410f430b9d8208b2030c30b00c204041ce878d0216043c692478d8202018404a8bd103f204041ce839f00c20c2c04a89550656021c3e5833b1f76183c3c647cb83f204041ce839f00c20c2c04a89550c223eac18581228f1b1f2c41b877b10521f94692878d1a692a66382821d0c0125561c383851cde39f47a48d328617041c04a830b09ce0cec54c430b82020254030830b12aa2f460438bd092ab0494195839d073e36f40fc8d4b0c22183c195839d010e1f2c41b87a302891f2e0fc832b070a21443e585b10d7225526a5cd4b02663eec1048d729a973eec18b833704ca04ea185c101012a01841ce839f1b7a0cac0438bd103f20c2c6a54bd1873a34c465681f70fca28ae020802d1e3d0c2e04a810100c20e741cf8dbd023610fc1858611067607e4515430b83f20cac1ca8fbb067637c40bf830b17a137c601180ef07260c4c2d38fdc92ab32c44aa8e7a9b7b39f469981f906560e543f2877b0eea20dc43b87cb0ed21e74358822d041a021c0428caf007e3616016805a80c3041c0304d79821603dc0878cc88e1304dc6bc86e50e123f326bcc7031f992f460fc8385041a0c546bc41d9870a0e0c35f81d895330cac7b9478d87061aec049c4d708c501865e8806101260cac3c68095153204d408f8d4b9f5a3f0254cc39515320cec6a583cf1f752f46030878d012a024c0308bd11b0a0cec1958fbb14570cac10483cd1455361609c832b0f1a08243088fbb1ae70cdc14888d497a30254270843900c2024c1ca8f7f09620cec1958bd10f1b078c0fb8cf480c3024c04a878d1ae6))) (q (q (ReplayFast.packedGroup 6 0x37f425f842907e6117c4158f7521012b0e1da83b31bde02246a68e031c3e37bc6ff840100763814799834d209e14741fb8e010aa6103c5614e1f81120ecc6ff83b51c0a33f470f90570fe1353604483b51c0a0ecc6ff8cfd1b0e00d40ff859100f21dcc74f8e1f1e66141443547919a9a046c6f78791011200ec0478cfd1b0e00d41a683e9014e1e043bb90808f23023c67e8d87006a1e4481690991bf940b681690819e6a33f2816c08906fa00ec0478cfd1b0e00d40b18bcf17a61dcc3bb8e990f0241e40538dff07d210e41a98481072640b427c8fd58cb214d23c8c08f01120ecc1da8dff1c0a41e43c887f31c3f0df48268e009b0f33f4019906501123f541d790a11b0e33f408280332116387c84683f71e661dec7969080a1433f541b98088a13f0e843c5508b9faa33f46a680f500660ebc6c38f352116419284ec0f5086a04a4249882f10621e3c3f980db001a0d6284dc3e70c85426621783f309a2117c05390978f0e20aa6e2c3930b3e371284ac21b043a09ea6e2ce051b8a424e3b98e9f0ef63ad47839091801e19f27eacfd51b0d423e09b813904f5420667e8bcf17a63d4422490810725387e8188e0319fa3cac2828e1ea1130f8c7c9508787d23ed27eaccfd00663f54832ccfd1bfa043403987791d721e843bb878109a20fcc22f8147084e10bc09290651a993f5667e810501123bb46f7803919fa2f3c5e98fd51e660d34295852107d200cc7008a2b00e61dec3b987771e5a3a7c3c09081014e0e4c00683b51e0e38127eaccfd006637bc844808906fa38047768039179e2f4c846877b0ee61ddc3bc908b1e763a7c3c087a1087e0e4c03085311faa411a030ce03087e0e4c2c780891bde011467e9087010a08340fd806110d608ac282856106a60d6c1f4800d014d42360398cfca1171ddc3c087731d3235340448eed0072046c0479079014e37fc1f4843908fa12041a9839309c61a7429886e4a11302241be8e0119fa0ecc1da8dff1c0a100482587f10eea00cc0395087824a04d40a384c51bfd3aa67548a2e9ed728bc020839d08023daa842c43908f53aa63b487751d51102e20583e6a107049404250818b1e14c470185051b8a07bc2d75059805a4164517507f82f200a27eec1ff1fb941f615287e30c453f767ee8e02a0f7098409d5079825210d406d4f1f820a3c7a83bc5991d7d41d6026804f04f541ce01e8449088e3d441a94f07873e3c1a661c133198541c68238392a0cb33f46fe810d02464192837c08b014d41b6012818a9d37165c0f781dd1d3601da835c4b5095a41a638184f2a0cf1fbc517506581d2022c3e55063811e029a830c1f300f1417e04580eea0bb167c7d846a1863a1a8282dc1b31d5541663b490578eea3cd243ac3ad10e9415625e845c9d23167c74850538f061de2828c1f300e940d632b9034a09f1494799504d8802412a561c53b1585412e1cf853b06ad41263ba8074a08f168c822c5a10c85410e330825aa08310041ac503f8cf6130c571503d80da07942cc8f651eea201281dc52506960fdc1fc90399456190c2d18392a05f0ed4303859f0a4e40ba81bc5990fb540d61468686a067009c0c450318a6238d2810c1f3035e40846b9502f8a361b6a816c51d0a5a0d1451584810b760e4a815c4470c8540a63f780748db7172436d8a2b0725409e8108e0a9f530f747d45025808200b40898f1f9e3e01ca811c7ef00e540863f78f6480b7220402d501f8eea01e280ec5db10ae21643dc87f30cfa406e007835aa0331b542e4501786e614c47995015806a055403c8e9b0cf94046047875d2021017e0d7805ea0270a2433182569f531a7c7d450118ee601e2807c03d0a620d4a806c69f0c853bf62918efca01713dc2aa50098e5a1b9a803c20d04554016026827aa0071dac3bb500187b610427ffc59f0c0e172a7fec6631e493ed62148fb49ff73dd40394ff78eee22047554ff390661fd27f8c52d0b9e196c1a94fdf8cb61b9a7eecbcf17a6168c2d08dc503d2361c01e8eed0a62190c7eac3f706a53f4e74f87669f9f0f7c04e4fcd800e3afa7e3c70309553f160478fc181fe036a05fc0bb017e00a27dfc6af0b653ef60d5822a9f771adc2da4fb982aa3afa7dac4b908bd3ec61d88eac9f5b0d347d5c65f0a693e3602580289eff1adc2d84f6b8ece3a7c1ac4f699d7e1efc4024f678df21fac443451b82be146a7afc7bd107d3d661d78051041a02127abc5b11ea70e242314f518a4214cc321456f8ca615bc27b85349e7f00540b54f0d9d3210bc78680da9e5f044c03b4f2787d2117a786c0170f153c2e04780de9e0f14ec1ad4ef186b6176c75bc85d0fed3aa6016807290d310d44344a9983f63d924fec1fb10f5249e1d683668a37146c2a28502910718844414889875e014404248838cf6295a43ec77510f700cc03a48778d4e0c7c15648758a920da2401c051100521ce1c68eb690db01bc786486b80da3cba434c0331de1219e1cb83bc870307e41c04861876227f242dc3b5153121561d88fb090930ec47da48458ce6249a0ebc07103ad077603881dc8a7b19b429e453f8cda14fa2a1c66d0a85076e03881da8cfb01c475446698cd219f237cc66b0df11bde33586f681bf01bc06f40dd80de03721abc34106ad0d6e1a0835a81b701bc06d424b846a092a1acc34106b101ce036807280ef) (ReplayFast.packedGroup 6 0x408e811805880bb434c02e51a780b6202a7e9c0411d563f4c7834ec39d8601da129c28904a546960288874a3473aec03b51a18a5e147c32145df875e203c403885d1026125c248812507fa02141b6820d0a6e177a8a8c4bb22a1467e01d8350a33b064c29fc4f50a7d466e1da80510a9e0da28ccc39b077d465e0f28074a32b06240c3815f04a2190a8c9c32b04613f062178fc0a323042c03c518f83ce165c1df8a150b5d46361be8f32a1ef0dbc1a5453da1ee14f28c5c04106b5462606586d2a077151c81d5187819223ea8c2c51d0a5a28ac23d4ea9821a3aa28c1c3db23030304208517f8a4e17428bec36f06993fee2318ffb105545ee04d83e6a2f3139430b83d0a26744cc03c5177839627028bac65b07f545ce26d915fa2be0f0a8b8c6d70ba1434621c84e321a145be086916da26601da8b5c03300e63c6c433516980c612ca8b3c13501dd25ae14f896a878313641e05165819224128b1c065019125864b58973056a25828b0c3cd1465239e473889c91db04140838d0491cf239c05188eca2bf434c7ca50b780a20ebc1b3506d81723e4a790c27104c2033a514c367078a0eac2784a27803a41b2512c02d1e41286e26d83ba804f009c0c5494380760d4a4a0c4731087196c37142d39f2642dc20842cf9ea20b2e01e835285870b3c16982c314f50afe16582b912820ad44a242b985960ae415f8a1c8597250c50d82cb144d1f0e3e18a37144a0ad451447c38f86289c1608a1c8f870aec1668a1a843308643e18842816f02dc0598028901b1e4c406515d8c1244428adc5171455456605e8028a2af0e441c686750ce6181247ec66304b122163478acd0d8620dc44248f791ee23e420d88fca2ab1d8c3114a9184be1a2216bc2d7057e2a428a9c4c122a30e641e0514f872218242e44e1f8c8e387a8a6c76310fd452e2b189a4a2931f7c43c514787220e34547c6750ce617ea4dec05306d10356547898301aa26f2024c04900d545164f68acf0aca2b628a1c3a70c220f428a0c383077d44fe1f99134a27b16441cd878aa27704941fe8498a27307ec2d85137820610bc06d513582264474899cebb08bd44c640483bca25f117c75c880d077d44b621483990fb542660389098a25703d40fd8076a25310042104f419e8201e27e2c42f1f89449e1f98fb4a24b0e74200909ca247165c0ee512183f601d288fc3bb10121dd488ec03321d1446e0208358a233064c2b081ba8bd317a488bc1a50aa9445622280ea8d3f00a47a1819f04f51a7634e869f0725444e10981daa1870ddc025887495af15fc4fa835095a300d428790c2959b1a3c37b49ef8bc61c3a4f4cacd13de27ac2af89e8959b2b442b2856315992b4656b856115a144462cf85cca21f1a6c388510d87460dd41a5834d0ada00741b4510b8c2a0f427c5c4291f15442621c83b1072539ce01e8e72a20f00d40ff8074a20b0e6c1de510383fe44062878e948ff70d043fd47f78a761fda87fc7e11e0d1fde2b387610fed1f8686688668f671f843d950fd8d5e11ea87dc84b0b6143e61c78f2909560c9438750f782b2065475f47d38b3e17223dac7b50fa543d621c90caa1e70e442e550f1872211f2877c4e31f8d415e82b8808a1db3dd479c50eb805a43a60868072a1cf00bc872c39709b628bc86983baa1c710fc0764fc787623f1a06bc7b90eea01b42cb81ef0fb601dc03a80d7000e0772822c5d10b961a748224f558a4a3ffa6c3cfb50852361a055cf55015543862d185a121bf0fe486ec3f70c85006e0aa801aa1b307ac86c50db89aa0eea86cc5970a1e16bc86787af8f5e214a3fdcf070b221fea86bc03120b6435643390d38ee22042791c1e91e453c7e0168f1ea1a31b5423d4e738a6239ca867c15502d543363f9880a9bf337e423350cb876612b2864c5af142a219a863c80f0779431601690c38b5e3a5c03a50c190ce3c6c03a50bf885e1f6a02dc02f00b542f61de887d90fa202285dc4fb09ee00a41b5836907563c0a85cc4e308fd42de1d58368a16b167c30050b3869a0d9c858c3f70821208e411816aa15f08340ed5083841a420a856c0311ed542ae2008492a06f0e7c81b50a989ee190a853c443088237ba852cf2d0fb1428e0cf8160a143165c3c547fb8fe61fea84cc5970fb5413e1be904ea11b0eb47e8508b8b2e079c75f50818b2e3afa832c0ed0d4203a2816c0151d7d3f7635b84d708cd387e14086689c0b09d410f4e0388fe11f432d869d0c851a9e0479078863f1a9c18f870e9c03206c3fa4dff87b60fea6fec449088e37be28e852d0c8537161fe87030969361e75c838a99fb00bc7b54bd39e2e1e425e7c1a109fe0582030ccfd1b0e00d48328cfd020a01841d78d87011201145e78bd300760dcc1b4834d1e6613dc1fc83f70a0a28ac321839303e6163c2d1886b1c05018667e810500c135362008a469587030420a47918b2216ba030ccfd1b0e00d4832808900762b0c3c88cfd1b0e00d40b18045179e2f4c21f908107261dec3bb8fdd0f5a1e040308f33069a141432f84f907d20fdc053864301160054354802902d603bc0b081ab0262098c065806a80c32b0c8408cfd1b0e1e4421f83931fba37bc044837d1c0201846e28e0280c302241be8e01158642043bc87a10eee1e043b98e9f0ef63cec67e8d870f2200ec01a85ab00c12b0e56183b31bfe)) (q (ReplayFast.packedGroup 6 0x49ce1f4841e86370c6c10f527199ea491e2cc9246a4df203c7c74f59824a3d62936c0651219357607b8d5ca4d704e410e8888a47b0ebc91e52699e5a3a728ebcf0300513a760f38e9ca233475c88c525f885e497a933c1e719d5104e0a7841308cd499610985dca4c71eb4411c8811045494692885b4a4c30054056525f81f2117a92ec21d027205fa92dc3330996052a92cc06f085e436c89e88068587436c1618806a4af025c0775255820e053a0d4c54b0351494e094843509254946118924f9e2e1f1a926c43f01d5492e7018392a493046407552478426176a922c3330461490e085814aa483011401c8f42a0ff060c83f5033803e40ca91fc42f0206118a16cc13505b205fa91ec6750cee01441b6523b885e10a4627523987360e6473752378cea0db283bc15520ed48d60868fb4a46717241c8847aa13f10a42cc909ea4630104783522f885e10a46b240dd886a04a406e522d848608fc076522b8efa01d2914c1250dde125a815c4492055489e4049150a44b13241cc8f1ca44719ec21242578cba095a910c3b30109487e126818684ab198412a51f98cee030413d51e58dae443a8c8c2eb030d42ee40a88069be30e846f8509d8d5e174281bc71923c918c631890ba9e1b0e7484e42c380de3c3215cc2c3057140561cb90da95a307fc5684f4980e240da77cc1e520291f3e0368f4885030a043e743d9805a46421a1c34307b11ffe1a187fe8ffb0d0c3fe48618c222182280c5011df147be14091f88d330c248f7430d861a1a628cec561233945e61d2917891fb0ecc09c832301090a2e14588fca43b02e47e5451b8b4a146a781c6771e05486e1c785cca4330ccc11652178dc2321a909c4290925483609280ee9df31aa42d44e879df217ea27bc4f70ae63a1a795c52b1e5548163bd887a9c0f0dcc7994d09872e462a643c43f0232120232ccd091c0e19640438c86a3971314200839d09253c6e86d8f1b1e5d34268d98d08a2bf136c0a35103a2a6203435350eda00601d2235c46b0725418e21484629fcb1d94711c8790d8538861d38fe48d4f03cc3534e1d89b606e48af4e1981e6418a6fdc031035e01726c7c6550d05180e7cf8f170c06117a3d5c213219e08ac3d587c88ff30fdc2348fd08cb338646fd91cb06de0e8c684802d0cb23884890877b0ec2014471183691c3a14dc3fc81b91b1e159c763c5051c69388e68491cb1c3237ec1b78e11234a363c71181af241a3b1a86ac5050f21386602086591c42342401691210fde1ddc3ba8e1d110220244338e071c22017c6c74e1186f22f762958e348fdf00b470587ef22411fe632c8e210366440a3b8c34108520e743c54659a1da19646fd877121aa01823b8cd0917ba386470887f90ee243b632c87071bf5384632c8dfb17bf01048204bdda1da384401686591bf610e41d284e122ee38745ee8d8f03663f4c7598e2297bb10e45ef8bdd0a623bb416583f720e145de1bc910aa1db19648128dfa80b7016c3bb503b86f214941a746599a1240ec708865900c2372e266911d02260fcc8764659a0760dbc8188d8f240a45dc9098dcb0cb2055401885d1222214142928e231c3a06cc86787a71d7a19f232cc3a30d3a1b9c7ef865921ed45de1b790311b1e45dc909c1e11b9545de902836f0c2a40c46c781af00ae45da906c2131b9548161b79031040940ee81d836f206248145ef8bdd241a0fe482383a3040a015c9098615039638740dc9215819222ea909c3d108e6173281dc3af240a48345ef8bdd242638741b88525069e007481d8368a42706e40308bdf17ba0fe482383931f2a434c21c91531c314816807920b1b1e387401881b31a123e543b48775240948461d78392a41f0e8c1c9520d8c7a0fdc21d900f1b1e482c70e81b3241a381c1d1836f22fa43dc00e8dcb06d23a441c98d091d0e16f40f489c0a41b0fdc8078d8f08763a447118dcb073634240f490bca4170dc4904c5250695481e01d83730699481603a81e91b95480e1f49134a4030f6c20751ff8852427a881d10302aa372a7fbcff700e9180e1c485ae8bfb180c1c785fc8f9f47e43e78e1ea0830e7482051fd8226044463e51fb8172032a2fcc5f50bf20e4a6bcc6950d8521466bc8850a3f3191c12551f78e820a4c75351f58ca21a0a8f9c64d0d8547c634a82a4a3df1c6c37cc68f0df147b617f91eb86360ac28f4c31b0c01479e32989dca3cb1a3c18487cd0ec63c4443f86f9097e1b0a8f1cebd1d32076c0eb8389002a037a34cc6990df147861748208a3bf0bcc10451dd805a407a8ecc65723b1476e04780aca3b30a343444f879f0e1de2777c6631ddd475e78887b0a3ab07bc03c436181860d847e54ec1845a3b0403c51d384623b0403b51d18caa27728e7c2ed067542ae21490aa850708ac141822ca39b055433e5051806a41428e5c0570111472640491048dbf1b7c32151c188720e948e051c78eee22047e151c589ae0ccc0a751c380a200a20e1c24d038606128e0c4e10961464e0f89192a37f0cac087818ea227166488951bda1a60f0a8ddc031145d0176020805ca37309d40e3405d80ba219a8d9c4db236546de0b080288bbf014440785df10ba0e242eb51b587e610828d9d057078527ae29d89eaa363205c40551af804a276c1b4505b8062416a8d6c5db10bf1efc42f51ab80960da28d4c4f70aa5) (ReplayFast.packedGroup 6 0x381a782c4391f8e3c143f644a382120414693449d894612741c9538f8a624e3601e8188a7171b548ae5389820601ca1f1c3e3017a02729c3c6550d0d34260f28f2e8fc31f8468440d78eea489c00480d6a70b01441d78368a7074414404922b0f724e06003867ca6ff0ec47d751c383ca2f0a120c2410486470a9bdc26b04be07349bd50c1965a00cc860537da6ee4d929bdc241047a14c40c55379811e006a9bbc6d704091ede33e82130f6e08aa5d3c1f303ca2e9a9bac03d03154dce0f3932ca6e32e440f28bc4a06f193481b824aa6df0ecc60cc43907252f0660c821317814db621c936b87623aca9b4d04f01113e0e7c1817ea6cf1df482853658a4a17223f5c3eb0fd54d8e1db9361a6a602229afc6d70b914d7601e820326ad4d6e0f881e1176d431e1cb9269218d017601781b900b904fe478813f113911961c4846482db00dc0b6535981e6457a9abc241047a14c40c6535580663ba40394f8d8482090c7c651a7872e01048d390daa6a7011441c535192f60b044b3534f8232475a972c47523ad48b63268d78a3af10fc91651b780a20ebc97283691e0615348db513d9d2e1e42161c051075e4b948d791d6802303e4161400b8016004489e4fbf8a0a3efc23d534d909620842d7845f0a0a0fa41a852f584024bd29a5c37117b94d267078dcca68f13f42aa53458c5618f41ed853506954bf697e847aa6871bb408c8060a6833aec233515b8efa01da291c52322b5073e0e791a913b6062299fc38d0901489e0f78074a25b44b4913533d826a021299dc0411449432e2228135219543f6776803d06a6141429085ad145643f294ac4d5223d417e36a9232933f267c5ef502988724a5224bc1290d4e10d424b4869825221a2419c29d024a417a37fc15524f21bfc89147f58fea20cc248405b80b60f6280dc445026a03a23fdc39f0ff50ee601883b890b3045435f846687eb13e42d443b9945e07fc81441ed872e0ee44058817100e3a7c1a0880921323c5c2cb8071225a10cc218840106ae1084211853907ea157c33d85af0b5a07b47f247f38b220e7c2ed885710b21ee43f9901b21014ce68239306a66f106c2b447978f2e1a9a997c1131e5e4ad69978778907300ec7a14499873e1bcc261840109311e5e9298797107146b64cf904c9e0f003478350778b3246b483b5225a44a3cd24cfc7f32569258e4cf893b02ca258a99ac6390dc94c962879324a667100457040b9817210520b6c24902d9286e82b8a1a942b28543c8533183d6433a418c56710332064405469f905e20c43c787f30d3e036a997ceb9224d4cb65b38b6504f5125e3c7882f092d2956149890494a70e6c1cc8d32938f294c4e3856314a944962629124a6573b6c17e53298dc24b7a993c7bd048e1e22992c1ff263d4c8e0828e0ea6431b6496f531f8b2221aa36fc6cd0dbd4c2e9858060a63b211c527531b821a03d4626531995b22b542b189eca62f044407d8c48a62b1364911531385ba03ba50fc9c102ca287a988c24912bd4c3e1cb83ba8d3f003482041a38d3e068c13d530d8ca21b9a985c4df0cb1037e1c1838501be00540ee5309872212026a5c4e11a954c1e37085ce941b1bcc50653058532032a981c3190c01162e33a86710b1545ae082916a830b08f41208184a6034b74343858c836706cc86752ff89fa0e4a963c23d258d4bf636c811aa5f7046437641a9809e06a297cd05722094bde21380eea5eb1ae494b47d58faa0bea979c04b06d54bc65a28b4104f54bbe214845ca5db08f411f82faa5d70e2422e52e98ce219cc3ac40cd84c60332973c4e722854b960288366a5c7043404952e181ea04a492d40938d6e024a47cc8fb079e23e2335c66b0cda175a96fc43f023211fa96ec4e71fb142162709084a5b706bc8019050a5b30e8492952d7898a273a96ac417028d02ae00a81510155418e25f9062853f0a7c8f142d9888a0b62969c1130d6e3d02968c1b91fa5330e6618888a59f057c01452cd8aca267a965c43f01dd41e607a9078a593093414d52c187364b02963c28704f515de2bb861a9cfb0e6473e4d8383e607946c152c581fe029a961c29d0d5e0bfa2c2c5ed0bee1612960c5910bb5484e1fe812524254afe2cc8c74a19b454c8669040a57b28541dc52bb83f21afc2da4f69842616640aa8f68a14301c485052b98a76159a95bd2a118614ad64059152a56728542da51ff8b2247fa7ebc6bf0825037607b80dd1fae35727cec1291f3a1a9a958c107014d4abe2c8839f0f154ab62c8839f0fb54aae1959254a55310a484c52a78d520aba06ec29f01b94a0e1069282a1731b6485c52a582be140a951c60d09e54a862cb81e70b61427e038909ea53f0cac949529d8356062a85cc43921714a6e03f85fca53307e435f92978b2216c294ac4e308f53d5e0fc86bf021e3d5a949c21303c608b2948c42923954a3e179818a9c0b09c4702528d84c61e32945c2cd05014a2604b8028829b0ccc26f814ca50f08f4120818aa50b163c2d8528383c23ee2940c53b248d49fe1de8f619ec208aa93ec27504c6032a938cd370a7649c23afc329025a05320e0c1c1037a09ea107c20f04221e22203c08d0086101c3af527b8a0a3a724e7c40124a5088e1138223139d02d605a827a904f07e44134d5d8252357293cc59703d63ee293bc80f10ba49c293ad24719a9)))) (q (q (q (ReplayFast.packedGroup 6 0x3c409280c1082242cc01e8d890d4212dc0a3879d0eea4e5c0f48dc68d430f6c87b83a307a211ec88685c12689025e21f83a3072600ec0258da121660d9c3548097018203ba27ec43f07460e4c5eb8bd50d4236a427e80ec9b5310fc5ea8bd70d420e8c1c986a9055a4a9c27ec05101363c0c1b684fd0796380a350c43f1b521a840764da9874636a4011809b08220d9a350c3a31b5242dc21f90011e06120435086ec9b53014c04b836701821bb26d0c36f069e45f432f84f921b9365e1b289bd2001360e0fd8d829b1714ec2c8839f0bb5351e947818899c30c8c3874c658e3236d25dac1f303f636aa320c6411f252c2e5838b0b12471c7c4914b0b8e2e2ada491c7251615246638b871d15592116136864108210a7e14f8ce0872b447408992b4853f2ed4632802d2122368414f8daf072a3dac2628d9706de42dc1fe8f03108a36dc89087730ef2204c3d092531a8e04144918f47029e36a4092832b0dda04646c54845a122368414f8daf1de6351c5da8c65005a3dac6cb836f216e13141d480c912320f444918da9087e139c7488dbb108a36e2491c429227d211638a86f3108a248a48cd0911b420a7c6d786170c1636ec4228db90de60f3c48c4d818be606949a34bb5a122021c6d0486d9c0e0dcc025863110d91df68208ff323950f060829354853f33841ca83c11b421df414f89fd1b6d0f061e0939a97671dd44fe43c1853e36dc0fd8f650eee2204016903d07820a7c6db81fb1eca1ddc440802d27461de43d087810ef621747968395216e4e142048537176636e42c887910a0a43dc2ed820d11120fa409a8e191a8d2ece14f8db7176a2ecc2a7882b1b76418c19984dd1b52053c21c84e1221203c470143c1853e36dc0fd8f650eea20241ca83bd1b410a7e1e08d47053e36a421792b127421ddc440877b1d6a0e5407c808718ca338401693a32732182c6dc8f6f1b014e8e1b7903d945e365a7b7c1e5207a006433e429f88724ac41d283c11a8e2ed45d9839321c23dbc14f5399a5620e949d087790f4245e41e88dbb09c20ccc9cc52b19b4242469d0877510120e541de46fb8002042400687ca8783360409a844527421de43d0877b1d6a0ecc37d83c11b524ac46d0808719c2128c63281e5238a36ec27284b10e063c7c8488db8a5630f046d493a10eea20241ca90da87834e843ba8809072a4ca427084e31b420f046dd46fb9b160cac08383b3026a11149d087790f421bec0a784b70962445643b812322291bee6c58d8103c60cac09a93a10ef21e843bb87810ef63cec9588c650df64882958c10707661114017814f096e12c443b80ef0046022c47e905d07264ac42d183e921a21c3a9d0cf3519c14e7e87083928617084c0f28d0906660c2a02ac01d00aa402c1a7539d8caa1a22971c135096142a6220844307220ec4381860922ba172c2fd86cf21513c267849108a47f135486d88091f3e3c5c7ab506383f63cbc3bd87791e5a3ae47bf838925c520ae2729142872b418c1ca8daf073236841b783951b5e0e646d09063247e33844158db7010e319401691210ef21e844448125074236e4082925b028e36ec9c8c4b7228548fe67083951b5e0e846dc83991b4220ac6db820d03f648fc0438c651eca1dec79d92191b764b9c9978da8a47f0e546d783991b420dbc8314395a0c620ac1ca8da1073636e491f8da9273a31949c88ce0a73b21b41b9919aa723368426a8f6d21d548fe83183951b420e6c6dc8d81221216944158db703ce21b46328f8f10121dd47b28ce09f573f843fcc3f90ff121b67038fab240d0e5691f8da910da418c4158db7072a0e140438ce118ca43ac0fd836f0ef60f4479684e51efe36ea91fc86d20c60e5491f486d870633844368da920cf134489f486d99c2418c1e6839500a20da41c18439072613f42f48889024a04d44368d46a0c7365c1cb8da1105636dc0438ce118ca00b48339120905720ac6cb839d072e0e7c6d78da11b7233840438c65204a4db46d4482b905636bc1cc8da1074236e43058e910b3e2ed45d9808719c231947798d47087e111c2248da9021a43ac3bc8eb920c61abc50ccdef0b9120ae5da8bb319c220ac50c8da9273a36841cd8db91d22110c220939101114e7608680870c2e31946dd90eb031f0ccc3bc87a1031d28664158ce100a20e5421c936d072636e46c085a10b720e6c6d083cd09c2185c1b48dbb042607942f484dd143120ae1ca882b1b524db46dc839b1b4248fe2708f7b86de0f42415cce1021a20ac6dc839b1b42021c63290eb0ef21e841b791c522f236ea415cce1072a167c7488fb1247e351c444820d1b020794684877b1d6a3dec6c5939d0b921abc36b882b09ae36ea9cecbb51766429a91fc07f09521802415c103247e20ac7ba807703ca36029ccc18f1b513dbe37090849de71a9c9cc8e990f363dba14fcd8b19c24e64779832b273a1dcc3bb877911021e849cd802d145e05146cb81251112083414f8d80a73b0f649cdc08718c94e6607a8ce0a72f00b403c5221808a488227fc1a109fe155a7a9c0770ef61de47968eb91ea616ca7b4c1e11ed14e5632a8dfe8d0f0a4c329874d0d0d4a2e392928aa3f70a448fd47b584961ed40dd42bf8a623fd215cc2bf05724e544ad82b712b94e5616482bd12cd4a9e953831d0dd94e4e2d08502819b09d406653919bde) (ReplayFast.packedGroup 6 0x79c66a49a393e624d24d0c58d1d1e160a0e8c9d703a227524cec43f087602720dec1bd1409264e6b78993021a33324c9c0f91add03ee07f80fb1a59262666e81e119dd24e6089911d20a602ba49bd19703ca283a494c9a3131211544c946958d2a26ec6bc45638ac624a44d045638ac624dc2af89388ac7158c2b2899c93631d1c19d49858e461c644d8493d927a261256fc3c103c633d256dc43f08f5116e22d845708b22b7a22dcadb08b62bca4f9c9f308b6280a503c317027526ce38e89b2935b26ac38b89ac940b05740c447e78fce01824edd2f306ce0eb44ed49ed8ce219cc3a849a78a4e16324c8c9a9229624ea4c0c4af0912014a49ec92f0ac62602496c1232596046a495c717140924a64d385611279123e5038b051605122e4f6856115a9122649484891316123c4cd4489891612244c84929925624a4243892c833741fc12a41978336065a14ac29522d2018c8dc4e21805e0fcc9624e1b9d321e6c7a34e17872212d479485f5064613943874e15870644fa709c4e51ff1383635b8f8a942b28548824e0b9d0e443a704c6831d9219442e44e038f7242641098df98032422a0cbc197005113ee27d80289bef2b0c781840f07c203ba351c6a30e1937ce30583d09b1b3d4416786430cc60632580c3b51d6505be26a8df921b505a60b7800702d12a9e5538d8d18c12a9e0d881af1945273e262869f886a04a41ce869f139d189e3138ed0954713ec0b0492589422b0a488c63d0c6e112a0d9c03103651d363a684ec920f2494483841912212a765538a9d082e2a8a503cb01140e157c5044b018aca158c58043639e0600a41b180c3082937261378261038d1ebe99887af1d39371e85390709b7718042fd81a50aad36e60168f6a96173cfc0534b078a0a29fe50a919894f73f248844a5189c20e941e84a4b843a05fa523c3df07ba03b24ddd149054926de1af855904ea3f2a16ac23d051209ea162c2d5058a29ea4dac3a907a11ab61c6838f0d590b261648a47136e123c52842c9859226d424389ba859312242458a4a856f0adc16882c914fd248e5858b0712462ae26dbc51d207121b601d886c9b5f00ec1b9804b00d5354e6a98da1835e36360dc829e9aa732040d88c5a8a8307dc2a04b0b8dde2c2a48cc71f1231101e01e937a837f0b0491641a9837e06a2095c12b080d35461a08f489a0b07848e64c83807a4d5a05ec0bd2111302e9b18c0a8bbf0e842ef4c7fa50e46525edc3911c052f66351839287832f6464183c100c23414016854117b6384470d81b921d92f6e5ed85051a0a15045ec8c831b1a06bc63f8e949a0306bc01690511d2a1ddc0078f1897b734145ec8c8317b64b6c6c64bdb8a822f64641802d078201847088e351c360dbc0dc8ff71bed2f661e0808700c123b6268916c8a0313347be43c197b62f646a88da1190600ec0258d01240e0fa41fc83f709b6341447680331e6a0f043bb81250f0238640538d53011610fc0778029211a14049084d019a0234126d4c03b0a5607141a881871ffa1b4a6d0c4db0786354440588811f2a06bc0dc8d8d2696386a6c4c65f07f53546682916b1bed34066e58e0c98ff05546e44bd786824aba5eac1e518d5014e680905700a63e3c03048758a56381a40cc1b110ce143c40c92b880bf00c402f46a1835e45ca15fc591214a1e4204bc63d0a69014e68080971be60afc63f802d00a63aa47044097812e384c15f8c7f0d4206bc7088d888d43025c709837507461a8470b88750a9200746cb834c8d431a8470a80971c2638446c490510ef63cec79681f306ea1e441158505041a0d2c85b918311111a8604b8e131c2236241ba83a300a638249058d970a92385c0898ef91b8d025e15f8c7f005a025c70b8bd51c2a07ec89087ef0ef637cc796836f17ae00f471a834d0a0a0fa435085b497af385463f81b90aba014c7048d890396082c28789c91f76184432c4bd597aa025c70b860b0b3e0afc63f81b9005a40c4298836f0b9637cc0ef8ff697ab025c70b860b057e31fc0dc855d1b12072c82887771102382c6f9836f13d911961998658812f0afc63f802d25a237cc1b784651c2a40c46c480971e99119615f8c7f005a4b446f9836f03f616448908ad10ef63624796837ba1aa38d215fc2bf1c2a0dec23242bf80a638240868bd509a20dec01d82bf069a36241f4934120a111960fd8bd500a638240868f2f0ef61de47968eb908c916ce2c8913888cb3ccc01d8505069a16cc1f4846497ab0dec799850517aa384c708904f1b123854828877b24d2371a5eac37b00760d341f48f330a0a1a8470a82bf1b1207cc0d88e9502aa371a350c0531c1204340fd86b71e5e19643bd8f2d0b5e1e441c48e17272245b2314c63d0c520fea27ec3791c41014e68080531aa2046c01980f3010e31fc06484fd0f0638641f486a10eee22045178df306de227a350c079225607cc70a900f1b1113f607980330ef21db403c912b145e07cc70a8df31b1207fe1b7903080a7021c63f80531be6010478f8d00812f084c6e3405386de42dc04b801d00a642c48be40979e0610fc1d1839309fa0dbc68080f1012e03bc35481ff082209c415641ff97aa2f5c3548da1007a36241d183690b1e0f6c87b85050d4238540ff886a8d431aa42cf920b055a09bc9a3409789fa34045ea8bd706de10fc1d1809718fe)) (q (ReplayFast.packedGroup 6 0x381c025837300760e3421e8bb51f1a18c43214bc183f648aa5decec91b1e0d4a5dccf1d22411b7e01d837d231a0d3428c852907ee28ac36f847e976f28ac9254bb58cee19d41b244238cf6130c2114ba78c2a0e8c1ba83d09743072c45d4aff83e6340257ecafd15fe1c945574a619dda14ac28d835314bf28ac7f44a5d8dae184c2e8471794ba28dc38b8a3494bb1c7c38d8a5c9473298451c872514bd2e7e0d882309733429c9b54b918872138c782847a96d70a1c147818a966b10a435b905494d307845344b2b8d3a3dc2592c26f04c20732588c4a723012c162cf860b1c112c0e22280e895231644568437780960ddc0354a77a1c2406253ac3a5072529ce08c90e294e30e94220839294df0fdc6db4a0b9d9219ec5054a6b8c161802534c21320ed1fce29d82130fe5298e1da89d0942f217c33e4a118cb627ae1ee83fa89270e5c20084c1092527a605b80ca93a70df45ee49d188ea11c423c8fe093970de41a7483f83ca4e048cb47efa59e190a3bec3b10c123eba05ac3210169195e32682cd04950aae07182aa851b195c14682588187030c8ac468587b60b4a31fc42f227d18b61f488ec848708fc121844522cd17063578fa28aeb023c71043c988521df219cc62d152107462ab848e80eb01d419c936303a218545b981e517790ce603a833900ea09ac134825f04da4dcc5c841d183a201d48e18b8883a301d40ef83c903a2320c5d343c983a201d419cc1fb26e10746135826904be09b40e8932d1722079c03a41d196ca2814043855d067228143058b9904262d7c30b8b9f04be18b434282690c761c3c03a81df04d6087c11f823d039a2c5c0c381b90b8207444e8871713a50ce603a936307920ce40f08bbc87934d6c03a433984be0ce430b826900ea077c11f823d067a0bf42e0855d0672182c769825f04d6058c0e4862d0c2e1a14534433980ea0ce40f08bc4867307d403a4233875e014485b857506d901d69b080870c7e08cc19c936100ea185461186171856097c316868504d218ec3878ed304d62d440e681b90fde0f2433d89cb142228042e2871912a91fbe3f789e88c7f08cc9b080750c2a18fa19cc26904664d8403a86151da609ac12f826d010e0ce441f8be920b24bc241fc25f04d64d8403a8615010e07341e682690c2e0cf4316868504663b4c11f823d13d2170c2e082fd0f86087c5db8213142d1fbe2e189c0818f00b49684075818e01d45f68b9126c2021c82c8b4880eb031c5c88233184e4d84120802b0fde1864614833300ea1dec79d822d04262f123f7d361046618fe76983cd27090ce65c4826b04be021c1e68b17039a4e140dc89eb16d5031e9b082330c7609ac134825f04da087c5818087079e0f340638b99265a084c19c86190e1e0cf45cf8333243229ac53387c70e323e9219ccb1704d6097c0e6883f1711031e9b083cd04d208cc135821f010e2c0c12f8a63018e2d4459382130672186476981cd13e62d049c285af165a212c40a8d8a86732d5c19c9219269e1f1c58f87752255031e5319361079a09a4119826b043e021c31d863f0b520ea412f826d15321dcc3bc87a10fde186419e8a6f18560ccc06388ea94df09a4036826d0726109c21c843f17ae04ec4448be517e64b845d047ef95321dcc0368ed3270a1fbc5388be917ae109c1c94a63a6c20f341e7823304d6021c581825f14de1f3c8318a630c323b4c0e693851e5e1dec79685af0a0a27cc0868a730fdf2fc43f78c2294e729c45e18ef913b20a7a538c02d25a23b141098bb894c718ec31686e304be09a419e870f04d6087c11e8c2b1792084c0868ef914c529be9b08233010e2cd45e08a991d8a1dec60b8f3b0c32486460d4a6d86de4e12534c3cd13d129966c58bd310ad273689e8f64907f06e44e6433996922d5c31d862d04d2097c59583390dca20fa531ca6314ca29dc53a8a6d04fa40da50bca71142e29cc2e1855f14dd20fe19686b914d120b603381cc8a2b13d441f882d0a292c0e2cb8591178d2bce8c6808894273cec9224a0f8a0a381a502d36316e5280e5028e9c93ef493c11549f38a0a09ac134825f04da4bc42878b2513b300f49434233846627642d5860b0c124d8c6098c0326a627cc9b18a0316e527669b0823304be09ac9a981cd13b200f41ac8207079a27024ecd35313ee08cc1208a0f13b2165c5938bc316ca1fbc5dc4a0f879a0d3a4ecc23304d6097c9a981cd0c2214144ec8b41218a2e224ecc50504824d4c134825f079a0cf450781b914262e7c19989d894271fbc509833317e5283e58b85af140b214c7ba887a93ef08cc5c88c0b0c2230a44fb8b491842280e1998a1293ef021c60549f3a6c62cc43058b4886b33684135826904be09b497881b1164908ce303860f0c1a4d4c60585d3100608cc5b98be126762cc2119c55d04d609a412f823304da27cc5b58b11265a2c5c1a0839700821f8443385971012201c8648f170f72426474f853d09ea4a843498359107e19241ea87bc93e743047b287751012219c7bc8bf293af14b46e349bb894a2f424d1caf70e2e2be24c4c315067924fe4c481f303ca35fa49cc3190e2124c6082810901e63322319c63307f506f601c81bc925307d44dd445b8e9e188222cc0331271115e22d892888ab115c4d1845908aa24c222bc9f71406115c49f49d5976a34a40fa8cdc9377) (ReplayFast.packedGroup 6 0x33028c0cb97173641f467b4b83872e0d046729259197d2dfe5c18b7f20fa33c28b3ccd52552337a843d19f0212421a8a5cce519aa427c66f4801a292075c26a8397247e3c744008b1516323ce46185149815e0edc6939149187227541be914b09b645361038a3d254629028a5cd2b19ba33bc6828eb524dd45266fd8cdc83af02bc69b91491a7a452c6948ce31bf630fc1be84d5076e33d41038bf302aa45341da8d2909aa0e5c1db8445026a3e0c10690db147a202427987b90e06075c25a829d22b302f4077514d89d628f28a5cd2919c637ec61f8ccf17e603e41be8207023a251a8a4cd2919c613541e1914790121ee46828cf4a27b1e043e5416d806e07c40b64f39872e0d041df907d10111e1e26a83f31e721e1c002513981a218a42d483928cdf19b43378356a0fb1ee478b81f502aa165c74e92a124f2426489190bf0a16144c35a8211085641f27d3c0c9115108de11b81dc82db041c0b64f5f8762451c7ad4f27896247e4255453d872e0d0484c84310f723c5c0fa83970682463c9508597213214f428585130d263d7a350c2132115166e2cd87da856b0ec434e8878815f3e9c3508f99209e0a7c8278b8d072e436c40388131d3e203c79d88091f3e13542cf9363076e0ed45808427132634bc2758f130802124466683570dde112422385370c0a37bc20785fb041a33cc79989430c120ad40f0822d015e34ea4c9cb01084e413c5cc905d1286264c793510f8a5a27aa869c8110f4a49527d3c6a109aa3e9c827829f1a720f0c360c6c110113e9e35083971e3a37ec86d8c4110121ee48874f1da1ce30ba350cd2719ba413c3508c389d6300dc70c45458a8a4e4a232c32b08c921e61d88a8f1d620e4a400d01521a646ea07bc0f71f4d1b063dc8f1c8b3b3e7c07c842f217e118c3488765100221e42ce86c103c24912898cd0519dd443e6828c30a17f01bc85f510d9a0a31ba87cc6e10b9143ce3fc89428d5b0aa435650ef8b2e3a4a876c6750ce2162286ac69d08953eae78b83b521323a7495084270a0a1abc7d58352889f07d41cb83411a0a3da475a8ebd101e212c1df844f252d2c0e2229313160540760f182130b324072803c5370ac2401c2ff4d858c0e2c042918d84a19306842ab50c590ce143c9594f059e0a11f2860c3570abe107a166c50f03620b32859d099226142c629d81b114111fce0f387f29c17215c92346138c264062605ceed076a0d3c1a6852114bd1b6e2cf8b010c0e0ed49b686db0a4615142e490191c16302a852c6d9172141a683484b48e670c64399910ea1231c0c7785089a11e1ed283bc43b07ee45ea83ac43921dd361610290f297cb045c6c246db8b3e0ed45f286da859b16d40b482cd046141c62a28c0aa0cb06240c3815f0cc6190a144c66305113eb67d68f32827f04fc0a0813d11491bd632f86f495cb4e142a391b682db0924930816c95c70fa48cf40af95c61c7c57240a988ea11cc1824005815e001405450578412234a0d3c2ef041106860d081a70051415619181a2a07b4c647659144a06f2f445ec87109063143c4188866a013451477093189ffb10041ce84909d0b0d042148e849fef32d40d88c6686cb0dcc85b405587460dbc1b3805506c93fce1e6861a9f9b0b347d24f9185de0cda437c7751f2119a6085820100ed0a1632282850cd221bc34c4fbb85da048a6acc2651ab13ebe641811a975b4d8c5d64fa58c9a09f48a686c08f831f04030425784ce095a34dc69b0ca240227d1c26704e60cda7ceccb319021afc6514f8d982617ea7bec26504ea07327b8cf93018212c24edc39121f10b4602589da858b0b441624f13873a4b5a709c3a51c250a461488f129be70e9c6f941a9843606a2588c3e1162107b626081ec90e7451c43946ff83d61bfa7b4c0711ed13dbe01992d29b530df46d447cb82121f2a782c4e31e093d360798f9c8c9f0d04956458184de3d3215ac5811b1d064e2b08193056a193a144c28904b13d9618a93029e9b098c19e484d862a21344c4465784e60cf213ec27d0cad35e66bc828f1312181277ecefd0b913d26331825a83030ecc221810082eb05d40c080289e1f09947874e019c0210826c4c03b08823ccc6c4834c92db4d4415a82cd12d93cfe315933481ff10bc07f85009e530fcc26684209e3b34146794a6b8b3e0e9c5354f1983ca084c7624f1581e2214422390649993041c6644ef3874e3bc660d8ee10bf53b761ce918a9db311048d04ed188864682759c1f70cb1295e52b8a5b0e3a2932567c72d1dba098476c448b89162b3a754c8671b2a45446c94e8f872e10848d883ba89a73c5c7cf84d30d6e4bac7bf4dc7873e3bc26dbc4791fbd35e61478f149adf0c547cd4d0187ee11f41f3920712493326082810919fd011e0239288990711141d992e2985707bc7e69226985315c48d44c2786fa0dcc2ab4287850e0ba419b4c23887211fa4f7cbd913dd1ed683a80848c9f193c0b287b4984319d40d2827a983717ec0d28600982f14c42e54c1389fe00a2605c59f0c0e17ea601c32b0216474a5f9cbf31b0633d40f08ce297e7360c4944a3980760d3238bc71714712fc626992bd1f752fb62cf83b5151e28ac5804be58a462c025eec2030ba12f4e0a8929c9793080c99c4bc79eda4142392caf515ee1c945544bc583ca311a5e1cf1d20a10e3690383f707f2))) (q (q (ReplayFast.packedGroup 6 0x1654323867b1fca0ffc1f680910ff940560f28c58a01b18248b84fe9864a292a7eec2c10c9a3f927d4c1e118613ce689b8125095d3c1636287529bf7198c1fd4da980760df46d4405fa2d6017a6d4c3b5069a0d3c1fc851914bd2f060198bc096fb2df48068b0097e341046984ae3853a022c97b477d8b3e1df2269c80917e2134c2828ae280bf0d5402f4d8588823a0c8c64d51a6fa3d525c3c3b5170e302a3eec0c9113d100e20187dc984f10fc5804b8794c20dfa5c1c4e31e092c663858600962b49a463746038a1e1354433880903ea04243014a678342309a301c3f30c0529762d28502933f10e41d88f5b1e11264e0fa90ee901b14ec53440f78656078c07b47e18d4e20341e1401b806e006a2cec3eb0b3914ae563806713fd13d61d89090836b110c1c940d987664cf2057c22114cd02b602f80ad036a3e640578163072e0d0486d88091e2e13d469b80d919e513d61cb90db1016205c4048f9f015e2e3426a9363201e264c1f491291a5d02be295837d233e0fa402284510566058c80a88110f4a202c40b84d502121e1c8e280ae88a3413c1048da881b34264950845101b1113e2328972836b017c0568d27036a07142278d290a560df48cf83e919de079c7c7880b102e0534696860d0b1a19e426d8424829b20443d2880f1e760edc90c81eb0299113e8278d2683d704941068f82836b017c056936303d630e45bc8b7b072e0d0443387e11012201c78b87b91d3e446c26d90e522e60ffc2018007036a33bc8c790992542422c10784f50d2619243de41eb876a349c28d8b7d1a52167c303900f07263ea49b24193a516053a056c05f072e0d04056819309aa07ac8d3844f233220244038f9f133e427c679852b18620df4843499f807a34bc61d852b06fa07148cf83e90a7a33c2227c4d51a7234cc620852b08520df48cf83e9021244ba0f5c19309aa02b4227899f14ba10a40f583b726d20f0c4048d5119e929766978d31209e30ea4cfcd3d17063102227d1a7032507ae1e188091aa233ca0c9c05f015a349c6958d250992064c8cc8809007a14ac4cf8c3906fa07148cf83e90a7a33ba0c9cd290a621324693930f101e3cec42e8cef0b32084c94f8df119fe34b41018a5c815b0e5c1a081eb089e135458a8d3924b2333409a84a321ce30f4910820d19e64664407885d0b22176c79d88090f721dfc78b81e7231e380c35092a1222608b41158283000e0054228819301592c5602f83b70dbf14ac579444f83d6017c6938d2b007a14ac2278c3906fa07148cf83e919de472429ec77f0f721a84055c0070155113e43388090f72439400386a119dd07ae02f83b3072e0d049b181eb007a113c29e8d37171a34e461e85312062403c67990db00e216641098809101e42fc3ed8f3b10ba3334213929f0bba04d41c98d030dde019c2d18203096a0f6c832453d89aa058c295853d187e0df48cf83c307d2202440881091f3e1dfc3d291c5029e117c2338005085a3f3229ec3b726d1113e8d381eb9a4e34a482790e71871036626d8397077620247cf88591016205c0848fdd0f0e02be140842480bf0e5c9b180af00be136c22783bb1012036414f8dfb187a00ec5c6839706823eac67940d989b60e5c057805f089e0eec40388131d3e4d8c1da80d903d614f401d837d231a0d3428285190a52297c8c78b668a7b37ec26d83970776201c74f88090ba630ec58a8b1908020d5c29e8c3083d72d8c66f8bdf1e2630bc65f803b06fa463421f834d0a523fa206cc3b509b60e5c1dd88091e2e16ac9b184390726163c36f80d9231a14145f985ae81b337ec26d8397077620443d288090f720d04618815503d6426493c9123041a0a7416c80d918591b7e5b18f0921ce2e1c617444f889e34dc580936d087e34bc8818ccc889f4d8c1da8523172a338c6c28d31215a30fc01d837d231a0d342948a630ff21b7c2274d85972a3c246fd8b870d812e2e1038a4c8a470ed42cf860716022a3c29146c1a6da30fa291cd850a4643e202fc0af00be2e2c79c829f072e136c36083ba9e73017c0578b8b09b616ac1db8af30a0a2fcc53f4b8b872e136c1dd880b102e20243dc877f26c62e746728d391bf6310401d837d231a0d3428c852907d200dc51584211c3210046688d33026a0ecc37f8cf696ff4aac681405f96fe017c69e91471f1d2e1e01d837d0699017e02f8b831f1e20243dc8d05209e33ca5c1d04f1a71017e26d805f1f1e202440587b9110234148dd8c3080bf3104020805e96ff338c14f8f8f101622048278707185d2c1e0929358925314141a940d981b24d62446c4db07863eac40448018b3e406236dc59f0c0e1b6c1da8a8e8d0b2c1c8c6444f8782096c083931083af136c19590d30785037626480dc80bf46f402f40af872e075c8a484d5015e0a7c5c58b87247e3ce467940af90020df48a484d503ae02bc2278b8306fa13541cb83bf100e202491f8341076e24a4103868509d6452c5bf888d230210a4327468589aa0e5c1df880f10ba202491f804500ae0d041d98445026a48841068e05229a460453f92c11b7a141429b86ef233e1a1425a514d89aa0e5c1df880f1e760a0c115822d10ba20243dc8f1719ca335453f929725823544889819308a61e1a227c4d506fa113c5c1c3b712524532227cb8309aa0e5c1df8809247e0d048c09259089e) (ReplayFast.packedGroup 6 0x5bc1aa80ad072e0d041668d2909b60f0c40887a51016205c4048f1716f62de49558cef2132463c0f392a10d26141c286814d1fca0f4c1ea8420859b167c0b784db078620443d2804300720ed49b192ab19fe14c48078393040618a42e783dd1fe22df211bc59f0c1217ea0b7c23706aa02b41cb90db10121dfc0b783ff19ed05be1cb90db100e3a7c337880f10ba3cec4048f171f3e13540218163068201c4166816f25023d5c84c8597231e079c9508b97085608e42ce416f872e436c40887a51016205c404877f09aa010c0b1834100e20b341f98109262a053c0028fcd02dd08de1aa80ad072e436c40887a51016205c4048f9f09aa0edc11b84eb02120fcc1dd915f224e4c540a7816f0cf2049469a83270d5e3cf47c1423786aa02b41da839721b6202c40b88091f3e13541f9925f046e33042228135262a3a3c6e28cf8846f0e5c86d88091f3e13541a0804302c6166c78b8f57100e3a7c337880f1e761ee403882cd2132165c8c781e7254210ac11c82370b3b141c0db84530eca1f3412587868b37436c40887a51016205c404877f1f3e135408483f325564c540a780050a0205bc2168fa484731af428685ac846f08e411b41b7836e0cc4118443380e210cc2cd45698406403229cc609100112ee776803d06a64a9486e4493807a2c6c5c3448d89764bba20fc05d19e508d61fb900e845f10e49cf4027803e009a0dac5a3036904b60c68f7d05a9017e2cc9264808708d48b58f1d091a08d48b5804319c6219c4048b6316be0e5c1a0803b083e08d48b5812d19be123402f804319c6219c4058817101e3cec4048397076e13545f9822f197e04d47c18cd5041a431c1dd8565045508be6718341045d04b6246916b046a010c671886710122d8c5af8397068200ec096841f99ba3eac66a412d846a45ac0218ce310ce12140968808845f10bc84c8cd4825b0e5c1a09166808745ac11a848d008604b466f4043a2d608d4021936d19b904b6246916b046a010c66e84c90786201c4098b01087e3c4c65f404380be01741cb916b046a30bc86d880909aa12340218cdf07622d8c5af83410b3a417465f4043845e08d48b5856919ce017c8a8880b102e201c4098e9f085212ec5ae8b61072e06dc0d690cd080219ec249804306ae124420f812d0f1214e437883f107d61ef2117c23522d645444038e9f045e2f7c617422f846a45ac2b48ce722a220443d2880f1e7612340228333045e08340bf81250212496a2b4c48d0c1212ec242859f089a0edc1aa83b509d610045708393099b0f8420744c19186019c47d448d846a45ac02f839719ca14ec882880f10ba49d21f6cd3526da34b211ac05f21ae08d21ddc3f308490b36216859a846b017c1668397099a0eec4078f3b07da3e643b08809046a4d8c8b58341091a41741d881b10982083411581e119822d9c2ce44c1960241741d8859f24421df48ab84a90b3a181466985370cf615a2246cf9900be0b341cb84cd0776203c79d81b107da113411a916b076e13ac2608cf103c208c41998d350c1214aa1f6c3ed07663e641668397099a0eec40487b9046a4d8c8b58341091a2e742ce8cd1088a04d41c98cf72442163c941459d9f3e42fc92f858f07d20e4c8538942891b017c24682cc87db13041668397099a0eec40487b922d60fb469944c1859a0e5c26683bb10121dfc37d90cc859b0b341aa83b700be15741bf916b046a30e458d85ab26c6167458086c1087a10ec61d840f0982100456084691bde0d2a2cec2cd06aa0edc02f855d06fe45ac11a8c3916364d8c620853b235a30ec1d98439072616848708553069616dc56a42cd846a0b342cf83b522d6017c26d83c30726203c79d88090efe4d8c0d8859d0c06349449f822b04620834199877d1a59180e2cf9109087e10f421d8b85199637bc4a183e91d61167602f81b1059a167c1da916b09b60f0c40388130726109c74f880f1e760e5c1db848508023c4c2ce83570922049429b86ef1f0617ec1068609045608bc27881e1127e11949948cc0859b017c26d83c3101e1d8440487b90f5245ac1668603226234aa301c03b03624d8c3018b9d1a660ecc21c839319ee00dc87081e11252433a301c1b126c6341495c8505128633c41d9843907262d9c87042cd80be06c48b591ad059a078467b459d8982124c78083c287db34146784235846a0fb402f916b10ce20243d481b10b3a33d45f98155006e05aa2ced16b00be219c4078f3b03620e5c4038813099a180c69e919310123e7c5c98b8f076e0d04284851117e608ac1068f83024a4a446988135199e167492f460380be123643388090efe0ffe37d90fe87db08d4301805e8687219c4038e9f101e21741cb853b0b2243fc82585d7091a002a11ad16b00be08d4694916b00be08d461f87fd17e645ac02f8b9526c606c42ae83b706aa0b34698820722123c242d289431faa14d45c88653110634fa166c3970982433420083c3001e0004404880710161ea474f881702d60d5c282855f24e6250a11ac1b110ce143c0fa90c510622024407866d0a723c5c3d48f3b0ec20b342d781690ad60e242ca82350c8e19ec7f283ff07da02441a147fd80be45ac1cb87fd1a7a14ec5348cf48ffb017c0d8916b10ce206428781f5218a20c4404880f10162e5c5cd85391e2e1ea479d8761059a16bc0b4856b0712)) (q (ReplayFast.packedGroup 6 0x2412123d05d0e2204cc525802301cd06ce1da859f0c162a3c0438b0102d60d5421181b302463324102894e8367182c1aa859f1de61a940b581cb048e24c408e82b103662a9c06488988367182c1aa859f1de61a940b581cb0366171c498811d086a1c0c22583dd08c2368449783cb08a9118661d8c2d097e1a7a21acbd1173208f412f83bd867a0bfa123d05d1bfa2c5c67e8b808367444436b91e51732417411e823f04be047419e82fa82d714c40b3d00f14221722050c9110aad027e664894e8037167c1da800b1a3a34641c98427077a336c0b58c3719da416c3b38e9f0ede3cec3b487a91f3e010401b81b100162dd45b8859f068201c40aa81b30036059c2848511011a02440478247013e0284663905d1a360e748c59007045618241078d230f7a12f4359846082d710d40058d1d19b606c4102803b0b3e0ed41c98ced02aa05ac1a7894307ba0fec36e8655229e348c33d8d191a46133c2798065122d10d60058cdb1a3a06c4044859f076a0e4c01d8ff119da05540b589eb06a505ae01b859f076a0e4c5b98b770a0a2e640b58d1b0f4e3a646fe86a7198d0ef600583bd0406018468c81150b3e0ed41c9900f07ba0fa429883fb09a2196c195914f08261aec69144338e061394258443183c607c46be418584be09ac0e68184883f0ed42f69037064a3e121ffcb0103023b6216ac2d517e6002c1aa859f076a077c1ff860b1d5e2a3c8888ef30846107c0f881e119d22d945cc91e4883f2d7c66a8b9903c6479466b43ff99b6078467642d587fe077c16a841f1a5234dc01781910ece1db474f87a10082015c08491c51a7e18440648bf109a2139448a42d580ae002c0ef83b5007a2ddc68f8b7319da14c4807859f1fe20e4c0f185cf07ba018434e8c7f0c863df4592815f0a06154416a818c884709bc7708e8687ff002c0ef83ff010e30fc20fc5311d5d0ffe0ef83bd9a3e010e01e900f0b3e3fc402143978b3e080c60b434384063ffa0b7c53102dd0b360fb8bd48347068c3da422183ae382a0f6c781048a00120ebc7750f7220fa056c1e5270501760af8a5c80870fec1ee8b00801745ac02183b70dbe07b40eb9105101e3cec4048f17008600f4110835307d2002c679821303ce3ef429e400b815a010c01e805d03ae07b41aa83b70b56186c0449105101e202478b82211c6a201c74f885d0b220e5c29d8d8b068643fc3f9904b0bae083400583fd0dde109c678835307ee01141d99221095604d409b84e300ce02745de8c13091d08862c885050b5e3a74679876110ba362c11092b883db017402181ed13a6439c62041ed80ba075c7c7880b102e136c2d58043007a02b41db861b1a7207b471a835307d2108498a84011a8234cc2719163122907b602e81d70a0a431c67b41d780860e5c0eb81ed1f1e203c405885d110249c44e98707187d07b60eb83b70112413c0f68043015a08d42988eed26c60e5c16684c90786201c4088e9f0f4a41345c68bc916fd0b3682782350a623bb46978b850a762f24029901d19e107b6021900f015a4d8c1cb843907660e4c26d90e107862d9c5c6880f10ba4a020ebc0ad00863bb402e9363173a34f429882351792075c683416f8dc22f720a6c67b06662b647678a9680bb02b4021805d072e4d8c1de880b11020d541db89d30e0e124a02ec04326c602b40a6805d02de0e5c1a09363171a00f44468cf282df00f45ca8d37076a298202ec16f00ba0ed443388110f4a0b341c0839710ce201c74f866f10123c5c05680431dda00f41a081ed084e10fc85983fe83db4d8c1c9858f0b4a16bc282835314be2c3c5c281ed16cd0b360a683c11a621324955409b887e04641c985a51f92297c04d83e7158603a202ec16f076a01744338809008600f40569363072e0d0416683ff21663eac5c2843516b50ffe678910319810b360b783b500ba0e5c43388071d3e19bc4048f1700860acc056855d089a4d8c1db8341059a2c3c5c28b672166431c21992a10d5e10c4283850d25be3f9438a84f0859b0ed421f839302323bb401e839706823eac7e4841f01360b34618405d829a34c40a68b95015a010c7769363220601746678c3f087e04641c98fc901360b3668080e882df05bc0a680ad0412010c7769363076e0ffc08d82cd087241d427186771e1211f2166c86710221e940a683b70aba1884232833b059a0e0451943ff83020ec421c81350fda3d747c186e51e1229ec10e848101360ab449641d580ca247a0b7c86710221e949b180ad07da010c776816f007a44242d283b108720754282835314be2d6c5838f5c87db0ec421c907509c61b6433b8fe083ab219c40887a510123c5c0a682cd1d3a33040ea8cf8859b34fc66781d589be0ccc079814e82df0ec421c813502323d74376809b14f50536056814d26da010c056936302de13243f08b01087e33345ad902e82df2e148178d2e829b02b49b68397077a20243c7814d19e2309c3538cc0829b0e5c1de8043015a4db41a0814d160210f421d843f220605ba0e9c203260d05be1cb83bd1016205c056936300862d6c8d0853919a61004211414d80e2203c79d88090f1e201c2269363170a2c04213843d087610fc3c591a1199614e407983ed1e16074c0ea9218815b0d54056839702de136c0a68d2b0786203c42e928119dd05360b78355015a053470e8c38829b) (q (ReplayFast.packedGroup 6 0x6c6858d9103e61234613936d1aaa21a4713448d8036040c6858d91006a07cc71290e90ef61eb479d859f209e00ec7148dcd036249148678e2f0a0a18249af84928207154400d848d19b235ec0f2810326da36541cc90bc8207413c6bd81e50c06350c1da859f0726109c01d80451b26040c03b87790eea3ae44048ea9099e136c2ce8d9a8c070ed42cf8393084e00ec5d49363184e0b546c9860306a5123624685518d66191a246c48d003615449b183b50b3e2dbc662803b0726440c687936d0882275c686835309aa3e3c1f488091f3e497a246c59f1f620ed42cf866f184e0ed400d859f091a413c9b18beb1a2238cc71d81f309aa0434214803b05aa2f2c8b6448d984e123482887751012454c7988e30891b06c46139363076a167c5b78d0f1a1a00ec1c982d522a20d4c2918809101e0fa47cf8f3b091a4914357914f1a2d1ace1c68e908d3f347433d8d228cdf012c41c83931c0e0dcc5da8dfc8cdb0004006877f0f95191e1d6859f240e381c88783928c271f8c8f845c18656490a2a8c4db178d148e0f981e119d5113e19d84f1089d140e329868889bf08142e844cf8762167c30487031de217041a94493876a081405043f1892630f2157c0bf04f509fe1f887ea8367080c90f41918d3a3b8a02dc42f020644ca00dc01b00b6167c88484ce8037016c00584cf0036309c663401b8016016c2678d1b16e6006c09486a701e63a643cd82470365006e00d8c2700b609fc005834119b630dc5b98cc7008200c4291806f1a3a06443b4937919d909fe02d800b06aa167c5bb8b73076a2c042919109087610f468e8d1b1bde103c4a1853908021fe46c7903f1a4506ce92d8d2280b7016c00d800b0b3e2c04884843f087a137c01c9241048e06cc03087e7055e119419d904f201e2ef4278846f08e225cc4bd896712f21c8c13f44df8016016c00d8b01087e167c884904f09be140c580843d087e10ec0058401098a3c346b38ba5174637bc6a485390aa235b2281cb01087a10ec2cf91090016395c5fd8bff1bde376429c85511cb9137e6cf91251a89091e29c86090a3e14bc5f641b3960210f421d859f0dc2080c0e9938b0b9a468420f850280b7016c0b1801b00160d542cf824709be072c0d9837f2212325c58084010876103c4f344df83e600d42cf86070a4a4d9430986af0dc2327c0308111065a092403c8f8705b5091e810805b8016016c00d8c5f16622ccc1aa902f1ce5016e00d800b06aa167c02d8e7319fa44246cf405b8082002c2cf860726ca1b840308f5503be016a00dc00b0c8e375c323800b0036181c2cf93651602137c6ce83b50d3a413c64a80411eaa077c5fb8bf5099e055410282f90dae0b9436e866d088e091c83886428cdb00cc036800b0682358c08290108c8f133c1da911d0ef23ae4089801b0c0e167c9b283930d5e109c7bb462d830221e2267c00b099e346229ec08f1c423ecc7ca44cf8a7a006c267800b186e010466d8037035e181c2cf810900b21db43d091c51aa2348a29ec01b0c0e167c1da839326ca137e508900e899f413c00d40a18b3e3fc42e585cf0c12028222ec33309ae2aa200dc5ab00160d5400d853d0c5a19e414f90510eee1de44408eb908ba32640d98d7288bb2c042138e4f0b3e137c4a185cb0b920fa410286af0dae11742678e628b8317042e4462d8a7a16ac00d800b0cf214443378355001616ac00d853d0cf214445808427076a167c26f85cb0b92081436b8647008a18b434f8de089bf4d4c022803b16021474336887309bd18b6022810d1e5e1dec3d686b3006a06c486785050c5a250a359cda70d3f13442ce46798b3e05ac580466f8cde409c64a466f8b3e002c288902718be41443bd87ad18be00d40d981cb18da433c28285cb0b92081417c8113127519b62cf83b516024d4c5478ef10d4a429c6fe844a8b3b0434797877b0ef23cec3d0859b866608b4841814a8a7b18242d5801b0b3e14f41da83930016398c2cd8e4e8a7b14f430485ab0036002c28880890b3a191e6ce8e550aa2375a2cec3b50b3e0e4c21386090b3a37846d381b102aa3a5428289430c070fa42d6c10d11d916761da859f0726166e21384cf227d154601a8333036224da29ec5ab003618242cf800b076a0e4c8078d8f084e13cc29e85511caa0ccc26e867b149e2aac2bac203067515462689203201d14f680783e903ca37846eb84d7226914460f981e51af91426509877a8a07099c3388bbf182a455c4c481e50e2d12a62f684a92441137e1f28028872f0e5c7ef900e892736840d88c2e88c30194482445589a2042433d91c508aa0eea21acaf507962b6216acdfd0725006e00d82d50869115640b879e886b10d469b8d29010e30fc0dc802f03221da43b787670efe3cec74f8455248a34fa22ac04117e215d438184e51906333a21ac00b1a3d06ce6d081b319310d6e2008aa0836736840d88c5e81431a74373401b8b3e0b5400d860b160205ac0d98eaf040a182c1da859f010e2c040b581b30b923abc17a82f9086a0b941aa80a114d617ec10685371262417422a8041005e368475587690ece1ee474f835b070a0e7466f8fb919e111560848c38886b072c21a8da1127510d64b18c2e81431b5c1da869d0b3e182c0438b01048e10d4137870b01423a1a21ac6d70dba167c8f289bb14e21274064868307f6) (ReplayFast.packedGroup 6 0x7e41048a5885e713ac72684cf1cae396468d81fb1e5e1de475c877b1e5a04340b18bf917fa376474e92a10c92141c35a84d1132e293426882b305da0b8c1798aa915262a24194827d0f9a1f7c3b291f107d6497a263c50f036200d426344cf9cb2395c6cf850f0362133c64b8031098d133e72b8d9f03623934268852a898f1ebc6ec44bb8cea19c42c144a99d9e2bd2244c52d0b9109562988254889f00d47fd440b842607940eb8f9687ff1a8c38686a507250db619d846515510b161d780510de60e642638807058a177c409820d0a6e222489d836c8583084c16043bb99d6341466c42c5875e014426383a10de6203c40385df10ba204c29b8df106da0e2426742c18b32341442f85dc856b3b5c46942878b42156a0d4c2c503521ca43908b0883530b1455c871d156904861c8843d087646842e44103935a26a205ac6470725010e6c7900e80370eec08180430a36167c30386e70036048405a81a90d9e0ad20d4c0b500861b9c00d81210c0e167c36d81030a3606a419d846509e60eec7d8811f10a20a1c4b984db1c5d0a1e2cf811f10a21bec328862c8353010c160810281d70ed410e8b18816b010c373801b0242181c2cf83b5151e040c28d8527016a3d941ff856901d61b3c36287470e82190c7cd8787160103ae02181030dce006c090852707fe15a4303859f076a02d47b28a8f0db645fc8a783371ab21c241438293144e13ac2ce88770b0a0214044813b1f7603aa05ac0430dce006c09086070b3e0ed454786db0206146c29383bb07fe1b3c36285690c86022402281c509d602d434d8585134e02140328ac30e362c0205ac0430dce006c09086070b3e0ed454786db020602240e283ff0a4e13ac01c83bb0d9e146c36286430ad2180c42d81a9046e42d43ac86810af2012461080b5017202cc79281231e2a26044b0848909b6389a1ffc0430dce006c09086db02063cdc16081231992113a1ddc1030086167c3038788876348f466143978076299a1c7c4d107750dfe2218d848687157480442f78aba40f2170cda11fed0b5e21c8d8883073b240c142c18a4e0d0a142c6770de9095e38f8284848f2c1402142238a2e1512050c4410141064601e8d8c82f707dc60141758b2e30aa06ec38f1c2d028604c840a8087006c373812101ba010c36a86090cf2040a021c04300361b9c09080dd0206167c807803d0a620ed4580869d08de0e5c7ef80a10b8a0bac0c684ff1af103ee147882c814317140c382eb0321010e050801b0dce048406e810303024db41cb85c5008502be13382770399028608180a10dce40c40338e7281431c1c00d86e702420374081859f02ea17140c3938f09fe028436586e104ae12ea050c10300361b9c09080dd02ea1714383803d030e218c05780a10f7a1e6c2f584e91e6e4c72057c01b0dce040c09080dd02ea17148078707030e218c32e859f05ee0b842748f3707f60f7452385e3072617bc057894d149e211c07d40af844602bc4ef417580361b9c09080dd0206403c1da8b010d3a11bc1cb4121a6c62f8206ec6e70206006c2cf80dd076204840ba86090efa1c0c7b2820d1de2306c2fd85390ad2174427f855703be18dc1568709050e062c091803906fe0b043c541758242040c2cf81750206091c09080dd008a0ffc92e8267067905d62ba85ce824303741d886e70b3e048430487031de21722090c0dd0206167c12387070a3e01149b6925d09e60484766905d0b9e060458082b1040605ec254811f10a20b5a090c0dd26da091c022925d0206167c38380390dce006c82e85cf03022c0415882030882403c6c7852f02ea304c42881210576158c6fa452f9bf6009a28fc59f0e0e1722123c6e706fe40c408140dd8b3e037430482470b91112e0138665083f4b3c84d42478206022401c841f01ba1824373859f0a3e14bc0bb83b5008a091c5808029151e3bc4352902b07ca112a20fd15d01bb1f84081808900721f0c1018c2716021f8c8078bbd08d2167c2e486e700360cec20f86dd1c5e39046ea865901ba358236ec6bd26161e9c08d81110db91f8e28f852f0b862fb23f0c6e70206006c2cf87070f86080c2778f370676403c2e4841f1b1e1af43cd47c38e0e167c2e747bd8f7a33ec0f28dc28f7b078c0fb8cea8f37345c759879a8f4f343c2638d0a8f3738bc71c8d171c82196408b839922b51e2e6fa8cfb1d8a31ea3c4c5270b911e1e1f0871b87ba241238bc0cb12091c4609a8b028e17268c57a42af88823b420c1c8631d9a061a0bcc24d02f2060c15747078a62040a37dc99713521ca44bb40fb81f6041466942b985720182378c6890ea506462e28191030d13666ac8e8c85af0aec26c42c787c600a2160c2c105ae29f41638a848dcf022480b810281db25dc49d822512b103ae07580ed0262070401342c1930e25a4160895e857725b44ad896505762572372c9551256280236fc325206d1b764c289b3135d1366030865909b21af2360c13314951af657e891915f61c6c55546bb8cee48da359cab50abe2aca337d02b01d10b1657c8af50e3e2aa215ec93b259a26a215bc2b70f860b1454082bd15190ade19382b70f85191e35582ac8c0721dc8f482ac8b3b167c304885b1fcd154636b87568a473d841e144cf87fa1242249c3b50c0248a47c1410382060222246c20d0a4608aa081c5510206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc160451b8c42006c30f44e983624362249c1f70066044476043bb90121ee41dd448d90a63dd44fe44259f960d1447b43f19ede0e2489f42c786ce46bc16343ef9f7e0d4a1d6c35f0bf50e360058e3686ef002c68a412b8076413c1b992071c0e14b409583fa86d700d483042d18cea0daa14cc0770ef21e8426292aa852b07141bb4253825226e20abc75b06321d4204dcd1326ce3662034c25302ae026c034800b244a344a0b6c6250c65055e034809b0112055c129800b052a33640fa915310123c5c264829905a205b43428d1485a307d48a988071026203c79d88091e2e002c5b784c926c60e646d48d1103623a4c24683890b1e124a14cc00b052a454c40483991a1a48fc66c81f516d22db41038ceb112241f214ad1531016205c407885d1012002c2648399052a0a6468a82d1231e33aa168c9d31a2214144a183e9084a157c9238cea8533002c5b7936300760ed4675918f1f5614148798894852b454c404800b09920e64686842919d64264275889484a70224129837300762b944364253811201a404d887506e64d8c01d923d075a0dcc14c416d99b2344468a81f50a1e1e420abc09b02ae01a20b4d0b7242622220abc3991781054e6d083f08257012c1ef83db05a200a2034c0690136347c2ba8da303e600d41c68e2b073a146c01d812b06fa158c799834d0a0a0fa42628401020a1e5c03c8d690ef61ddc3bc87ad0f021e840b680a71e8e0f04045812525f504ae7158d1f1b4607cc72f81b10256394427484c508023c346b4810504a604644998295114504ae0d881f30a8a0fa40958505128504ae2148035021a12fc7fd806d21d21dcc3b886910ef21e843bd87ad0eee07cc2a2864b181a302474a816902a6055c1f7875f02564c9a28dc38d1c56146c64d438d8af20224263838c8af3347c6d181f31ca215141f492070111094e030820b0492270c1298a208aeb01a468f809b0ac615d47158db9193613142008f0d0af235a22c2d2ab0066407c3ce45798af248049368ac48af300f41a6810524da02e420784151bee22a431c827102320ab22bad34b071a02222b1c0690136158c72845698372400c9cb4563872a347a29ac3a11c06382a1abc11706ad13a6900840f012e250a1abd1a317c90a2e200890c812f18ac04b406981120a2c0348357071b481c1fb83731e66197c1c69353247a4234179435780d20dcc04d829989d61314563406981120a2c04d829909d248041ab8d1d1a161004562890d068a47440348ae715d615944fd4357a40207ec1f4853506ae131443d8033020a1dcc3bb87791d321e043d086a7014e3d1c9558d55011604949a14357873a1004562834500ce2b9c4fd856106ae2ecc3f845359c521314200810515c211d44c644e985320a2c04d84e926a600ec1a68353098a342c200839d16ee1e5c663926d081e2b0c781862b0c7a19bc29a81190702158a28cc7f7209913a6145809b00760d4c282851900760d4c28284e9020a4d22274c1fb00760d341a98505080213a4936856381721054061817711a913a601991210ef61dcc7968e9f1d3a410400784e91af914660828e0f1bb50a6604d829909d6480428c84b90ac64ccc6854563a40214641f481fb0a890a6604d84eb053212e41f98adc853313ac14c84c50172245215cc2fb05710afe21482be8ab700c40848fb5105220943d687811615151621485ac8a5707ec997428b8516022228dd0ad1b72336a28cc4eb05310ee6200820714910a2e4e9828a85333894262933285170df401d851b069a026c263920106fa00ec1a6804505120ee49a983f71e6614a428c8505089a157414c8ad90a5621c441b8a4104160acc1458d0b1a462ddc20086d90c862a1c576868d23e50a2e01991210ef63cb42d785b50b2a0a2c361452b9c3e2a0a14cc37d0076011479985190afe01ac14c80cb13d209d40b0428b8c9a1914545428985160a24035451b8772026c27584c517150ee60fa81fb19b50eb660582f28137022404d83b9075a146c179c37300760d941d782f32709146e0058d0f107638fc0568dd089d307ec0d89100875b146c1d6804b06e60da42a786bb00764d8c2958c0b09d114ae01d8fac8a3f3b548cf451b801646cc687451781a20a12274c4eb09b62b1a1dcc09b0772002c71e84c701110ee604d83b909d202244e984c70016145a263c37d0076131a28bc83b1b2a4d9c68744e9a6c6200c0058be71b5202221dcc089013600ec1dc837d098f21d457243b9801638c4687836389aa07ec7b68f2e8137026c1b18e591a3607ec2638d9f20a20ee43bd8e5b1e5a1e442828af2898f4d2c4e98e2720b2325a1dccbff17f6200c7138da90772325a1b1c09b0112393468d8e5903f63cbc3bd8f2d1cb2376474e85052319026e72c809b1a36376472b8e5b1522367c01e81fb0426075c7628857192e362c71383af06e60d947a782f3a35e0d8a04dc2f31cae026c72c8d1b09d20ed40298e591a3607ec5ff8bfb021637641048077129e1dec4e88f2d24f6250a04dce591a360bcc72b809b098e367a04dce571a36026c274cc97238e2a6204dcdd917fe2fec01e8c0b076a3bb41b9809b1aca44ac3bd87771e5a1e0474e850506a60fae1f480331c310bce1798e4d07d63962267c6eb13c63b921f5c6af1a3607ec797877b1e5a4a846ec42f385e6396472680530d7e) (ReplayFast.packedGroup 6 0x44933801b032a0df407f8d0f0bbe0e64269915281ff3e64005801126c6136c12d859d032a33ac2cb8b6f06fe0df41da92670076042401b80ff198a04d437f8eb51d7a203c8a0934c81ff0fcc30380fe812b0edc0058011003602540ba419584b61674005801124ce136c2e98d111e62143c0d88809101e3d8c78b8f3b0ec20ca44c98e930456159c2c981950432150a12dc0111f32002c1da926716de136c9b183c31012204478b87a504b6343c1cc8ceb231e4a8428286af12861fe41b192df2206331212dd1091e12163c5f789428093012455180b6838b001c00a87ca802346cc00882c7052900468d98011038a096c1bb41c5838a0a56008837684b73e644e982948023002c00840ad928643842e7409ba086096c1fc89428023026c1638011015a0e6c26d83c310221e9450d8363a55633ea056d36306c63bb42988235015a2f221b1cf99209e0e6c50d8cd91a220b1467542c79f32413c14ac03b06e6012c1288e0681370a5404d8f8f1012344c0eb8dd281370a547cc809b13a60e6c50d8d110e1a33aa04dc2950736026c1b192f9058e33642878d1086c73e641cd918d0a0a026c163d2f919b207d450a42959f3200ec1b9804b1c0e07144e98251875e1c2416141c59f3221b4703804b06e600ec1b29385098e10345e784f70a9a00a46d783e301961e3406c40ab82320aa41814011802202ac1c6800b002202ac68684db078620240eb8dce8157002c00880ab0dd505d667d923f1a2502ae0058251002202ac0ba8f99209e16ac1cd84d519b234441e1900f1012203c40883e919d63e7c3bf885d0f4a1154084805f029e001489784670d2e3f320bac39b09aa344c1e18809101e3c5c3dc885d02ea344467583c3101e21741cd8213248e079c8c785610a4505d62ae851519d502ae008816309aa0eec1e140119f3200ec1b98175052a07140ba8011076e39d473680ab0d2107160ba8f9906e600ec14a84d5038a05d4008865d223d0b160d886e6838b05d47cc83730076071414ad04f058507160088d3d02ea00441db80ab0d2234c20bac01102ea071473a8d290736136c1df880903ae37920e2c01102ea071414a8ded10de342214ac1c504a30e6c94a41c582ea3e6426d83ab1e9e14dc0088d3d073649dc1e1417582563e6206fc08b227a1dda055cf9906e64e141b2804b076e186c2bb856d0a3e1b4a008c0110156294c1b1923881573e641b98011015607ec7cc837300220edc05585ab1e36037c3628de309920b145e180691afe21d430d40df80223e641b9803b01563c6c73784c917861d1c43a82c281574e1429b80ab1a5633bc32386a3233102ae9c2853709aa0efc407880710ba204c0558591248e176c35d8cf081570efc403881310121ee467b8d3300e2165c896871f02d10046008839b015633dc1b18de68157136c0f3801107363e641b9804b07560d9c2068f4f015638543198d7101b208340d2821f020a3b0c13081ab231102ae0f3801107363e641b9804b07560d9c2068f4f007634ac05580df01b208340d2821f04c249bc0658f3b1f7a1b4a06fc39b1f32079c695853f1a0e0e141c1837300960eac1b384090076334407c934d1d323af406f829d24de3cb474e92a10a0a1abc8cf83fb058e0474128829523f60bfa055c38507060eac5e78ce50052022c0558cd1088a04d437f810901af3af49a640ab870a0e0c07c934d1d323af47e08f5924f100467cc83ab1e9e14dc02580ab01ae07ec6778cf721b61644407885d0bb6083491080d9024a004466040d789b602ac1df8809101e1dd47cf885d10f63e641d58f4f0a6e012c1b98cef19ee164453f85db0a0a08348cf80d907d2497c66040ab89b6165c0f380711f320eac7a7853700960dcc01d83bf231e202440785050eea3e7c78b877f0f7221748cf85b1248e0fa43af874701562ee406b807702ea002410687db01b2114c6b840ab87d23e64695925f19a20364314820d222e422c0e280aa8ebf414493c8d2b041a497c06c8cd08e8f339478d8dac8e3f08346fc46339eda44aa220c4b1095e1104319471b9902143c62d470da20a203c42e88091e2e0e6c0f38e9d0426491c2b0927e8c67110c31946fb87fa3cc437d880a84af236c12b88d68e134e141638ecb01b1177e2ef8d168e0f3cdc52646fb902e3ca237ac0d107f616a41ee83928a7f043c0ec45159d3a4a8432486a1248e056428a853e815b0e6c5b780ad17751bae6e58d148dcf05540f087b68dbb07cc80a435f8e064dfc2fe839106be3f1a36dce0501091b2e7908ea08d8b0e6c05646bb841a05a2351d0bb248d03f698b80fd18591a6e33990548d230b14034468d853a42ba342c249119119e65ef86658802380232ec39b1cf90b4633b82d08c9f120499f86bb1455191e2648d248c8b0fa480746339f960b3a162c2c51ef118967a88c7e87170d04217806d0b220e2c3c9864f10ae1fc429d87fb2096175c00683fd0dde3ce2310c2fd04c209622f7c6a90bdd0dc61b8920b0a4a4e542c640b5855a1aa405a461fa2ea4d92304d25f0c0f425c70c460387e623d22f7c6ab072517ae38a85df8c1a01a20fcc1f703f2347a2eec1b10a1e49422e2d38711ed16868d4855918260d4c13a8fce8b3b002c68643578f9e0e241ab457987b611ea2bac1b10a31158e3ba836a8a8300a431e816087030e042a08ade8583)) (q (ReplayFast.packedGroup 6 0x1e44115867d0a0a2f4a0f7c21303de102c03b83270ef61dcc79691e3258616ca52ec691002a19f2529c77f0f7240b405348978252225a527c37d1e552926964827a8ebb0554850875d15c6448a510c597214243ea50dc59f151e0b522eec32b0d7e1772432c6e90676119432c86b710ca2ab2209c4d7082528560918cc912ef0cec4bb4a138dc211bc8078204942317ec4824a0180360e9c305859f0a4a108e7788423206d27ee00f827f017920ee08983f326823cba2a4c549107527ae4148f2d256d27a610388cc93cf3a942c149e38cf6247a4efc1b11e4521ce1e78872894b10fc1c943ad894a0eb24ebc11f1387182c2cf892b05f217222fdc3dd0911120e00d85390daa139c9738345090515c609f88968a07006c1d3859f0c1617ec2e487570ea215c41498502937743541c943bd847a08fc12f8269077912268ba848907f526e64fe897380661ddc3c08e1892af04340f4493581da0f3c4b98957044a24d237ac6290de926ce26284d11cdd22de08784d107e622da4d8c3811f6d26be26e84d11951254e19586bf021e25144a989b1129926b63e3822a934f07ec0f387ae934710340d88452932710e45c1498d89ba23e20eec3f30212134489f8459223a0774216877902c61e8475c91c5029e3f3423349899dce392a47ac3f311e9261e26284d10e11261626288f89303138421c8fe3238125f61e68902916f0cac7eb441386661adc20948b189ba1c92457c8b7115e1064458497b8d3a133a419cf4524bd07a6774807683bb1e34082803309a2447489f877b0eee1de43c48389084e3ad43c087a103d205543e58147106607724bcd06f005125b675d8f2e903b11342688123028e0b8c906411789a2045a3dfc7bf103925a66c1807892cf03e408687b692030e9475648f592020f2c47a496589a224524b1c36f07462ed41a590e108d2483a4b0c51f0d2213449c48ebb24bd09fe1b7917d04fe0d3a08bc1170d7e4d048ea48d991a62364279874311a9257e7a88e34922b032447cc8f911f60f2c48a48f9879a23e24aecccb09ca334a4adc3a514e2275a428c851053d25661d58d050a29012e4278eb90095112e943844a8bbb07d42ee44cf807a133a0cad3530329255626891b4927f0e748554937a6a636a241dc36f107502ae36680aa92670e7c940423790de08da223c44722f524be535801a92573abc00d49199be6006a305c60b0035107e7a1841e82f308f40bc48ed87f2297a46ec39d1d0922ee943906491330e7c80e489587664222446c03d181514be1ef852e910710e480c8f5b21c11b8e34e86e290fb363c76482ca831b0624809818c90f30e542bb48758a9a40041b88265038d21ce1e88acb0d3a3bec371865b069519965ef83f309721992438cef918e5148e162852290df0e9c00d486791520f3444f486391c60f3446e485b8192211a406c39f101921661e583cf11f521466828500908f230c1e688ba90770e8c1b48d97003a45f2405c4c5101520e626e922290630e8c1b78e35007a01548be852107b61044416c2750aaa26f240ccd171ed634d2408c923056e1962407c4e72641202e199867b0de61caa163c2c7187920261bc920883f31384611400b801607e215cc00b057110c60058430900f002c917469f80161a7a288c00b0a211f0600587c08fcf002c3f34801801639923fec00b1cc11fee0058c048fef002c5d247f18016303a030c00b00c11fae0058b708fc7002c69047e180162dd23edc00b1a3d1f3e0058baa8f87002c5d747bd801630da3dbc00b198d1ebe0058cec8f4f002c69147a5801630423cdc00b17fd1e4e0058e5e8f1b002c6d1478b801638aa3c4c00b1bb91e1e0058e588ebf002c73347478016346238fc00b1ca11c360058e4e8e13002c72646ff8016346a37dc00b1cb91bae0058e5a8dcf002c64e46d38016394a362c00b1cd11aee0058d668d47002c589469780162efa348c00b1a911a360058d688cbb002c6b5464780163512319c00b1ac9181e0058d628bbf002c6b645cf801635522cec00b193115de0058e568ac3002c73145438016300229fc00b180d148e0058c6c8a3f002c6eb45178016373228ac00b1bb114060058dda89ef002c6f044db8016377a26ac00b1c59134e0058e268993002c644445380163642206c00b1c5110260058d0a8787002c71243bf80162f8a1ddc00b1c5d0ede0058c948757002c6cf439b8016369a1ccc00b1af90e360058d9c870b002c66d437f801636921bbc00b17610d8e0058d1c85a3002c5bb42c7858a30c214ac3ab183109fe314851684b70ccc20542198e9e146a04ac97d00ca2282025c3f310b1004606c8119026a1a34926400ba366025402583b71f32004400d800b008a344c1b986fb124d02568d9804b076e3e649b180110036002c04a81951a51025602583b70022006c689404b809607ec43e8f8e809702547cc804b06e6004449386fb076e3e6404a801100364d8c0ca84db078620244058f17102e012c1b9892707fa10841f4919f0a0a3a74677419580960dcc16890c30076302c43640ff84fe221a04ad1b31f32002c07f8cd913a602520bac3b5026a41a486540958016096c2ce809501fe33ac2cb82b316da2da46888f311012202c7cf8f170efe205c74e92a10472141c35a810907e614041c78005085645548f740ff876e3e6412d859d0016) (ReplayFast.packedGroup 6 0x1947ae83930b1e13e428680bd0052068c0cf821f02c2006c1f685e5049a21f414d8711027a13dc4f183630a02383c3c944f789ee1e9c3af81e510d514361d98439072643d425a84e30bea0a0c387449780760d341be8943240e4d4c0228415092e1434230461f835204aa286c671177a194c36c847b133a13ec5154497a40e105404ad20700760d341be84f10db2321c04a806500ce12dc24b84c189823d340a786ff0f3a1dd44fe836b0f0e403c1d544c189e21c5431985cf0d76100447788bf0e9e06c4034816f0c8d125e27886d9190e04f607981050f6d025601d834d00ca13c436c871505660df44a180830e92194c03486890036098c10f84c1044a238a041c44d0106019c0328227120e22bc45f88ff0c960c1c11288e1092e49b2041c06700ca089c226850d115e22f409e8225012a237c481846d0106170c7d08ff28a1b089c20c8907115e23143258307044a239448f84978b863fcc2f685d3110a2422113c4970a1a1064462822711ad143645e8227119d125e45f822711a1124619987a687ab386c353430f89a200dc1f9860884031bcc1d084cb092d044633487731d3e1dec42e8f2d00660444100806d0b22362c1cf853b25ea2f5c3c8904d20963d042eb869307aa141c286830f1ecd0c46036807901ff0e7420084b908521dcc3bc88130ee23ae449f84910b2616547da8e0d08c60c4407f8acc8c37006c02542bb823a47b403087c105750b4e0128bcf05a517064de882d01864d2c5e740b9817223ea2a9c3ff15dd07b60fd81ec87b310043fa90408787079450b8932876f143c0d889f70b5d08b611685d3010e012a1bdc0870e1908b661c822d194a0dec63091070ef63ad4886437b98de08b465283c306f61dec79687910a0a21741db8e111c6a328c1b7855286f70edc7088ca318de20fc3f98ebd1916212c1b7837a845b0edc1e183d918de084c11687c70f8a1ee440a8d0518c238440ff8ca30aa724cc64543d987b20edc1958c7d04060ccc65484438c2e10de36b85310ba10f666308c6f18720f4e0828ef887870f4c1e143d78e3e07ec3a343d387a60794043851e87a7021c3a343c39872079463742bf857e0e4a18dc6d506750c26226865909ae219215fc9db050612aa152c63908860a0c7b884aa8507110c5ec42578c7a16a453841efa38a34fa0f6c0771d2e16ca0f4cdef0e023c120deca41079629320d9c61f101105961e983d7014d04ae30d806881d31a4c21b8e2281af0c24347864d04fa1f343b18f1110fe1a6437b86c307420afa052c5d300960f344ff405792b21baa025c04b0da61d1c082803301ae1c7c2c881fb13fa3d2c435877b0ef2192475a87a11c96015c15980a501a6147c205911306521a52052c7470e3e27f43bb87810da604140198607023a023c052824503de147a02bc74701ae1c7c4fe87790f420224022806100ae0cac24992ab041a03644c340d781121d1c01981050da604ac82783c30e1a147c0f2909300f1031603288a680df07dc1ec40578e8e181c38f912b0ef21e843bd8f3b01ea0184413820d00ae17046ae812524421c2202bc32b130e1ac4910404b80de031404480450126012c3f1803313fa0e543bd87770dd6136c75a878101b21f2c10680152115012e062804b011201bc04985910076034c26880570566269c1f981090826035c3d7821301d20e140b28467224e117c35a8383036600143c28f2d1e7621742d7822b0506491c88c81bc8367084c2c8824514be1e8c0a7832904fa1f343ef8f11054a1be40ed885f00bd0596414882503da297a074c2130b2200dc6828a530f763af43e38781109608ac00281650b5d035e062808900de024c08489a709a20114019913f13fa0e540f484270ef61ddc3bc81251d6a1e043d087cb0116005407480ef0d42207428a80d701b249f418d406f89a201bc3f1863f0cb901be062808903ba00ec08489a707e601bc34887b70432116412281b280df0fcc01d84d1085e497c89f882503da01ba0eec4d10d1a18fc3ed40d791a6235446c84f309d6186c3a787370e9212142ae82571195024e0ee87da80df13444b380d70f6e10bc3d782130fd61f844d3859100de297c1b98365270a20a441a934d07fa14dc049846324be3af440a91e325b2176435a86a1061a056c07f40d78f6e10bc3d789a70b2229841c2837301ae34120dec22d0d3236f20d9c07714be1dea062c0c5011204ac82787e308120d8c29d87af042616640b6c9331b8e19b442b40c589a216ac0868089209e031426d87fd07e644fc1ca911d03ca07a422c8389085a1bac3bd8779107611540928eb50f4248840a7820d1f723f32062c089209e04ac01d9353008a012c2a983b3036a214410185312062403c0de806500ce05b4312903303660f741ed908f096a031434d922090a3043401987d900e61dec3b987771d6a3a7c3c088511e0e1f2a2a9c879072a14542a984d28fb3145c77c845284330864348455383ca424c68442199df2191a025c2190fb2018426887db0fc6012c94c42198fb20224030832b021e13443f1812307e62284314904f0256154c1b184090a760862450c8a109b225c210cc9a512ea08644ca47d980c2042c0fb80770ef21e848df406f8b221edc20489a70f5e01bc2178341073e297c3ec4a618f6e0e1420487af085e0d041cf8f6894bf084c7968f3b1d6a))) (q (q (ReplayFast.packedGroup 6 0x2669a9827920e60e4401d8353201e09c4022869d12f626ec15883e5005241fc0bb811d05f502561da851b0845020e1da827904e2099402283931f9202641f380c102fe17942fc80690e2a0cf40d44081a6a600ec4a19207069a0df4040826504e209e404a851b177a0cf404d8eed201e14845158083076a0e4c7e480a101c1020e1328271067a146c041871309e2187a041c27904ea09c4132808281370994138833d00762ef428d827504f214149a9809b0106146c38984f103520eec2b086fb073615d4362409b84ca09c419e82750076011400d83b5013605fc55180c30a1a038603484f1206e06a204dc275154602fa04ac09500361c54040827904ea09c4132803b069a0df44a19353008a026c36c8c8707da01a407080e30c4e2fcc10382b100ca0bf43a7874b0569038e1da827904ea09c41328eed0a4228ac1c985e50b4e3f240bf809923f2107a070c3b50cc23b6c29081791456355a04dc08104e202541da80b500361c544a180bb013617942fa8069026e3e0204dc08104ca09c419b83b5003609e49a98393094a10f421d82cf0416026c08d82b8817709941388337003601140bf81310176082408d819b0571025638a808104f209d4138803b069a0df44a1935301c2138c095900f0daa14742968a2b0902058405f80c3008e025408d40e18e2a020413c827504e2099401d834d06fa250c9a981330256020e7028894810300ec1a6837d240e250c9a98045010209cc070808301c61c5407a812b02671b548c240f5a40e00ec1a6837d128609bc7708045076a1b0410e8fe90c0a0e4497e90f081c700ec1a6837d177a020c903804512860204070841504c21c5a041c0450076250c903808101c2020c27840e184de0ecc92e843911fa04e41c984b509f202f47c980290c722a8c80785a881070384903803b069a0df44a1808104de3b8413085050e2a1b6419a84e3190e10540418321064a0c7407a874901c604ac1da860500ce01942c7930901e204cc11381df033e21ac0d1c4090dfe273c3db419f8f161e1c4e7868c826712dc01d834d06fa481c26040e384c2403c2e1932a8107481c271841501c21b6464380810e2a0acc25b826104de00ec1a6837d12860114525812b201e14b40e48689027a032c04184c081c30204130826f00760d341be92071286011407080e309c610540998a4b0256403c29681c90d12067c19381a30b86125a0d1c6d504e64d4c4a1851d0a5a28ac240826100760d341be868903d241dc08d419f84c200ec1a6837d1286038c27180e1008a04cc525812b0a5a1a24137900f03921b549038ee1033e068c18a8085040a486a0d1c4e30932268c19f419f80760d341be80e101c6138c099826112860114525812b0a5a1a24137900f0392481c3a7833f0922268a099c0e309c60384030920700760d341be894304de3b841308133062e0c84192831d01ea1d0c0cf812b076a181408d9308833f1d0c12a835a81eb01a436a852d0de1038e070806108ca13c409c81a281c300ec1a6837d01c1020601d834d06fa03d404080e18e2a0cec232851b00ca23ca040c0f500c2481c4a19353033e07541268415027610fc223828b01c2403c36a851d0a5a026c24080e306b60adc2de808107250ade90d82b71f4640e21adc5c30e9e0ada070c045087e0934030803b069a0df44a1812b00d20ed422d8743016a082424082b701c241fc04d428b808a10fc01d89430a0a4d4c56d847d0d8e1b4436a80f101c213ec32186970fe2383c168424d826a10e4271811b08f907560cf9207128607541d984390fda138c86882a507ea0e4a0eac19f01ea018401d834d06fa481c4a184150516134c19584c506b6118412681d486b70184903832b00760d341be83bf12864d4c80786d50a3a14b44d18453145607c424080f1046210242b187c68517481c20a819f01ea0d6c145449780ca089a1adc32b00c10a2e01d834d06fa481c4a1935306b6118400d900f0daa14742968c29092212647d18f9b066e0a3c515848101e2125c14584010dd642c41d5428b95d214ec14586ea892f403c00d87fd053e125c1b144998932100455244998aee1bac29d8ab28923403c01d834d06fa1d3c3a4806700ca0cfc47784010aee06c41d5446186fa01140958069076a05fc22d85e5094a0e4c03287e708da22721adc061049a0754262857708c24764329868904c63b8454e853b0dd6006c1da8069016a082439e82b6849b3e6c52a833683ab2a6c55084191556479c478419f81ea0184903833b08ca0eec0cf81a3082a13c437d84c506b5068e910820d09261e9a0cfc03b069a0df49038bbd0a3603d4232833b153e2ad420c841d154a249455440f580760d341be819f0346075428d80f5026a485c03440f5833e068c0ea87a7024a177c07a824d096e4d52126c943033e04ec21c83b30726163c0d181d50f4e177c07a850508f61b8427b41d58db2321c814813a834700ec1a6837d0e2a2ef40d181d500760d341be89430a0a481c126867b0ffa10342488793242e403c14f813d092f3be42804491824a07ec3c8884b10a6204c7ba8499225615dc09a86ba849b141400d824d0cf61e4a126c67b264614020eac03b069a0df438a8bbd0e2a146c0ea41a38e2a146c34f8491156a3a8448f419f80760d341be89430a0a481c9a98045092e0ecc21c922100ce) (ReplayFast.packedGroup 6 0x42040f58fc481af07ec0f28788817707ec0cf406b8f7e1082034c65f14dd00e62e8831b1465002e04480d70566011c022806900d6490401c832b0176002c7768451017e03fc0858101021e16141fb84b709ba04ac1d9936f054a08242d48f5102be0632087c6670f4a1fc435180b3022214fa080c047020209e41338fa3019608244654101876a00e4920888d11da0d140af8209031903fe1fb82d1020e102407183b51e123f2425281a281c71f6c1b187e30fe61eba05fc045032a381c1b98250817701ac1959241008e02ec07f80e3017d03fe085801b0f4a438404080efa6de1baa071c213092502fe085869721c202049b785148177405c02282b308a2006c3f18363081214ec44c87ae816748f41df406b88620e641958bad008e0e1408580330b0a020403c84b707561dec4cf8f3b25260dfa034c06903ee078c3d7406980d21d1c30d88b70fb501a6159812300d602cc159832b0176251419d87150c3601a43a780e28167186c159820880d702ec03b877b1e760cac159812301ae03bc0598039008e01144a28eef017e01ac1a281868167012c00d820880d70ecc02280bf00d635bc0598f9a817f0ecc0d5828f045202fc19b40ef871a012c00d88b70f19038e4c3894c81af035c04440df808a3d0c1d7923d23560a5481c85470585035e1598163008e3d2410281f105660924342832b09b22872061c01b208e1e9434b8ef905a102fe10680b28177042c0878746816f1a9c09484cb029102ce09c808481331284514409589ba166a040c1f70531019e26e925480930e8416040478092293c023808106f60d8c086900f0f2607ec03b84d10ef21e843bb88170ef63cb40b1850125420fcc1c7819308b1011e01d89290092403c04080470e8e0f5c38f8a030a3d01962cb886a808f012480780810126269c023893100ca1ebc3db84d11d3a0fcc419406580660fcc7078960808f0124807809900ce02cc527851b1472481c1da804701024d4c01d80450d8241cc0e0806509d6105422380b7012a1cd42f3872f0dfa271c22b91df089502568398447016e0704527900f012a009c81991d904120bd41748754816f14cc7e84095888e0704839803b00524b3c1cb815d04f6025433f8fd0812b0404967900f1ea2107c4e3824f04121b242254065808a1b040e0851b0e06036409a81751906019484a8f93017a1d2422d863901de4b241564067a40e02640248a4f201e00ec05d8067016e0d4a033c09901760124807871500d21c0c51c9207008e020401d83910b4a169c1a980bf096e035c032871500d21c0c022925d076a4d4c04a87530d5e25ec06180d9026a019c10d8f5d1491030e158811d1262037c16881c101da030c9648c2081bf024c7a9804503be0ae488e803301be41fa04ac3b5064e038c04580bd20d605d40928931012a03d488e8ee7029503d64d387da812b052c3ce87750f1e01dc04a40e3808a49741da839702e617f4061807f01de1c4405a40d78102011c0248a4f0132481c51c900f01761c54034870300760d4c29980bf0b4e16941c8804524ba0ed40b193530ce2476434386890e7e098c2ab85fd00fe41ac05e802902ee038433781230566024c4d38a331122296c4478a2301ae2962070c2b1057502fe1da93531ebe02fc94d84408177481c04c83b50092293c807808109e602ec0348f3715e214cc76486e308461c9438585a7127102ee0408a3909e6481c04c83b50092293c0239353008a49747af81c1017621f405f80c301b217d464140c3823a24c44c840bf8b4a0e442f88397017a12aa05dc03b26a6012404c83530a66148431640b78e2a13d403440b38d2e1fc41688e9d1d2e3422049c09303b90266040804a812f1e9491e87f1077e1a5c168853f03f6084c53240959f821eda041cf2d0f2249a426d4049807601241a6406380762b5c32989dd00d501260408049008e0df41b98063026a0252031c08106fa0124025801b17e6081c1b9803b00ca020c1318063056a249404c40838102011c025801b17e6081c1b9803b008a020c04b409991a2233c20c88d6812f04f408e894b1292106444d930512a10256025801b0ba613ac20a820717e6025c04c8517012a145204cc07101321f3c3e1838d08a60eac1c2810d01fe342204cc59700e20264274837b0ff6150c20683630aee04341884099800200d43a3840911ba1bfa04bc78b0f0e02564c38d4c80930204025803b00920d4a041c0bd0a823e4a024c01b040e2fcc022817f0436011c040803b0a0a2a8c0148a3906fa0dcc03280bd012e01242f285ed01063ec404e408389d60b2437f878726461452024c01b00920ed483583911de213d424e8ec905690126034871509de1c1a023c0810096006c041820717e6012413a803b12862a8c023813d023a226a031c6890ca60d4a024c06500c609e413a827104ca4d4c01d804906a1020e040804b01064d4c13c80a100760d4c0c08f5081070ed4527900f04f209d4132808126a600ec90383531dc214cc275868901060e4483984cd012a1c5403480990e8a1ce4302809b016605dc05b8904816735641328a4f00760d4c2998689010213ac08e8045060641fc059890481371aac8f54099949e481c01d835326a6403c299808109d6099434480830722025413c9073076a09c402280991e7a1d540bf8ef5017e047405d81770601)) (q (ReplayFast.packedGroup 6 0x1dcc3bc88130f42022c625812925aa1252077cb01084e419c65040e39602109c2cf860b0752309c071801d007e0144027807d207624bc2ff86ef1dc224ac1a981df07d203bc0738ca109a20382073c54501ce322a07accab0a8a328a077cc351876039e262808a81c7182c1d480e3143614c429280ef04d60ce44228b41039642dc1a140e3984e182c2cf8b0101c6182c2cf85c912561b0400f803d040a24ac4e182e523ca039c03f892e81df182c50d83491e85038e2fd835281c345bc65040b7866602da06fc1051f4d035e37989e481970fac84240c594e23bf2061c119016902fe1d48445026a10ca023c401008d02ee1e1800f1b8d02e62428355080202e42a940b393562adc8e78a58815b453c58040ab911a09fa04bc36f00a200f41288e3481270ebc91e939e81170e741ec4083864640da035c3b3036901961168ca680c72944270857d1181018634e894080af0f341e78ac8808f2b141e58ae0808b103c20a862b04ca1a2201dc60b0fa500de6c791f52109005e06488cc8027005c00991fe80231adc26b845d132e0bc457b400781120114023800b00c2001c01b801b076a4d4c02b803b02321294025858f0cee09e413386970fe202cc06b80cb13fa0414451877b08023ad4008879a8077041402b801b008e0fa401980650ef61ddc3bc8eb50f021e8401d80a7002a018c0928135130e051a031c01b0e3e3e0c106908b0a3d00ee00d810500ca1de475c87a10eee1e0401980470c52015c069803b07d20114049923503f613443e5845912ae053c41d808b011a0494183812f00523e0c3cc90a30fa2058c13e40578036011c1f4806300ae034409e801b008e0fa4022803300ca1ddc3bc87810f423ae40028e19048a1a3430381fb09a244fc4ab8467029e201c09286af064e49740708f8280cb01dc88e83d680c71fc44dc87f680af006c0ca9353008e3c2409e804707d202ec03b87730eee3a7c3c08033014e386400685cf208218ca025c8ed0b4a129201bc007020a0194003804b00c600dc044804707d200cc041877b0eee1de40358eb50f021e844e980a701161bb480d81251e8e015a041c03301ae01e2035c04707d21ddc3bc87810f42029c725808b203604aa032c007020a018c025800b00c24ca425b8089209e00dc8eb8007008e0fa401980650f4a136c87081e526de01e437582f30eee135440b912880cb0224827803700ca19d413c8267016614fc065853b114d0196044800b00c2018c0259329209e1b8402383f7007600dc8eb8007008a43849b784a505e613c403283450a6237bc14482a90d5a1cec17f406580660224827800b00c21b8402383f907ee00ec1f480451e6602b45e481df0fb201e40358777018a1e048378c1280c70224003813d00ca02240418f33000e00dc023803b027a0fa4022904f2062094403191a9012e24f444f927d1d45025e01986bb053e3864829836a810702240038037008e012c1fc83f726a600ec09e8045001601841be8373068a01942d080c5010602cc26a8bc90fb1020e044804707f20fdc9a9800b00c201ac3d2865d21c2273c077406b8a7614fc2808bc91df20a7a01bc089008e00dc1a28007011203c400580610096046402383f907ee4d4c23c83e9006601940358e190f061de403c81df03ca1a5c056406b823203c43fb865d17920862032c033008e0fa406b80790ef61ddc75a87811c32029c52e865c806f02247998089008e001c078800b00c2012c08c8475006e011401d9031209e1474128806300ca0ecc90088f724fa00cc02383e9008a144403c877702c21e044bc4065a062011c1fb93530cbe11c407880690726030c1bb403780960114023803b07ee3ccc01b83af06ca02fc31885c107c6274c1698028806f141406b80370f124c7c26d403781ae1414023804b07f20fdc9a9803713a6148404b864300ca067c1d982a4806f035c019803700f23be43bd8083100100de707878c800f281400387e301120b440258047001601841fb83f9006e0df41b9834506c610240718bc9070a20343d740378112011c003804b07f20fdc01d8a050fc60b447998505006e1f6c82790e12062037c1b1936f070a10240d885190dfd00de044803b000e012c2d58037070a274c07180bf081100de2d58089000e058c01b80e310da102201bc089008a00ec0238163051216ac003804b1e660fdc50282d1001601847418037027a081c0554037940a001c02580891e660b4402383f71d06011401d8163051200dc0fa87e30016018403580070096002c03086cd01121f8c02386ff098e13141d08409240210043cb87b702320aa492688a305220bfa035c6cd0b2216ac1f4936f0d52081c3d782fd0426294c1938f96800f022402383e90036001c16887db070a07d403590c3126e0df43a38109061e104c3db87a70bd6183416b8175040e487446a406b870a0d8c00d87db006e13a43d740078112006c9a983b5008e0b443ed87af000e1bfc262806b032a0fdc1fc84091f920e7420084a50f2e1eda035c6ff0b2e01c43a38109224e20a44108f2d0ee23a745078408800f006c3ed80890f5e03d4168803b26a6011c1f480451e12497431480d10e8e134400387b7088a05d409a80d907fa0f6c142820d07f6198c035859703b6422c14e815124ae07040c54007808e0fa492f8609105220840038eb51d32) (ReplayFast.packedGroup 6 0x1ac136825f04d2090c5ab80cf067a0414199811d113901ae292816b0292039c27283cb0c2a05cc6e4806b018a09d41318ea7134103160a480e709c20f2c30a81c7052e160c0bc8a71036501ae0b581731b9218540a483cb02ba039c272806b018a05d40bc89e682eb185413a826302ea26820b9c61502920f2c07384e50b1a05cc1318175a70e20220b9c61502960524073806b09c213940b583cb0b1a05cc2c3815d096e04140bc80c50b960be40ba41798b3e0a1a0bac6511d4e47dc130893502ea24ac10f41758b7e29c45e7821f0446190a0b9d30d09bd05ae0a483cb2061058608f896e82bb09e4133827304ee18d4338858b1342149c0e340e782920f2c1e2861501ce139c70888090a4a11a423984750726137c1de84bb21c1039e0a5814920762024000802b020a0fa403290e90ef23ae491a80e7195d052e0a580ff1875052e30a81490796139462183330296185454b414b9e1e3a2c47d4149875245da0a3cc7104b632c209cc1e5042604e2052c3cb014903664808d8101b1026627283cb013104f6381861110aa21842fe85a5017a432209dc39f071504e60eb89ac825b10e41d28f5b1a960f6c5ed412b9e7e15e2094c3db017a3f2c136804d0fdd03de096818881bb0c4c16e80b4817304a465880b91b6a4b6c69a40b98df6384437d80dd012e04a465880dd1d021bec70880b881bb34d46f580f71cfe079c0958e71025232c437d81130ad20372095c0f71cfe04a4658802f183e307437d812b0eee2204446836f145e3902095cdeb025232c401792271a6903de0948cb10df60ea460f8c1d0c162c042cf8d351bd6079408293970ef61fa409584a5024235dc35786e101ee1962095cb010b3e182c0b54129810e1bea06ece111cf5031e2ab85fc817339ec72080c71a69029e7188e6b018e3492049c3a90722037414184b4811b001c61680a706f23144046805f18a6024c62640a78222001c6168105014e315c19980b9189a024c2708c53019207ec26e88d311e2473c45240b9985a04140538c5720c6314c8188c4513120daa053c007014e31447098110814f029c6164093800e0ea461680930172139c8bb80a718a1024e1d48b23163e403c298822f21c2074c04940b998ae30b40828007188a02e430a8c5103e606c4284836a8173315c003812918aa04ac2708c4f00d2312c37983a9079602e2095cc45000e0ea48bb8c51039606c426e89fe814f0234629800700be3134082855d16462c7c30b84e70daa26d41b78c4b014e31140e5836b03621dec3b987611d3e04a462a853b20964cdc4ff4129a6da0002053c16f02422f32046c05f020a2c7459081fb00ee1dec3bb8f2d1e763ad43c081b702521c5462385971d3a4a845688505188a0b2c1f48033014e001400a808d1d363afc1078837037d04a66238c57066604140fd80770ef63cec92281ab036231140948c551e5a001c02f8c4d0aba0ea45918b1f1d3a1414165888d10fa27441e682bc8253102c623405f80be314c831812918ad017e5e280071e5e1dec79d885d0256315409c8c45025e0e0c91d8c470616102c94f805f18ae0c9c62486ef0c2e13942a84139858a311a095cf2f0ef63cec5808427025e31140d8812b248a141462b8133815a4ddc495412f8c8a16b2095c1b11e46311a094c4d103f63cbc3bd8f2d025231540958e9d188d04ae00386111e5e1de475c844d020a14142878c4505960fa42a2916f08ce313c21386af0e0613947e393950ea104a60fd8f2f0ef63cec0db87731d3e2174796800709a2041458e8b210b2207b4548931f04721ad462285050a0e0b2c71a83e906de45bc625842b1b16412c3118217042a100a088c00701fe313a087c341073a361a080c10501e630b207fc0c9130903f64e78c3481cf30ec1e5903101c7318c77c8c70819b04a41ea409381ce024c03480e7019a032408d80e3070e356450380fd01be30ea07ec897010230b2071c32b019b312402989cf18f5024e08d861706761194518406980020ea4028836f14da07fc91e90b7019a01a403a861701c6258c87b83f907ee43840498ed50822129421e8b1108e211bc1328f0f010a09642b891ed01cf03f498b8c3281c716dc071406986de42dc91e81ff14da01441d489b509ce21141ff89630a5a14742928ecb01c6402c7648069105a22242dd85bd04c609bc327813b190e0cf476d82ab102103361b790b703fe29b400083a901ce0e4c07f80cd10ea2022066c36f0752000485b80e7072603fc5369347019a23ea07fc36f0c2a16dc077d0f707b603ba073c00106de42dc53683a907220f8407190f701ce1854077c4110c5220b2073c5c90cb637fa071d23d0a3a1494765882d0aaa3b4c444826f05aa04ea000c3a90c16167c5808a8f01c600041b7891901ce24c408e898281cf0dbc85b83e1075210f423588451431000607183a90c16167c5478b01000210f421d808b2032120c6f780f1163e2cb44e78b3881172c042cf860b140224ac50985c88003038c0008c2d187230d461d80f9139d00061d480e31602133407389110b3e182c6dd86a51a9e0004305892b22222804398872d22c900060ef80e326362c0448884270752182c2cf80ef01ce36ec377808b0002003403c87731d32204c83c8c4b098a3ff2073c80901a2353a045cdbb0dde039c0458c8b139e3132045c4bf1e5e)))) (q (q (q (ReplayFast.packedGroup 6 0x1940f28d090ef63ad433e8151000e0004035938f1efa2c947ed84b3118d02ce003803900020194620810d1a121de475c84d1201e14c481883e908ce0f3484e40a5885204ba034cc3d186a413475b89328087060c51a4039800e0004034800b007230bc634825b18cd00e6034800720620f34003806b080e08d401e853103fe3bb4021900f000202cc0b785cb208a00e42e881cf0b462c6c5a280af021636dc4c84069800e0004035800b0c2e139c36a89ed019e01a48078531080e29da034cc2f053e319c62e85990093084c29d80ba80170224035800a8037000400d400b80d2000403480d70c2e002c272804902c601940528cb5039606c426889fe814b051c0248065021a21c400580d700d20124032917902c606c40e584d10149002e03480d70c2e002c0b18149040a03aa0a4c147009201a40008065006a07cc08680790ee6204c7ba80d702c6072c03686170dae052463b8c7118e60e8421484bf0362222c76189ff100a08341e5858f0baa05a42e491a9141105260a3804900d20004032803503e6043403c877301ae01b430b8ef9195e32d42a289df07d214141a585c906de163c3b88c90828f01a4618800118820b1461e40d7809201a4005816301ae30cc6218c390212135c0e581530666026c0a383cf1f5227120a3cc430666026c49d89e105e205242e840d78092051c116811303e6035c1b540f981f2026a0a3c035009201a40b181f30002019465e82e1021a142403c404980d2002c0b180010092310464282e1006a07cc0a38cbd248a41243e34147800231040f9803516a20ea430b84e7101e26d4082808d18ee01e43bd87730f5a204c1b790cf19221414789905f110632ba024c2c700d2012430b84e707521b544f6814707264064082843b087a3be45938dee828f0e4423f847b01e2438477c8b26809301240f98035020a01e406bcef90ef63cec06b833318f101260a38c43029616e4024414b82c6054c0e58c3103c2032445c4049a6de30ec0248c30828f01a40b181cb001602cc01c814702a605266218a0b1879051e0b181cb03e627240d883d318e503ae0b181cb186607cc6a989c8807317443708c33059a119401c406980361b9c291859c801701a400540cf87463dea034c069006a07f408580790ef63cec19580cf1df2035e5cf8c72819f01a401a81fd021601e43bd8f3b0656058c00082e1046101a63de80010566058c0e5815303e20cac0348c3b019e0cec4df80ed013501a661e8c4102a6072c1d4848500d230d429d80eb0c2e310c1ff833b01ad03ae4e489e1141246a42ac84df04c609bc7c840cf8c2e08144e4409b800202cc04d80eb028e32bc26583cf079a033a0a3c0b30002026c075814718761bcc26583a90291051e03580010166026c07583c7028e32ac37984cb02930ffc0a491cf079e266a0a4c3cf155d051e059809b0002170c07583c703be052403284d71e5e1dec79d881f248a051c379872b0aca0ffc1e68ad2829302cc04d80010b7203ac1e381df00ee1de43d084a5011a4b840a340eb997a310c2058c78813702cc2dc8001079a0f3c9b780650136135c067c97f239e2a5204dc001016616e49b78901079a01ac65b8cbd019e026c0b040b380d6000407580f901da02ca07cc33308ca32dc04d8cbc81db03c4076810900c903b69b785bf03f102ce07583a501da26d40ef800100d603e421c936f006e0afc2de85bf029248cc0598c23136e473c5548ab10e461acc65b40f981da0004035806501f232dc65e809b142903e622e84d7239e265a076c0eb000201ac270806501da30f4621867b0666042407c8149956a473c4d440ed800203ac270806503be043479787790f42471407640f99d9e3dca076c0eb000213840358cb7197a026c2328a1481d700040758cbd00d632dc05c84c501360db40758c4300d632dc0008cbd019e02e426280f9075213b41e581490b7a05f41c982f708da04140764149a28a3df48b488fa81f3000465e806b196e3b34704868b1d92098c1308c79268e087c109848b079629e2075c333000201ac1d483ff01d613747b98aa881d73b3c19d8f0f05de3a2c26e870b01cf0f2c47d40cf8676026e1018c79058a31a204cc10d12da118a000c06b0c16167c06785cd0b9205f40008099020a026c123886f151e2c04073891912b60dbc298834504da0d6407540cf80d6000482e8099020a026c123886f0c16167c54780cf16024dbc4eb811f01ce24644ad935d06de0d141368359039603ae32089f081cf0f2c24e849b216e3bca067c0cf0dc21abc03580010132041404d886f0c16167c5478b0101d6109c07385c701f20cf412f90a681f30414437860b0b3e2a3c97682af0dba253a073c2470c1624ac10181cb057a328c14f89af089d033e0008099020a026c305846512ed026e82e886f0b3e182c272882b0e061df4281807f16024dbc36b84af14e2047c1d68f9320da35642b8409980024174046886f0c16167c5478b1707264db461c84d101f20264272882b0e061df485485030136171c36b8c3113ae25ac619409980024174046936d187203e40358c3d0b3e182c1238c43066619ec55a89a906760bc48e785cc80d701ac1ba91a500d601a40358ba706ea01449c280990a9a222410f806b06ea42dc30a8ba709c240c46e48370818b0ea41c9406b8296052407384e109ca) (ReplayFast.packedGroup 6 0x3600a91a5000e0e941e884b714a2003400a800b000e38440248c610666441c0828fec80930fc4005400d802a002c03680071952324c79783410ef61dcc3bb8eb50f0238440248035061e44fc3e5808d0706003409a875d18f1005600a803989a224540034015812200540058007074a328c04c8057079a0dbc01c8703020a31bc03b85970ef62b447968f3b18c24a8474e803d0d5e141409e88410ea20b2c03f9395012500e66518007135e32a4199867b15523b3c01c40579946001c41589b5135e32a419980568133001c27283cb0132363c764834a81330244651800709ca32a433d84b70071024600a800709c20e9404880991ef5024600a800726de16940348037087213841d28001013601d42f18019095626040968fcb02560324048409b802a001c9b785a500d200dc21c84e100160e941e880c9013611f41a2899f04be09ac5a081cd03a1026e9b7858f087213841d280f100ee1dec796809b21ea3e2405285f902fd029600e836107dd026e27083a508723d6c03d8135023602441a38f4314c50246270908505f20ad2034c00709c2184497387ed00fe0d7c03489928093002c634906318c100560248015000e002c01989fd020a1ddc3bc8781102e1e847258cbd012202340478e190f960fa403286d92109024600384e52196203c1fe895500c9005600580150136041403b877b1e7606dc3bc8eb90eee1e0442e931f0a0e07b432486af011a012415980070122032c032409180162a442c880908137002c00a8a910b220124159800700d61dec3bb87791e5a3cec42e87811d7216c42d781b70d5e1924283809b00ca024635a8033021a13443e583f308be08ec04884590706092c33591548137138496f406b93fa002a00ac00b091a2d0c59f800b0b2212142d885af0c9201ac082808d00ee1dec3bc885d1d6a31cc20581391df2444c33e82a305420ccc198800f002a056c0ac81bb01661ec441e87650fae46742028127016101ae00585910b62012415980d313fa04143bd8eb518e6017e20581391df2444c33e8331065247c40ac87b303750126024800b000e000425b84e109ca01941ab83088093002c0038001009201948fe8f2f0ef61dcc7968e9f00d607b43c892991f3a141438d8e3506de31ec09d904b00be0ff4865406b80ca3cbc3bd87e91e5a47f40058001196a32142ee817b06561afc16d92bb18ce06ac1228505007a0d72024c00b000e01248428d4b0d5e03c403b877b26de3cb49424049800e0e9400083f7020a01241e8836f1302082421c8877129e046c09a9159219501260008209019200047f988cc8017000463a8001000e002c04d861119721c540358cb3079a30fc5a58b47090a0794109804900a24e1429b80d918a60414052822b035a02cc42b87750f724e0403c40b388160ca419882130b32079492385d907061f943bd87731d6a3a648f1867d061a005444380db024e0972052c1e50f8e1f143ba88150fca491a024c599000232cc61f8049191d026e000806b1966001c00583cf079a32ec19984dd00af19ec02b8ecf152902661e6919b270a42dc2f485e11112129c53a406b800e002c0008c3f0c32183c65d8cb9066601aa00cc26504e209d44f78f26801700040058019197232ec1998c3f00d7102c63a40198002002c65c8c3f000e139400d8cb300d632942688ac706de0062035c001001632e400d8cb3000e30fc9b78a510b1e0dbc6478043809231d200cc019191d006e70980068017001c0058e13000230fc0038cbb0086138465281130035010e00584fd000d006e0c7911c801700046598b49000e002c00d8043133e352c0348cbb006e137433d803880d302fc852811a8087000465284d1187e044c00d8007132e010c38180bf18a6047c63a842f03ca02640de86af05da1d5a021c00109a232cc65d867b0952117200dc0011966001c27283cb029a32ea005c001000e0e94028926b06de29b44938a5107a203642508c530016047406a40198a760e7c1108c74801717bc15840018036006463b800118e2002c63c8c31000e01ac6398f350ef6207c405400b80322ca4593801b0016001c30b804300ca139c36a8121018a438423d4043800e185c00c8c310016010c0ef84370599010e00c800118e210a4618812f001700640058c588073015c21a40018032002c62c8019186200645938b2900d24dbc00090e121a1000600c8007007201ac6398c6b06560b34085800118f20cec07c867b008501a600c8039000e31ac085806918f20cbc04d833b059a4584818409b8136001a034c0070002019401c84e5019e0b34046842f025d00e60038203088600e400383a50032138421c936f0dc211ec7ad8b2721c100e60038001003201940358c7908aa31ca00cc0d70072001c05980bb0002019410181df00d200640528cae803334243bd8eb51e761dcc33e8019213e4a7c0294069800e02ec000806b188230ec0ff806881af00e400380b301760004032820301da035c619832b0136134430b84e5132e033c08f40d78072001c05980bb00020194101806b01da03e427280cf011a10bc0ef812e819f04d488a8c82816702cc05dc00b000e0004633803918c230bc36e8d090ef61ddc75a8781038a19f2059c039000e000403280bb016601ac61e80cf03fe30d2067c2130b3214ec0b640bb8166084c01c80070002)) (q (ReplayFast.packedGroup 6 0x3cb40018597001a165c00480330006002c046805700962ce465584e921fa318a004c089000230fc61881e7001e004c62180291872139c4078015001100a60058c3b097e022400180c911e9004e0008c3f1862165c0f3800b1876004c61c86b71efe213c75c81091f15004e0078001187e30c40f38003002603c40808333190e032401488cb119e0bac05188c88053069c17a88e68027003c0058c3b0666004c05b8c2c8027000461f8c3103ce000c64381190192226c0d3889c801f000461f8c3103ce002c61d82091866003c62186b9065a004c19d84cb020e26c451b84771459004e6198001187e310c35c81e7001630ec61c86e90852045425e889303b22882007c00f186600041048c3f1862079c0058c3b0112139c19584c5145a3fac469400f986600041048c3f1862079c0058c3b1872048c25f8952801b16bc2d885050d5e0d2c1e58ada801330b40058c3b0112000c0008c410b220e8400487950f1e3cb442e882f001a43dc8be836f14da141401e90b70a6e15bc2da83fd0bb6175c35792d90402083437784b7188622243aa80c1140d00360058c3b1e2630d2004cc2d00161a9c61d40058112000c0058caf0f221414165834b18c60de49928caa8007001c0068001000a000c95f8cb8800700142c783890016004c1aa800324020024226800d07d207ec2c885950b2632bc5a98b4f07520314200803300561294234847108de1dcc3bb8779020a31544c5898f1d321e0404791db1e16130c3ff8fdc800b004c004800d07d20004002837900520e740078cb9196a07ec200802b0ef63cb42d784c5008d003e009800506f20024000800f008632ca007c005001207ec01583790052004c3bd87731d6a3a7c8269041001e1a84639402b90f60022014c013001a002c0008cad195e00d465540058006004c004806d089a00341f4800b000200a46568caf03f600cc082887b1e9621ac3b987770ef219242828bd70f021e8471a81651c3200147258c63049203a2014c00b00260d5490084010192131448683cf1215004e0058013099203fc6464013800e000c1d1836f07ee00340058051216e104406086da8013002c61d84c5001a31041d080030f7a2c5c1fb80c9001230d41b790b707fa10443cb826504ea30b470283b08013000c3de83a9001a31040058c3b06aa1004900890b09ce310c1ff86f31225000e014800d18820fa40328001187e002c61d84bf0852042422f8821104a004c3c087cb000600248ff4029801a00a40868064805300a401581fb001a019400583e90a8a038c0058089001a3844418804880570fa400d802a809332ac64680358fe631c2014c00d00ca002c0008cb90a5632ba006c007074e00340058029009200d430784fd06f2384423483930b4a016c4768b3925ca04140668b1e80b7099c13b81c70b1501260648007074e0034005800116922d3465689d10ff2131408288a4806b003401a825f04d62c9c0e6810513e6383a01ac00d00360fa4024803480af1a9c046404b801648f45978f1316790126014800d000e0e9c1f4800b009648f45a28b2f16522cf41ce8401098a27f408280471c1d00d6082808d12e601da014c00d00360fa40158029006a15140248057162a1dea02bc00d003621ea024c4c5001a006c1f4800b01ea00ac003850f18c23b1c1b78c8b073a100443d80478ee61ddc74f8817218100d6003800b12ca3282014c00d07d2006c0158007001613f470884b7008e2cdc59d8ca101c2318c797810d085e10b4215803500521dec3bc811724d2055475a8eb90a16144c840912308ce188c1088612808f002c003854924023844307800d07d2006c00085450772322a015c00b000232b42a28ca48053006c0058c710a8a31ba00dc00103ca07ec63a400d801630ec00d8c39000230fc3de83e9001a152461a8c3100e2165c084810e801b1ef40068c430c22002c61d801b187212e40148c352402011a014c001187e30f43de800d188618440058c3b162e2c6c028836f14da42dc781900107b603040bf820d0be630c4062859703ce0edc617803d12be38d4014844902ee094c616400d800230fc00d8c39001630ec1f4800d1669006e3de83a9001630ec58b8b1b0ff2298c02584fd185a30f400a8c431b1e130c33d80f3133100563de8c2d001630ec8a1836f020203f2006c6b713d5002e003800d162e00e461c84e10016267c0058007001a00e461c84e1210a13f461e8069188647d426e867b0192245a005c00d18620054620800b000e384404b8c3d0fe630d200ac00d188230bc163800d001630bc0fa8007007230e427080010036310c06484dd040e234a006c00b03f6001c00683790029006612b8f92801b005400383a5001a13947ec400d801a00ac00a80070c1e01d400583a520c60194270843926de0afc00c858f00d61dec3bc8f2d1e761e842d886af210a308c7e580f100a20252015c00d001600ac2468007074a003403a843909c2006400a860f057e2d645aa8cbd0aba002c24285b30d5e42146118fcb01e24e1429b8c7900ee1dec75a885d1e764a7c02f867d02b202ca015c015000e183c65e8065021a38446348ef918f1003600a800b000e0e941e88a51096e0034032810d1e5e1dec3bc8f2d0f42012465e87910a0a272c1a5801f00560fa406485ad00b6037c213808d103a2352024d0630015) (ReplayFast.packedGroup 6 0x476401289f5004e061c0074027800a005c30884fd004a4e7414987570dfa097c32a89f522860d1c7fa80c923b219c41038027144e4b3c32183dd0bf223cc461822510c500967fa801709fa0b2c103800f8396003a002c01709fa3fd4000800513f221f4766824700e1001600b800d1fea00ec00280251602182c2cf808b099a0324508402580760014046802500523fd40648076800b0ea434e8017001a01441b790f7000a24644214025809a00ec00b84fd001a3fd41d48025079a0232012c69d035219cc36f8edf010640dc042826904c22c9400e802506a601640c5818905ea08240458fde80b300741a98059040e2c042cf808b0bf5016632d892b16561b8c4e887d4809b00ec00b84fd001a0cec78782eb00b20bbc3998581008e02341e680fb14ae061c5f9404786de43dc80090b68077005c006808900760dbc9c290f7216e26d42f390011e1e013201dc0890076005c27e800d1fea0ea404683cd116201942c080fb008e40dc0488bf3040e295a048c581008e0cf412f8f0f258e00f41658b6b030e057c27f91cf11da123c2518102808f0c5418c80471ec9023e0ce80fa811b005c0068ff50696480406488f6811300ec00b84fd1fea032401480771c6a2e8203bc00d0172005c27e8ff500020dbc1e68f950ed21d9c3ba8e9f00ee01ac29b8edd1a2e27f4724407797be391a014c00d0172005c27e8ff5000236840dc8e351a760dbc0144061898a19e202bcda10001005e02b801708ea018200bcff500ae048c4e1807706f2384400b407d97e627a203bcff500ee01f40e5400f97e60324007800080fb0f2c71a40779fea032402b81231386000403b83cb069d01de01e8071840e01b65f9800e80af01840368ff500ae0de4708859f002f2fcc103801680af015c036859f0c2200341e58ff509ce38d41038bf30396251c66484a3228a1d34146873f060901b602b84e70c2203141ee83cb091245d41fd86630caa38d43088ff500da160c2c6820717e6152c0e3828f060a027a036c0c90396451425188a880d7247448f855f1235015e1e7805700c30f2c1a540578752015c317863b0c6e23b4068405780d600347fa83a909da0fe402b83791c22016c3fc825f04d6071c980405780c2363c03287f9047a08fc12f8269067a40dc13581cd13b2015a032c267015e195c032406b9602167c23485fa801b0034270801280d3097c0e6928680cb19d4339848f1246309202bc941040e0bfc408400d9fea13f402b82cb0192004c0068d4b210a4db408d86d923ea0be45f982b480af015c1b783a9068e004c4cf843904da19047a1807b0959017e1d486110e0604f403e807f096212bc1c880bd1f190166495860b0b3e0bbc2e44057869626d403a899f0025013e6e48fda809b1af402687230e3a1ca455f404d809a1c843938b0c809b2aec38c8abc809728fc50f8a45148628ec51e848718c901267029000808f16940634043923e0a04474403f84ca41ea01cc3b50dfa169c300403599b233743328cde8067344471d932f1c6500ae73c8d391b723912014cdb91c8d008e20b88be8037231420e88c08027004c04380c9023a24c44334013848600340438011019227ec80d8013024500562828afe802700340088135076623e425b8c830506004c1e6836f116a02f40a0871111e5004e45688fb028223ac39c8eea8023111406281350766432c25a809309ca0c7c30e400d800e021c0068445018a03242fc8c830bca039a007cda11171003609a83b3010a008c80d8007001e048c1d982d9026a0214011901b01ba03c4003803f004a00740078087000202fc82e84451eba090c15382e301921ed400690cb096e00445f981c303064b240d58015005e01643b687a10026053c0f3833319f10056000802d2045004600390cb079e0f2c520400d826a090c1d984451eba0b6415387b5000e0214011901b05c603142d2804f004a0074444905d001a320c1e583cf0bfa155c0e18bf31481003609a83b3010a01344448f930c563f2c12184451eba0b6415387b50046406c17382df05c6001c06e80f1007e009400e800f010e02fc82e849f0bc600340e18bf31abd003606480010d060a6c0d5800d00223e543b4876d0eea1e8400990eb116239da009c1ef1a51004678f81e719de004467c400f888a090c09a83b309c2470488490cb109217e42d282d9018604b2006c0c90569002e0fd89cc801315c409f88b3028622aa002cbb506ce0da4422854f11d9000e32886888003002400d92050012001401c8033000231bc2cb801b00063cb4005800d18c1002e044800309d249a40058ca2801b2fbc165400b8a0a0de41a54001800a002400d800b000232b49978ca4800b0024019801b00160004006810500f21dec796800f000a32b2007c0090066006c044810500f21de43d080c90006000400a843f098a3d1c0078012802b002400d88690119003e273800e801b003400480330036041403c87790f4200540058e4b1961005600481050066006c03c87790f4203240068003001621a4088843f098a3d1c009c14f024a11949248c8702320b9444d400d81121844006400f901e415a006c089001200cc00d810500f21dcc74c800b0002003465680570102203c1e0400d8112139c064800b001a3fbc638400d801202241d484e71ff200cc00d810500f21dcc4098e990ef6))) (q (q (ReplayFast.packedGroup 6 0x2062008c1f507520de496e80030a0a021c00081af001e00c411883331a821eac67c400f80621f1c3e487a91045003600480030a4a0de40438001075234a496e80c91a7e13740318d3119fa344c40193851a7a0ffc2b9856d141900260048087000200b400185251c22141400789d51b56041403c81af0019003e04380030a4a00040168e1106f20ea496e800f1b7e0ccc26e8105029e1e743ba8968801f021c0018015000100363bd92630eed00267088379010e0004001850515321ddc3bc88810f4200248d2800d25ce00b457f8a2f1b360414725400d805a2bfc5178d928013021c0008a990ef21e840018505001638441bc83a915fe36b408292dd1c963702002c03d247a0dbc85b82410155000e00280031fea032400683e905960d2c87b81cb0796003c00d8011008a0022008c013210a352c01b8acf0db23eba007c00d07d20b2c0028ff500ad00367fa80c9000a000400682cb0396368445e400d802e003400784e1075210e47ad8ff501920014001801d0022072c00f826d04be19049ce8020803f08bc5f98207117100461fc83f709c20ea415284391eb600140018ff5007a009c09490df002243d403d8137013a4b3a00ec3f907ee0a9421c8f5b26de06ac02b803d13b222ec094822f21be08244ed815f1a8e42e200bc00d001e13841d484391eb64dbc7fa8005000600041b7938521ee025c76990e103962fcc1038da11381003e0028003001e015487b804723063814444400f801a3fd40648005000600040078017130a3fd40028003000238fc71d8f191ba1005e0168cfd145e1da43ba806f00a6005c0158de90b320794109810514a5005e517876d10361da43bf81b91fa620e4740880f1c3235d2007c0c90002003c68880611a5d003e7e187671d3e003c4c28d0e801f2f7c9188d32801b3fd40008013001a0014001800f098a26cc26880a6801f3fd448a400d800a000c1d4836f01de0152002cff506f2001430c9186800b3fd41bc8e11139600741d4800d010a032400f834b0006003c1ff8017000a460c011847311ed008e1bc8ff51c22032401188cd17e618542e8402386f20d2c00b83f907ee38447fa83a9040e0814885861526ca11d402d83bd208d00163389035270e0a5c149826504be098401f9001094a43845f98207000a29cc8718b2b08ea012a002c0c9016a02a446588d111b6234c3908004802f0ea4001800f06f20d2c276910b002e0de400784ed07520d2c88580031396007400680851fea03240148023023a039489c402989da24c4098900111ed008e1bc8ff50fb9003e00983a91fea03241bc8e1109c2442c03e400d86f2000c1d4807f001e4b7400691c105063382006c3a906f2003c96e834b004600a401c83cf08d24bfc006403980463fd40648379069648041d4800f25ba000c94685c480530ea41bc800f25ba0d2c0018e89001a01d430a83cf0052098c0cc93870b1100a61d48379001e4b741a583f907ee01fc4e5801f1c22000c7fa80290c862edc2f7869d125a081c4268621043d00a613381c721d9008e0018e05008d003e1bc834b1c22000c7fa86290026003c1e784ed00463a240d290b7008e4e5413281c70b19008e2c3858303321a040e3400f80260de41a58e1100063fd41d4910b136a003c00bc6550de9003e314804904663a240278588801b161c2c18297270d002646080231179001624380b88007005c0068ff5000a450c1b78003001e002401480c9003622f2014d2010192008645f88c508362302004c009001e000c00b800522860dbc30884fd001a3fd400083a903963df405784b3007a0b2c1f4802100ba009c4768f9500d61da402684a323b9009e13580688043450c3088eff011e16943ad80c508de18a2004c0090006005c002914306de184427e8ff50752077c01081cb164a02bc01e83810566009c27f819d01ed009e0e5803d030a0b2c7be84b3015e2c9401380f70332065c01c85ff07be16940c8402782c61c540b8806b008500860048bf3002e13f400286110006450c1b78009004e13fc247802106a60fa40068ff500520002007c0090006005c002914306de184427e800d1fea00040d5800f004e008427f8353091e0fa402b80298052013401680251ed64094735402783be4e345f9402583f6390a007c1ab002e00148a1836f09fa00347fa8001001e00940148056804b01040dc8032801f06ac0048003002e00148a1836f0c2213f40068ff500020ea40078153007a0b2c4ec83e9005214bc012803b13da055c013804d9a4e34bc68884d10cf100ee34e84cf05de4642012c1ab02a62764165875b25d21d6434e84cf004a1c148ba83dd01920e4c96485f10f6a123c0928d271a5e0f24688402993b20b2c00180050c22005c1d48eed07ee00a43ad92e908de3f42014c03d0012001401486d91dee0d72014c2cb07ee276401e8009000600143088017075227b43a888ed0dfa057c45d91e10315009e24784ff16d606848028c12804b06ac2fb85f90bea015c16589d9099e4a941ee86c8801f28940004009800a04cc00286110b3e2c0429c81668007005c002914306de13f48ec8003015a1b3c396890f046e04cc27f93748007003400b800509fa47647fa80010192003c328890f004a081c165865100061d0410482f90db20b941fd8a47007e0022012c18700d9003e7fa801709fa) (ReplayFast.packedGroup 4 0x1404b400980061494708808700021414004800d005a043487487790f42392c57f800b1b7e384c1ca8db08017021c00080030a0a00340048aff005a43a43bc87a1021a392c708800b001e00444018dc11c2636ca008c0870002000c282800d00122bfc01690e90ef21e840868e4b204a38446cd8e131b29003e006839500110036004844d00060de41d4800f001a4e142b683d1002613b2006c009089a004c0018529075200242268525001e1b8c2688087000200340d7803106f213b440c89b509fa15ec2be83ff0dc9003e00a8379001a003c9c28e1307523fe438a8009010e00040d7844d000614942948505019200441fd90ad07ba0f7c698853d0ed607d4084895d0f3e233440e889e802b0de404380090192180a008c1af1a26343c0fa83f30ab5003e001857306f2021c00081af010e4852006c009089a000c2928e1106f2338c0068ce71c26337c214800f10064e1467285370a6a3352007ce11010e00d4000400d8012384426880030a4a338c226852906f20ea438a83330d6e1b8c439808712421b2c55b40099c220de404383a90012003466e92dd01922634673400d810e00040d7800d03ea00241bc80030a0a03240079245002234b430c88fa8023021c00081af03ea000c282800f248a00c41bc83a925ba004430791a514a2)) (q (ReplayFast.packedGroup 3 0x1404380010012000c29885210a6600f400583a917122e34688802f020e28ac67e8a2f1a5e1db427087a1054a05140338f5121be049469d80a1095a0064272805e8017021c000800d0372002a006c003001a14c4290803d010e000401680090752003c002801109c24dbc21c82a50b1e3d6c82c8e4317d2009489090df1d2e0fba008c105010e00040168073001a003c0028009000614c40438001005a1ddc3bc88810f4228bc71d80251c9602044348e471bea203c6ad400f800600342988087000200b400484a3000a004c0398777110228bc0128032801b002c043800100123682005c0870002400c79a40058012) (q (ReplayFast.packedGroup 2 0xf428285670ad623e429b841d14da10944be834c8017001404380010372211a002c00b001200340028d10801b0034004800b1a4e021c00080130cca34ba006c0030a42021c000800b00120ea4002800d17122e346888d03005e33f45178d2f0eda138415287a121be42146a586d901e2392c69d400d8656) (ReplayFast.packedGroup 1 0x1c00480870002000c6d081cb10b5000e04380c910b2000c005857f010e00247be8001000a3f0c3b787610372)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30406 : (runProg 6 (evenMask 217) (s30406,get4 s30406 0) p30406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h36 h38 h44 h56 h70 h71 h72 h74 h80 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s30406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1115,Z5400,Z1115,Z1115⟩,⟨(R u44 Z2175 44),Z6613,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2856,Z7708,Z2856,Z2856⟩⟩,⟨⟨(R u72 (R u71 Z335 71) 72),Z3880,(R u72 (R u71 Z335 71) 72),(R u72 (R u71 Z335 71) 72)⟩,⟨(R u27 Z1398 27),Z5606,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2380 u102 102),Z6835,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3096,Z7848,Z3096,Z3096⟩⟩,⟨⟨Z679,(R Z5022 u12 12),Z679,Z679⟩,⟨Z1550,(R Z5853 u56 56),Z1550,Z1550⟩,⟨(R u121 Z2532 121),(R Z6987 u70 70),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3241⟩,⟨⟨Z926,(R Z5152 u36 36),Z926,Z926⟩,⟨(R u37 Z1878 37),(R Z6082 u70 70),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2690,(R Z7497 u85 85),Z2690,Z2690⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3742,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1202 24),Z5435,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),Z6690,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,⟨(R Z2911 u88 88),Z7731,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u10 Z469 10),(R Z4912 u12 12),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1461,Z5725,Z1461,Z1461⟩,⟨Z2415,Z6869,Z2415,Z2415⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z5052 u12 12) u56 56),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R u91 Z1596 91),Z5967,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u98 Z2577 98),(R Z7014 u70 70),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3274⟩,⟨⟨(R u91 Z977 91),Z5180,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),Z6258,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2732 101),Z7542,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3787,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5469 u36 36) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6729 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2944 121),Z7790,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4945 u12 12),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1507,(R Z5761 u36 36),Z1507,Z1507⟩,⟨(R u44 Z2440 44),(R (R Z6919 u70 70) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3180⟩,⟨⟨(R u16 Z787 16),Z5089,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6014,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2619,(R Z7036 u70 70),Z2619,Z2619⟩,Z3303⟩,⟨⟨Z1029,(R Z5317 u36 36),Z1029,Z1029⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z6426 u85 85),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2790,Z7566,Z2790,Z2790⟩,Z3539⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3830,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R u91 Z1379 91),Z5508,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2352,Z6800,Z2352,Z2352⟩,⟨(R u121 Z2981 121),Z7813,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z645,(R Z4971 u12 12),Z645,Z645⟩,⟨Z1533,(R Z5819 u56 56),Z1533,Z1533⟩,⟨Z2463,(R Z6955 u70 70),Z2463,Z2463⟩,Z3204⟩,⟨⟨(R Z878 u85 85),Z5120,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1800,(R Z6047 u70 70),Z1800,Z1800⟩,⟨Z2651,Z7369,Z2651,Z2651⟩,Z3326⟩,⟨⟨(R u24 Z1096 24),(R Z5369 u56 56),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u121 Z2102 121),Z6570,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2833,(R Z7611 u85 85),Z2833,Z2833⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z5408 u56 56),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨Z2207,Z6617,Z2207,Z2207⟩,⟨Z2887,Z7718,Z2887,Z2887⟩⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),Z3891,(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88)⟩,⟨(R u91 Z1422 91),(R Z5634 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,Z6848,Z2389,Z2389⟩,(R Z3102 u108 108)⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R Z5028 u12 12),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u27 Z1560 27),(R Z5870 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2545,(R Z6991 u70 70),Z2545,Z2545⟩,Z3251⟩,⟨⟨Z932,Z5159,Z932,Z932⟩,⟨(R u37 Z1885 37),(R Z6086 u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2697,Z7517,Z2697,Z2697⟩,Z3425⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3747,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5452,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u37 Z2278 37),Z6706,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2932 121),Z7772,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u10 Z482 10) u12 12),(R (R Z4917 u12 12) u56 56),(R (R u10 Z482 10) u12 12),(R (R u10 Z482 10) u12 12)⟩,⟨Z1483,(R Z5734 u56 56),Z1483,Z1483⟩,⟨Z2424,Z6873,Z2424,Z2424⟩,(R u121 Z3149 121)⟩,⟨⟨(R u16 Z728 16),Z5065,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5980 u85 85),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u98 Z2581 98),(R Z7024 u70 70),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3283⟩,⟨⟨Z985,(R Z5187 u56 56),Z985,Z985⟩,⟨(R u101 (R u71 Z1988 71) 101),Z6368,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨(R Z2748 u85 85),Z7553,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3806,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u10 Z1324 10),(R Z5484 u56 56),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2322 101),Z6768,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2951 57),Z7795,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z4953 u12 12),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1511,(R Z5771 u36 36),Z1511,Z1511⟩,⟨(R u16 Z2444 16),(R Z6926 u70 70),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3188⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z5093,(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨(R u98 Z1754 98),Z6018,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2626,(R Z7324 u85 85),Z2626,Z2626⟩,Z3307⟩,⟨⟨(R Z1037 u88 88),(R Z5323 u56 56),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2054,(R Z6446 u85 85),Z2054,Z2054⟩,⟨(R Z2800 u102 102),(R Z7585 u85 85),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3547⟩⟩,⟨⟨⟨Z187,Z3839,Z187,Z187⟩,⟨(R u91 Z1383 91),Z5540,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2356,Z6805,Z2356,Z2356⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7817,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4987 u12 12) u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1537,(R Z5828 u56 56),Z1537,Z1537⟩,⟨(R Z2482 u108 108),(R (R Z6960 u70 70) u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3208⟩,⟨⟨Z905,(R Z5128 u36 36),Z905,Z905⟩,⟨(R Z1814 u97 97),(R Z6065 u70 70),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7374,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3352⟩,⟨⟨Z1101,(R Z5376 u36 36),Z1101,Z1101⟩,⟨Z2117,Z6586,Z2117,Z2117⟩,⟨Z2839,(R Z7623 u85 85),Z2839,Z2839⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1150 24),Z5416,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R Z2219 u108 108),Z6624,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2893,Z7722,Z2893,Z2893⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4355 u56 56),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1426 91),(R Z5670 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2403,Z6854,Z2403,Z2403⟩,(R u57 Z3110 57)⟩,⟨⟨(R u10 Z688 10),(R Z5034 u12 12),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1572 27),(R Z5879 u70 70),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2556,(R Z7005 u70 70),Z2556,Z2556⟩,Z3260⟩,⟨⟨(R u27 Z941 27),Z5171,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),(R Z6090 u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2703 37),Z7531,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3753,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5459,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u37 Z2287 37),(R (R Z6718 u70 70) u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2936 121),Z7782,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4929 u12 12),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1499 u85 85),(R Z5739 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,Z6877,Z2432,Z2432⟩,Z3160⟩,⟨⟨(R u71 Z761 71),Z5079,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5998,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u98 Z2586 98),(R Z7028 u70 70),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3293⟩,⟨⟨(R u24 Z1002 24),Z5191,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1998 101),Z6372,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7558,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3816,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1351,Z5493,Z1351,Z1351⟩,⟨Z2335,Z6775,Z2335,Z2335⟩,⟨(R u121 Z2973 121),Z7805,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z4958 u12 12),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1515,(R Z5776 u36 36),Z1515,Z1515⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z6930 u70 70),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3196⟩,⟨⟨Z830,Z5099,Z830,Z830⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6022,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2633,Z7348,Z2633,Z2633⟩,Z3311⟩,⟨⟨Z1044,Z5337,Z1044,Z1044⟩,⟨(R Z2058 u102 102),Z6503,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R Z2805 u102 102),(R Z7600 u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3566⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3859,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1388 91),(R Z5546 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2362,(R Z6813 u85 85),Z2362,Z2362⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7836,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z671,(R Z5005 u12 12),Z671,Z671⟩,⟨Z1542,(R Z5839 u56 56),Z1542,Z1542⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6966 u70 70) u85 85),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3214⟩,⟨⟨Z911,Z5139,Z911,Z911⟩,⟨(R u98 Z1847 98),(R Z6069 u70 70),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2676,Z7386,Z2676,Z2676⟩,Z3359⟩,⟨⟨(R u24 Z1106 24),Z5382,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u44 Z2129 44),Z6594,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2843,Z7699,Z2843,Z2843⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3727,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1174 u7 7),Z5424,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨(R u44 Z2226 44),Z6666,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2902,Z7726,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z447 65),(R Z4905 u12 12),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1430 91),(R Z5715 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2407,Z6859,Z2407,Z2407⟩,(R u57 Z3118 57)⟩,⟨⟨Z707,(R Z5041 u12 12),Z707,Z707⟩,⟨(R u91 Z1586 91),(R Z5955 u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u98 Z2570 98),(R Z7010 u70 70),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3267⟩,⟨⟨(R u91 Z967 91),Z5175,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1960 37),(R Z6094 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2716 37),Z7536,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5463,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2304 101),(R Z6725 u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2940 121),Z7786,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4937 u12 12),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1503,(R Z5749 u56 56),Z1503,Z1503⟩,⟨(R u44 Z2436 44),Z6881,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3173⟩,⟨⟨(R u71 Z770 71),Z5083,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1654 u88 88),Z6010,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2597,(R Z7032 u70 70),Z2597,Z2597⟩,Z3299⟩,⟨⟨(R u24 Z1008 24),(R Z5218 u56 56),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6414 u85 85),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2783,Z7562,Z2783,Z2783⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3821,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1357 u74 74),(R Z5504 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2345,(R Z6793 u85 85),Z2345,Z2345⟩,⟨(R u121 Z2977 121),Z7809,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z634,(R Z4964 u12 12),Z634,Z634⟩,⟨Z1524,(R (R Z5783 u36 36) u56 56),Z1524,Z1524⟩,⟨(R u44 Z2452 44),(R Z6950 u70 70),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3200⟩,⟨⟨(R u1 Z842 1),(R Z5111 u56 56),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R Z1787 u36 36),Z6027,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,Z7365,Z2645,Z2645⟩,Z3315⟩,⟨⟨Z1065,(R Z5363 u36 36),Z1065,Z1065⟩,⟨Z2086,Z6522,Z2086,Z2086⟩,⟨(R Z2828 u56 56),(R Z7607 u85 85),(R Z2828 u56 56),(R Z2828 u56 56)⟩,Z3574⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3873,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1392 91),(R Z5568 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2374,(R Z6817 u85 85),Z2374,Z2374⟩,⟨Z3052,Z7844,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z675 16),(R (R Z5014 u12 12) u36 36),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1546,(R Z5849 u56 56),Z1546,Z1546⟩,⟨(R u121 Z2519 121),(R (R Z6970 u70 70) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3234⟩,⟨⟨Z918,Z5145,Z918,Z918⟩,⟨(R u98 Z1856 98),(R Z6077 u70 70),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2681,Z7395,Z2681,Z2681⟩,Z3376⟩,⟨⟨(R u24 Z1110 24),Z5390,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u98 Z2160 98),Z6609,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2852,Z7703,Z2852,Z2852⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1139,Z5401,Z1139,Z1139⟩,⟨(R u44 Z2179 44),Z6614,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2857,Z7709,Z2857,Z2857⟩⟩,⟨⟨(R u72 (R u71 Z336 71) 72),Z3881,(R u72 (R u71 Z336 71) 72),(R u72 (R u71 Z336 71) 72)⟩,⟨(R u27 Z1399 27),(R (R Z5613 u36 36) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2381 u102 102),Z6836,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3099 u108 108),Z7849,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z680,(R (R Z5025 u12 12) u56 56),Z680,Z680⟩,⟨Z1551,(R Z5857 u56 56),Z1551,Z1551⟩,⟨(R Z2537 u97 97),(R Z6988 u70 70),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3245⟩,⟨⟨Z929,(R (R Z5153 u36 36) u56 56),Z929,Z929⟩,⟨(R u37 Z1879 37),(R Z6083 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2694,(R Z7498 u85 85),Z2694,Z2694⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3743,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1203 24),(R Z5439 u56 56),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 (R (R Z2248 u12 12) u36 36) 44),Z6694,(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u44 (R (R Z2248 u12 12) u36 36) 44)⟩,⟨(R u57 Z2929 57),Z7732,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z478 10),(R Z4913 u12 12),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1467,Z5727,Z1467,Z1467⟩,⟨Z2416,Z6870,Z2416,Z2416⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u80 80),(R (R Z5053 u12 12) u56 56),(R (R (R Z723 u70 70) u74 74) u80 80),(R (R (R Z723 u70 70) u74 74) u80 80)⟩,⟨(R u91 Z1597 91),Z5968,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2578,(R Z7015 u70 70),Z2578,Z2578⟩,Z3276⟩,⟨⟨(R u91 Z979 91),Z5181,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1985 101),Z6262,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u101 Z2734 101),Z7543,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3792,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5471 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6730 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2945 121),Z7791,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4948 u12 12) u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1508,(R Z5763 u36 36),Z1508,Z1508⟩,⟨(R u44 Z2441 44),(R Z6921 u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3181⟩,⟨⟨(R u16 Z793 16),Z5090,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6015,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2620,Z7311,Z2620,Z2620⟩,Z3304⟩,⟨⟨Z1030,Z5319,Z1030,Z1030⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6434 u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2792,(R Z7579 u85 85),Z2792,Z2792⟩,Z3543⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3833,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1380 91),(R Z5511 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),Z6801,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2982 121),Z7814,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z647,(R (R Z4975 u12 12) u56 56),Z647,Z647⟩,⟨Z1534,Z5820,Z1534,Z1534⟩,⟨Z2464,(R Z6956 u70 70),Z2464,Z2464⟩,Z3205⟩,⟨⟨Z883,(R Z5123 u56 56),Z883,Z883⟩,⟨Z1811,(R Z6048 u70 70),Z1811,Z1811⟩,⟨Z2656,Z7371,Z2656,Z2656⟩,Z3339⟩,⟨⟨(R u24 Z1097 24),Z5370,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u121 Z2106 121),Z6572,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2834,(R Z7618 u85 85),Z2834,Z2834⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5412 u56 56),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2209,Z6618,Z2209,Z2209⟩,⟨Z2888,Z7719,Z2888,Z2888⟩⟩,⟨⟨Z406,(R Z4299 u56 56),Z406,Z406⟩,⟨(R u91 Z1423 91),(R Z5647 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z6850,Z2392,Z2392⟩,(R Z3103 u108 108)⟩,⟨⟨(R u16 Z685 16),(R Z5029 u12 12),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1564 27),(R Z5871 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2548,(R Z7001 u70 70),Z2548,Z2548⟩,Z3257⟩,⟨⟨Z933,Z5165,Z933,Z933⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6087 u70 70),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2698,Z7518,Z2698,Z2698⟩,Z3427⟩⟩,⟨⟨⟨Z35,Z3749,Z35,Z35⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z5454 u36 36),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u37 Z2281 37),Z6710,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2933 121),Z7773,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u10 Z483 10) u12 12),(R Z4926 u12 12),(R (R u10 Z483 10) u12 12),(R (R u10 Z483 10) u12 12)⟩,⟨(R Z1494 u85 85),Z5735,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2429,Z6874,Z2429,Z2429⟩,(R u121 Z3150 121)⟩,⟨⟨(R u16 Z731 16),Z5066,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5986,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u98 Z2583 98),(R Z7025 u70 70),(R u98 Z2583 98),(R u98 Z2583 98)⟩,(R Z3289 u56 56)⟩,⟨⟨Z989,(R Z5188 u56 56),Z989,Z989⟩,⟨(R u101 Z1995 101),Z6369,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2753,Z7554,Z2753,Z2753⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1329,Z5487,Z1329,Z1329⟩,⟨Z2325,Z6770,Z2325,Z2325⟩,⟨(R u57 Z2952 57),Z7796,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z4955 u12 12),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1512,(R Z5772 u36 36),Z1512,Z1512⟩,⟨(R u16 Z2445 16),(R Z6927 u70 70),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3192⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5094,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6019,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2627,Z7344,Z2627,Z2627⟩,Z3308⟩,⟨⟨(R Z1038 u88 88),Z5324,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u72 Z2055 72),Z6499,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R Z2802 u102 102),(R Z7587 u85 85),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3550⟩⟩,⟨⟨⟨Z191,Z3841,Z191,Z191⟩,⟨(R u91 Z1384 91),Z5541,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2358,(R Z6807 u85 85),Z2358,Z2358⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7833,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z5002 u12 12) u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1539,(R Z5832 u56 56),Z1539,Z1539⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6962 u70 70) u85 85),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3209⟩,⟨⟨Z906,Z5131,Z906,Z906⟩,⟨(R Z1815 u97 97),(R Z6066 u70 70),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7375,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3353⟩,⟨⟨Z1102,(R Z5377 u36 36),Z1102,Z1102⟩,⟨(R u44 Z2118 44),Z6588,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2840,(R Z7626 u85 85),Z2840,Z2840⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1152 24),Z5417,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2220 u108 108),Z6626,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2896,Z7723,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z417 1),Z4363,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1427 91),(R Z5689 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2404,Z6855,Z2404,Z2404⟩,(R u57 Z3111 57)⟩,⟨⟨(R u10 Z689 10),(R Z5035 u12 12),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1580 91),Z5922,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2559,(R Z7006 u70 70),Z2559,Z2559⟩,Z3262⟩,⟨⟨(R u27 Z945 27),Z5172,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R Z6091 u70 70),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨(R u37 Z2706 37),Z7533,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3446⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3754,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1254,(R Z5460 u56 56),Z1254,Z1254⟩,⟨(R u37 Z2290 37),(R Z6720 u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2937 121),Z7783,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4930 u12 12),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1500,(R Z5743 u56 56),Z1500,Z1500⟩,⟨Z2433,Z6878,Z2433,Z2433⟩,Z3161⟩,⟨⟨(R u71 Z764 71),Z5080,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z6000,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u98 Z2587 98),(R Z7029 u70 70),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3294⟩,⟨⟨Z1005,Z5192,Z1005,Z1005⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6386,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R Z2778 u38 38),Z7559,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1354 u74 74),Z5494,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2339,Z6776,Z2339,Z2339⟩,⟨(R u121 Z2974 121),Z7806,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z618,(R Z4959 u12 12),Z618,Z618⟩,⟨Z1517,(R Z5778 u36 36),Z1517,Z1517⟩,⟨Z2449,(R Z6931 u70 70),Z2449,Z2449⟩,Z3197⟩,⟨⟨(R u1 Z833 1),Z5100,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6023,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2641,Z7350,Z2641,Z2641⟩,Z3312⟩,⟨⟨Z1051,Z5338,Z1051,Z1051⟩,⟨(R u57 Z2070 57),Z6504,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2806,(R Z7602 u85 85),Z2806,Z2806⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3861,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1389 91),(R Z5548 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,(R Z6814 u85 85),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7839,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R (R Z5008 u12 12) u56 56),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1543,Z5841,Z1543,Z1543⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6967 u70 70) u85 85),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3219⟩,⟨⟨Z913,Z5141,Z913,Z913⟩,⟨(R u98 Z1848 98),(R Z6070 u70 70),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2677,Z7387,Z2677,Z2677⟩,Z3372⟩,⟨⟨(R u24 Z1107 24),Z5383,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6598,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2845,Z7700,Z2845,Z2845⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1193 71),Z5431,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 Z2229 44),Z6670,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2908 u88 88),Z7727,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4906 u12 12),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1446,Z5718,Z1446,Z1446⟩,⟨Z2409,Z6860,Z2409,Z2409⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u80 80),(R (R Z5043 u12 12) u56 56),(R (R (R Z718 u70 70) u74 74) u80 80),(R (R (R Z718 u70 70) u74 74) u80 80)⟩,⟨(R u91 Z1590 91),(R Z5956 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2571,(R Z7011 u70 70),Z2571,Z2571⟩,Z3268⟩,⟨⟨(R u91 Z970 91),Z5177,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1961 37),(R Z6095 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2720 37),Z7538,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3469⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3776,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5465 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2307 101),(R Z6726 u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2941 121),Z7787,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4942 u12 12) u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1504,Z5750,Z1504,Z1504⟩,⟨Z2437,Z6882,Z2437,Z2437⟩,Z3174⟩,⟨⟨(R Z773 u80 80),(R Z5084 u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6011,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2600,(R Z7033 u70 70),Z2600,Z2600⟩,Z3300⟩,⟨⟨Z1013,Z5221,Z1013,Z1013⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6416 u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2784,Z7563,Z2784,Z2784⟩,Z3521⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3823,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R Z1358 u74 74),(R Z5505 u56 56),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2348,Z6795,Z2348,Z2348⟩,⟨(R u121 Z2978 121),Z7810,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z640,(R Z4965 u12 12),Z640,Z640⟩,⟨Z1526,Z5796,Z1526,Z1526⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z6951 u70 70),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3201⟩,⟨⟨(R u1 Z849 1),Z5115,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R Z1788 u36 36),(R Z6040 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2646,Z7366,Z2646,Z2646⟩,Z3316⟩,⟨⟨Z1066,Z5364,Z1066,Z1066⟩,⟨(R u121 Z2093 121),Z6524,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2829 u56 56),(R Z7608 u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3575⟩⟩,⟨⟨⟨(R u72 (R u71 Z331 71) 72),Z3874,(R u72 (R u71 Z331 71) 72),(R u72 (R u71 Z331 71) 72)⟩,⟨(R u91 Z1393 91),Z5587,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2376 u102 102),Z6830,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u44 Z3069 44),Z7845,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u10 Z676 10),(R (R (R Z5017 u12 12) u36 36) u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1547,Z5850,Z1547,Z1547⟩,⟨(R u121 Z2523 121),(R Z6983 u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3237⟩,⟨⟨Z920,Z5146,Z920,Z920⟩,⟨(R u98 Z1857 98),(R Z6079 u70 70),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2684,(R Z7492 u85 85),Z2684,Z2684⟩,Z3378⟩,⟨⟨(R u24 Z1111 24),(R Z5393 u56 56),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6610,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2853,Z7704,Z2853,Z2853⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z5402,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2185,Z6615,Z2185,Z2185⟩,⟨Z2858,Z7710,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3882,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u27 Z1401 27),(R Z5615 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,Z6837,Z2382,Z2382⟩,⟨Z3100,Z7852,Z3100,Z3100⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R Z5026 u12 12),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1552,(R Z5863 u56 56),Z1552,Z1552⟩,⟨Z2541,(R Z6989 u70 70),Z2541,Z2541⟩,Z3246⟩,⟨⟨Z930,(R Z5154 u36 36),Z930,Z930⟩,⟨(R u37 Z1880 37),(R Z6084 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2695,Z7513,Z2695,Z2695⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3745,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1206 24),Z5441,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),Z6700,(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,⟨(R u121 Z2930 121),Z7770,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u10 Z480 10) u12 12),(R Z4914 u12 12),(R (R u10 Z480 10) u12 12),(R (R u10 Z480 10) u12 12)⟩,⟨Z1470,(R Z5728 u56 56),Z1470,Z1470⟩,⟨Z2420,Z6871,Z2420,Z2420⟩,(R u121 Z3143 121)⟩,⟨⟨Z724,(R Z5054 u12 12),Z724,Z724⟩,⟨(R u91 Z1598 91),Z5974,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2579 98),(R Z7022 u70 70),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3277⟩,⟨⟨(R u91 Z980 91),(R Z5183 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1986 101),Z6264,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u101 Z2738 101),Z7544,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3795,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1307,(R Z5472 u36 36),Z1307,Z1307⟩,⟨(R u101 Z2317 101),Z6765,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2947 57),Z7792,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z560,(R Z4949 u12 12),Z560,Z560⟩,⟨Z1509,(R (R Z5764 u36 36) u56 56),Z1509,Z1509⟩,⟨(R u44 (R u16 Z2442 16) 44),(R Z6923 u70 70),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3186⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z5091,(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u98 Z1752 98),Z6016,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2621,Z7312,Z2621,Z2621⟩,Z3305⟩,⟨⟨Z1031,Z5320,Z1031,Z1031⟩,⟨(R u72 Z2046 72),(R Z6438 u85 85),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2794,(R Z7580 u85 85),Z2794,Z2794⟩,Z3545⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3835,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1381 91),(R Z5532 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),Z6802,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z2998,Z7815,Z2998,Z2998⟩⟩,⟨⟨Z648,(R Z4976 u12 12),Z648,Z648⟩,⟨Z1535,Z5822,Z1535,Z1535⟩,⟨Z2469,(R Z6957 u70 70),Z2469,Z2469⟩,Z3206⟩,⟨⟨Z898,Z5125,Z898,Z898⟩,⟨(R Z1812 u97 97),(R (R Z6050 u70 70) u85 85),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2662,Z7372,Z2662,Z2662⟩,Z3341⟩,⟨⟨(R u24 Z1098 24),Z5372,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u121 Z2109 121),Z6582,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2836,(R Z7620 u85 85),Z2836,Z2836⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,(R Z5414 u56 56),Z1148,Z1148⟩,⟨Z2214,Z6619,Z2214,Z2214⟩,⟨Z2890,Z7720,Z2890,Z2890⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4341,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1424 91),Z5661,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2394,Z6851,Z2394,Z2394⟩,Z3105⟩,⟨⟨(R u16 Z686 16),(R (R Z5032 u12 12) u56 56),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1566 27),Z5872,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2552,(R Z7003 u70 70),Z2552,Z2552⟩,Z3258⟩,⟨⟨Z934,(R Z5168 u56 56),Z934,Z934⟩,⟨(R u101 Z1895 101),(R Z6088 u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2699,Z7519,Z2699,Z2699⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z5457,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u37 Z2284 37),(R Z6715 u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2934 121),Z7774,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z4927 u12 12) u36 36),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1495 u85 85),Z5736,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2430,Z6875,Z2430,Z2430⟩,Z3155⟩,⟨⟨(R u16 Z734 16),Z5072,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u24 Z1621 24),Z5994,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u98 Z2584 98),(R Z7026 u70 70),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3291⟩,⟨⟨(R u24 Z996 24),(R Z5189 u56 56),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u101 Z1996 101),Z6370,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7555,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3811,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1344,(R Z5490 u56 56),Z1344,Z1344⟩,⟨Z2329,Z6773,Z2329,Z2329⟩,⟨(R u57 Z2953 57),Z7803,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4956 u12 12) u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1513,(R Z5774 u36 36),Z1513,Z1513⟩,⟨(R u44 Z2446 44),(R Z6928 u70 70),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3194⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z5095,(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6020,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2630,Z7345,Z2630,Z2630⟩,Z3309⟩,⟨⟨(R Z1040 u88 88),(R Z5330 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u72 Z2056 72),Z6501,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R Z2803 u102 102),(R Z7597 u85 85),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3563⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3854,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1385 91),(R Z5544 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2359,(R Z6810 u85 85),Z2359,Z2359⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7834,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z669 u69 69),(R Z5003 u12 12),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1540,(R Z5833 u56 56),Z1540,Z1540⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6963 u70 70) u85 85),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3210⟩,⟨⟨Z908,Z5136,Z908,Z908⟩,⟨(R Z1817 u97 97),(R Z6067 u70 70),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2674,Z7376,Z2674,Z2674⟩,Z3355⟩,⟨⟨Z1104,(R (R Z5378 u36 36) u56 56),Z1104,Z1104⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6590,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨Z2841,(R Z7630 u85 85),Z2841,Z2841⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3701,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1155 24),Z5420,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2221 u108 108),Z6628,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2897,Z7724,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z424 1),(R Z4659 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1428 91),(R Z5710 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2405,Z6857,Z2405,Z2405⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z690 10),(R (R Z5038 u12 12) u56 56),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1584 91),(R Z5953 u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2565 u34 34),(R Z7007 u70 70),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3264⟩,⟨⟨(R u27 Z954 27),Z5173,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1958,(R Z6092 u70 70),Z1958,Z1958⟩,⟨(R u37 Z2708 37),Z7534,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3755,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5461,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6722 u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2938 121),Z7784,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4933 u12 12) u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1501,(R Z5747 u56 56),Z1501,Z1501⟩,⟨Z2434,Z6879,Z2434,Z2434⟩,Z3166⟩,⟨⟨(R u71 Z765 71),Z5081,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1636,Z6006,Z1636,Z1636⟩,⟨Z2589,(R Z7030 u70 70),Z2589,Z2589⟩,Z3295⟩,⟨⟨(R u24 Z1006 24),Z5214,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6388,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7560,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,Z5496,Z1355,Z1355⟩,⟨Z2341,Z6777,Z2341,Z2341⟩,⟨(R u121 Z2975 121),Z7807,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z621,(R (R Z4962 u12 12) u56 56),Z621,Z621⟩,⟨Z1518,(R (R Z5779 u36 36) u56 56),Z1518,Z1518⟩,⟨(R u16 Z2450 16),(R (R Z6946 u70 70) u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3198⟩,⟨⟨(R u1 Z836 1),Z5101,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1765,Z6025,Z1765,Z1765⟩,⟨Z2642,Z7362,Z2642,Z2642⟩,Z3313⟩,⟨⟨Z1057,Z5339,Z1057,Z1057⟩,⟨(R u57 Z2076 57),Z6514,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2819,(R Z7604 u85 85),Z2819,Z2819⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3866,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1390 91),(R Z5549 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,(R Z6815 u85 85),Z2368,Z2368⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7840,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z673 16),(R (R Z5012 u12 12) u36 36),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1544,(R Z5847 u56 56),Z1544,Z1544⟩,⟨(R u57 Z2490 57),(R (R Z6968 u70 70) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3232⟩,⟨⟨Z914,Z5143,Z914,Z914⟩,⟨Z1850,(R Z6071 u70 70),Z1850,Z1850⟩,⟨Z2679,Z7390,Z2679,Z2679⟩,Z3373⟩,⟨⟨(R u24 Z1108 24),Z5387,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6606,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨Z2847,Z7701,Z2847,Z2847⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1194 71),Z5432,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 Z2235 44),Z6686,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z2909 u88 88),Z7729,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4910 u12 12),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1447,Z5720,Z1447,Z1447⟩,⟨Z2411,Z6861,Z2411,Z2411⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u80 80),(R (R Z5047 u12 12) u56 56),(R (R (R Z719 u70 70) u74 74) u80 80),(R (R (R Z719 u70 70) u74 74) u80 80)⟩,⟨(R u91 Z1591 91),Z5965,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2573 98),(R Z7012 u70 70),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3270⟩,⟨⟨(R u91 Z971 91),Z5178,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1969 37),(R Z6096 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2722,Z7540,Z2722,Z2722⟩,Z3470⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3784,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5466 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6727 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2942 121),Z7788,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4943 u12 12),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1505,Z5751,Z1505,Z1505⟩,⟨Z2438,Z6883,Z2438,Z2438⟩,Z3175⟩,⟨⟨(R u16 Z780 16),Z5085,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6012,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2616,(R Z7034 u70 70),Z2616,Z2616⟩,Z3301⟩,⟨⟨Z1018,(R (R Z5273 u36 36) u56 56),Z1018,Z1018⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6418 u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2786,Z7564,Z2786,Z2786⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3824,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1377 27),Z5506,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),Z6797,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2979 121),Z7811,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z642,(R (R Z4969 u12 12) u36 36),Z642,Z642⟩,⟨Z1529,(R Z5798 u56 56),Z1529,Z1529⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6953 u70 70),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3202⟩,⟨⟨(R u65 Z859 65),Z5116,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1789 u36 36),(R Z6045 u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,Z7367,Z2647,Z2647⟩,Z3317⟩,⟨⟨Z1067,Z5365,Z1067,Z1067⟩,⟨(R u121 Z2096 121),Z6530,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2830 u56 56),(R Z7609 u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3579⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z3875,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨(R u27 Z1395 27),(R Z5588 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2377 u102 102),Z6833,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3074,Z7846,Z3074,Z3074⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z5018 u12 12) u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1548,Z5851,Z1548,Z1548⟩,⟨(R u121 Z2525 121),(R Z6984 u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3239⟩,⟨⟨Z922,(R Z5148 u36 36),Z922,Z922⟩,⟨(R u98 Z1860 98),(R Z6080 u70 70),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2686,(R Z7493 u85 85),Z2686,Z2686⟩,Z3380⟩,⟨⟨Z1112,Z5394,Z1112,Z1112⟩,⟨Z2170,Z6611,Z2170,Z2170⟩,⟨Z2854,Z7706,Z2854,Z2854⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R Z5404 u56 56),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨Z2188,Z6616,Z2188,Z2188⟩,⟨Z2886,Z7711,Z2886,Z2886⟩⟩,⟨⟨(R u72 (R u71 Z386 71) 72),Z3883,(R u72 (R u71 Z386 71) 72),(R u72 (R u71 Z386 71) 72)⟩,⟨(R u91 Z1421 91),(R Z5628 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,Z6838,Z2388,Z2388⟩,(R Z3101 u108 108)⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z5027 u12 12),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u27 Z1559 27),(R Z5869 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2542,(R Z6990 u70 70),Z2542,Z2542⟩,Z3247⟩,⟨⟨Z931,(R Z5155 u36 36),Z931,Z931⟩,⟨(R u37 Z1881 37),(R Z6085 u70 70),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2696,Z7514,Z2696,Z2696⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1212 24),Z5443,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2276,Z6702,Z2276,Z2276⟩,⟨(R u121 Z2931 121),Z7771,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u10 Z481 10) u12 12),(R Z4916 u12 12),(R (R u10 Z481 10) u12 12),(R (R u10 Z481 10) u12 12)⟩,⟨Z1476,Z5733,Z1476,Z1476⟩,⟨Z2421,Z6872,Z2421,Z2421⟩,(R u121 Z3144 121)⟩,⟨⟨(R u16 Z725 16),(R Z5055 u12 12),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1606,(R Z5978 u85 85),Z1606,Z1606⟩,⟨Z2580,(R Z7023 u70 70),Z2580,Z2580⟩,Z3280⟩,⟨⟨(R u91 Z982 91),Z5184,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1987 101),(R Z6350 u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u101 Z2740 101),Z7545,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u10 Z1321 10),Z5481,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u101 Z2320 101),(R Z6766 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2950 57),Z7793,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4952 u12 12),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1510,(R (R Z5770 u36 36) u56 56),Z1510,Z1510⟩,⟨Z2443,(R Z6924 u70 70),Z2443,Z2443⟩,Z3187⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R Z5092 u36 36),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u98 Z1753 98),Z6017,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2623,Z7316,Z2623,Z2623⟩,Z3306⟩,⟨⟨(R Z1036 u88 88),Z5321,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u72 Z2047 72),(R Z6442 u85 85),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2797,(R Z7583 u85 85),Z2797,Z2797⟩,Z3546⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3837,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1382 91),Z5535,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2355 u38 38),Z6804,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z2999,Z7816,Z2999,Z2999⟩⟩,⟨⟨(R Z665 u69 69),(R Z4980 u12 12),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1536,(R Z5824 u56 56),Z1536,Z1536⟩,⟨Z2475,(R Z6958 u70 70),Z2475,Z2475⟩,Z3207⟩,⟨⟨Z904,Z5127,Z904,Z904⟩,⟨(R Z1813 u97 97),(R (R Z6052 u70 70) u85 85),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7373,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3351⟩,⟨⟨(R u24 Z1099 24),(R Z5374 u36 36),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z2112 u97 97),Z6584,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2837,(R Z7621 u85 85),Z2837,Z2837⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3694,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z1149 24),Z5415,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2217 u108 108),Z6620,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2891,Z7721,Z2891,Z2891⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4353 u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1425 91),(R (R Z5668 u36 36) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,Z6853,Z2401,Z2401⟩,(R u57 Z3106 57)⟩,⟨⟨(R u16 Z687 16),(R Z5033 u12 12),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1571 27),(R Z5878 u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2554,(R Z7004 u70 70),Z2554,Z2554⟩,Z3259⟩,⟨⟨Z935,Z5170,Z935,Z935⟩,⟨(R u101 Z1896 101),(R Z6089 u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2700,Z7521,Z2700,Z2700⟩,Z3443⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3752,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5458,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u37 Z2285 37),(R Z6717 u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2935 121),Z7775,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u10 Z485 10) u12 12),(R Z4928 u12 12),(R (R u10 Z485 10) u12 12),(R (R u10 Z485 10) u12 12)⟩,⟨(R Z1498 u85 85),Z5737,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2431,Z6876,Z2431,Z2431⟩,Z3158⟩,⟨⟨(R Z750 u7 7),(R Z5078 u36 36),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u16 Z1622 16),Z5996,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2585,(R Z7027 u70 70),Z2585,Z2585⟩,Z3292⟩,⟨⟨(R u24 Z1001 24),Z5190,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6371,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7557,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3496⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3814,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1348,Z5491,Z1348,Z1348⟩,⟨Z2332,Z6774,Z2332,Z2332⟩,⟨(R u57 Z2955 57),Z7804,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4957 u12 12),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1514,(R (R Z5775 u36 36) u56 56),Z1514,Z1514⟩,⟨(R u44 Z2447 44),(R Z6929 u70 70),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3195⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z5098 u56 56),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6021,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2632,Z7347,Z2632,Z2632⟩,Z3310⟩,⟨⟨(R Z1041 u88 88),Z5333,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u72 Z2057 72),Z6502,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R Z2804 u102 102),(R Z7599 u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3564⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3858,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1387 91),(R Z5545 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2361,(R Z6812 u85 85),Z2361,Z2361⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7835,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z5004 u12 12),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1541,(R Z5834 u56 56),Z1541,Z1541⟩,⟨(R Z2485 u80 80),(R (R Z6965 u70 70) u85 85),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3211⟩,⟨⟨Z909,(R Z5138 u36 36),Z909,Z909⟩,⟨(R u98 Z1845 98),(R Z6068 u70 70),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2675,Z7384,Z2675,Z2675⟩,Z3357⟩,⟨⟨Z1105,(R Z5379 u36 36),Z1105,Z1105⟩,⟨(R u10 Z2124 10),Z6592,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨Z2842,Z7697,Z2842,Z2842⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3703,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1157 24),(R Z5421 u36 36),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u44 Z2224 44),Z6658,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2899,Z7725,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z443 65),(R Z4904 u12 12),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1429 91),(R (R Z5713 u36 36) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,Z6858,Z2406,Z2406⟩,(R u57 Z3117 57)⟩,⟨⟨Z691,(R Z5039 u12 12),Z691,Z691⟩,⟨(R u91 Z1585 91),(R Z5954 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2568,(R Z7008 u70 70),Z2568,Z2568⟩,Z3265⟩,⟨⟨(R u91 Z964 91),(R Z5174 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1959 37),(R Z6093 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2710 37),Z7535,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3449⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3756,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5462,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2299,(R Z6723 u70 70),Z2299,Z2299⟩,⟨(R u121 Z2939 121),Z7785,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4934 u12 12),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1502,(R Z5748 u56 56),Z1502,Z1502⟩,⟨Z2435,Z6880,Z2435,Z2435⟩,Z3172⟩,⟨⟨(R u71 Z768 71),Z5082,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6009,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2594,(R Z7031 u70 70),Z2594,Z2594⟩,Z3298⟩,⟨⟨(R u24 Z1007 24),Z5215,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2011,(R Z6406 u85 85),Z2011,Z2011⟩,⟨Z2780,Z7561,Z2780,Z2780⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,⟨(R Z1356 u74 74),(R Z5503 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2342,Z6778,Z2342,Z2342⟩,⟨(R u121 Z2976 121),Z7808,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z628,(R Z4963 u12 12),Z628,Z628⟩,⟨Z1519,(R Z5780 u36 36),Z1519,Z1519⟩,⟨(R u16 Z2451 16),(R Z6948 u70 70),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3199⟩,⟨⟨(R u1 Z840 1),Z5108,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1786 u36 36),Z6026,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2644,Z7364,Z2644,Z2644⟩,Z3314⟩,⟨⟨Z1063,Z5362,Z1063,Z1063⟩,⟨(R u57 Z2083 57),Z6516,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R Z2827 u56 56),(R Z7606 u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3868,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1391 91),(R Z5550 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2371,(R Z6816 u85 85),Z2371,Z2371⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7841,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z674 16),(R (R Z5013 u12 12) u36 36),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1545,(R Z5848 u56 56),Z1545,Z1545⟩,⟨(R u121 Z2516 121),(R (R Z6969 u70 70) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3233⟩,⟨⟨Z916,(R Z5144 u56 56),Z916,Z916⟩,⟨Z1854,(R Z6072 u70 70),Z1854,Z1854⟩,⟨Z2680,Z7391,Z2680,Z2680⟩,Z3375⟩,⟨⟨(R u24 Z1109 24),Z5388,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u98 Z2148 98),Z6608,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2850,Z7702,Z2850,Z2850⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5433 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6688,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R Z2910 u88 88),Z7730,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u10 Z465 10),(R (R Z4911 u12 12) u36 36),(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1455,(R Z5721 u56 56),Z1455,Z1455⟩,⟨Z2414,Z6862,Z2414,Z2414⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R (R Z5051 u12 12) u56 56),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u91 Z1592 91),Z5966,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2574,(R Z7013 u70 70),Z2574,Z2574⟩,Z3271⟩,⟨⟨(R u91 Z973 91),(R Z5179 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1970 37),(R Z6098 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2729 101),Z7541,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3471⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5467 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2311 101),(R Z6728 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2943 121),Z7789,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4944 u12 12),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1506,Z5752,Z1506,Z1506⟩,⟨(R u16 Z2439 16),(R Z6918 u70 70),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3178⟩,⟨⟨(R u16 Z781 16),Z5086,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6013,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2618,(R Z7035 u70 70),Z2618,Z2618⟩,Z3302⟩,⟨⟨Z1019,Z5316,Z1019,Z1019⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6420 u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2788,Z7565,Z2788,Z2788⟩,Z3525⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3825,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u91 Z1378 91),Z5507,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),Z6798,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2980 121),Z7812,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z643,(R Z4970 u12 12),Z643,Z643⟩,⟨Z1532,Z5805,Z1532,Z1532⟩,⟨(R u16 Z2455 16),(R Z6954 u70 70),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3203⟩,⟨⟨(R u65 Z866 65),(R Z5117 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1799,(R Z6046 u70 70),Z1799,Z1799⟩,⟨Z2649,Z7368,Z2649,Z2649⟩,Z3319⟩,⟨⟨Z1095,Z5366,Z1095,Z1095⟩,⟨(R u121 Z2100 121),Z6532,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2831 u56 56),(R Z7610 u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3589⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z3879,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨(R u27 Z1396 27),Z5596,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2379 u102 102),Z6834,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3091,Z7847,Z3091,Z3091⟩⟩,⟨⟨(R u10 Z678 10),(R Z5021 u12 12),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1549,Z5852,Z1549,Z1549⟩,⟨(R u121 Z2529 121),(R Z6986 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3240⟩,⟨⟨Z925,(R Z5150 u36 36),Z925,Z925⟩,⟨(R Z1869 u108 108),(R Z6081 u70 70),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2688,(R Z7495 u85 85),Z2688,Z2688⟩,Z3413⟩,⟨⟨Z1114,(R Z5399 u56 56),Z1114,Z1114⟩,⟨(R u44 Z2172 44),Z6612,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2855,Z7707,Z2855,Z2855⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30406 ok30406)
