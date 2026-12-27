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
private def s22373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080969474154692636) (lf 57349) (lf 57349)) (node (lf 9150449853405299277976) (lf 1044943972181000200) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15772442787) (lf 3162371)) (node (node (lf 14429708439) (lf 8412724196293774934056) (lf 14429708439) (lf 14429708439)) (node (lf 8657575997) (lf 8560136017098110894116) (lf 8657575997) (lf 8657575997)) (lf 7315742763) (lf 3350935)) (node (node (lf 6644129827) (lf 16576233480) (lf 6644129827) (lf 6644129827)) (node (lf 14698569875) (lf 8560280145480326545468) (lf 14698569875) (lf 14698569875)) (lf 2007251) (lf 3375485)) (node (node (lf 129754989961380) (lf 990900775847247923) (lf 129754989961380) (lf 129754989961380)) (lf 139103322218709) (lf 70926889361469) (lf 963869286505037876))) (node (node (node (lf 10872832134) (lf 7084360459103108497438) (lf 10872832134) (lf 10872832134)) (node (lf 33539064504365) (lf 1062971565098647560) (lf 33539064504365) (lf 33539064504365)) (lf 134706081112293) (lf 3293461)) (node (node (lf 120409073885339) (lf 9297996777246626889772) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 8191345250811324891172) (lf 1630279) (lf 1630279)) (lf 139104396091627) (lf 3211609)) (node (node (lf 1026919682362613922) (lf 127550328561672) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 122609976533143) (lf 8781641079862801956934) (lf 122609976533143) (lf 122609976533143)) (lf 8389566549) (lf 131956428505099)) (node (node (lf 483379) (lf 135805524607056) (lf 483379) (lf 483379)) (lf 105785658228184424664121374) (lf 9445872513900345131196) (lf 1135012669415194688))) (node (node (node (lf 145138219294726) (lf 7084333443002902364200) (lf 145138219294726) (lf 145138219294726)) (node (lf 139101174472891) (lf 84667764391962) (lf 139101174472891) (lf 139101174472891)) (lf 131407277777123) (lf 3227941)) (node (node (lf 6241624093) (lf 9371810779537410097204) (lf 6241624093) (lf 6241624093)) (node (lf 876623) (lf 990900775847247914) (lf 876623) (lf 876623)) (lf 13503584176538449985582) (lf 3391845)) (node (node (lf 57727112224777) (lf 1062947928685772826) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241869907) (lf 1062971565098647632) (lf 6241869907) (lf 6241869907)) (lf 2040055) (lf 774706007527227422)) (node (node (lf 1098981675319574692) (lf 1071941381091704840) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1843297) (lf 9445881521099734106302) (lf 1117015863091724384))) (node (node (node (lf 945853788618670227) (lf 8412553059507934543912) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4228341791) (lf 1153006175592775706) (lf 4228341791) (lf 4228341791)) (lf 1621361843598295080) (lf 3309873)) (node (node (lf 14966579351) (lf 1135039060378615872) (lf 14966579351) (lf 14966579351)) (node (lf 16040714439) (lf 1044957166320730154) (lf 16040714439) (lf 16040714439)) (lf 9372022478413690945710) (lf 3285391)) (node (node (lf 1417261) (lf 1112516662316040228) (lf 1417261) (lf 1417261)) (lf 1810525) (lf 8389615675) (lf 783720903363379244)) (node (node (lf 2023575) (lf 122052099260424) (lf 2023575) (lf 2023575)) (lf 794705) (lf 141304359002305) (lf 7822176177757792567324)))) (node (node (node (node (lf 548869) (lf 1080987066340999196) (lf 548869) (lf 548869)) (node (lf 94905178124558541550665770) (lf 120952453726216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 64328745951333) (lf 3326211)) (node (node (lf 12349284502) (lf 1080989266169593896) (lf 12349284502) (lf 12349284502)) (node (lf 1153027620231151800) (lf 8117459195324550135844) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040960235) (lf 3260743)) (node (node (lf 1351717) (lf 108863664209928) (lf 1351717) (lf 1351717)) (node (lf 761941) (lf 8781695117560772362300) (lf 761941) (lf 761941)) (lf 2023603) (lf 3383707)) (node (node (lf 7449468971) (lf 1044943977214443590) (lf 7449468971) (lf 7449468971)) (lf 1135030266232520916) (lf 114852675792889672658288700) (lf 1008908581313708090))) (node (node (node (lf 1105927) (lf 6420241649148895789096) (lf 1105927) (lf 1105927)) (node (lf 68723570860061) (lf 1071984262045827080) (lf 68723570860061) (lf 68723570860061)) (lf 15638241445) (lf 3244315)) (node (node (lf 981886983952629915) (lf 9298023798844391161900) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12027736546106338197510) (lf 9445723847825856102436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507057823917) (lf 3178845)) (node (node (lf 6912548903) (lf 129754385448968) (lf 6912548903) (lf 6912548903)) (node (lf 1108007568553853078) (lf 8707908146763358076998) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114405) (lf 810733705034629148)) (node (node (lf 1532083) (lf 1112516666074136668) (lf 1532083) (lf 1532083)) (lf 123710025162911) (lf 9445872510601273245884) (lf 16107765912))) (node (node (node (lf 1417373) (lf 9297942731852075089960) (lf 1417373) (lf 1417373)) (node (lf 106115557073053) (lf 8560136011600552755226) (lf 106115557073053) (lf 106115557073053)) (lf 128108608413863) (lf 3457321)) (node (node (lf 121508719730843) (lf 1080969476167958586) (lf 121508719730843) (lf 121508719730843)) (node (lf 1794255) (lf 1071965570347876394) (lf 1794255) (lf 1794255)) (lf 132507192090799) (lf 3408231)) (node (node (lf 89464347826474012186542088) (lf 891811143516471332) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8255168603) (lf 1071984262045827152) (lf 8255168603) (lf 8255168603)) (lf 2039929) (lf 1008893188150919198)) (node (node (lf 1564857) (lf 891802890870751240) (lf 1564857) (lf 1564857)) (lf 6510338129) (lf 70927023841401) (lf 131956831617126))) (node (node (node (lf 1243039678521819140) (lf 9371783751342576058408) (lf 1243039678521819140) (lf 1243039678521819140)) (node (lf 12953575599) (lf 8560289133987883630618) (lf 12953575599) (lf 12953575599)) (lf 132506789404841) (lf 3473717)) (node (node (lf 6509813789) (lf 1117024664016584800) (lf 6509813789) (lf 6509813789)) (node (lf 1958095) (lf 8117459208518689669180) (lf 1958095) (lf 1958095)) (lf 141303419347177) (lf 3359091)) (node (node (lf 33538124898341) (lf 12013142058) (lf 33538124898341) (lf 33538124898341)) (lf 53332555767837) (lf 16980599019) (lf 954857689203769388)) (node (node (lf 8120639541) (lf 140746078633992) (lf 8120639541) (lf 8120639541)) (lf 140752589668572) (lf 141304224686305) (lf 1080956280014962716)))) (node (node (node (node (lf 548871) (lf 1135039057962696732) (lf 548871) (lf 548871)) (node (lf 1126004373065261210) (lf 130849266335752) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 13134604255219359170596) (lf 3227913)) (node (node (lf 1269787) (lf 9372080988917983051816) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 8781541981979301953572) (lf 581699) (lf 581699)) (lf 16846282987) (lf 3342667)) (node (node (lf 88255274378863047984037892) (lf 12013142024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 134155184283858) (lf 999907975236288582) (lf 134155184283858) (lf 134155184283858)) (lf 1859795) (lf 92369177608203)) (node (node (lf 3154485289) (lf 1153030368271532102) (lf 3154485289) (lf 3154485289)) (lf 1135030266232471708) (lf 141304224719069) (lf 1135009370880311354))) (node (node (node (lf 1368199) (lf 900814494748737576) (lf 1368199) (lf 1368199)) (node (lf 68723839311917) (lf 1153052355081388040) (lf 68723839311917) (lf 68723839311917)) (lf 16443547813) (lf 3440927)) (node (node (lf 237595) (lf 1135039059036438572) (lf 237595) (lf 237595)) (node (lf 1035945575865450695) (lf 8707908128071660404772) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1080994218402152620) (lf 3293533)) (node (node (lf 11745419427) (lf 140754065293320) (lf 11745419427) (lf 11745419427)) (node (lf 8120967255) (lf 9445795924111591833670) (lf 8120967255) (lf 8120967255)) (lf 16980549813) (lf 954848893110747164)) (node (node (lf 4094074917) (lf 84665214124040) (lf 4094074917) (lf 4094074917)) (lf 140202699612319) (lf 115457138711704186634616894) (lf 131955623657556))) (node (node (node (lf 1433759) (lf 8264952085320225423400) (lf 1433759) (lf 1433759)) (node (lf 139100905906333) (lf 8707755000186771390490) (lf 139100905906333) (lf 139100905906333)) (lf 9076843046387410583718) (lf 3260715)) (node (node (lf 2080595991) (lf 8265105220901695832128) (lf 2080595991) (lf 2080595991)) (node (lf 1695823) (lf 127550328799274) (lf 1695823) (lf 1695823)) (lf 140203907735727) (lf 3309929)) (node (node (lf 127555698237606) (lf 90167940087844) (lf 127555698237606) (lf 127555698237606)) (node (lf 16846135515) (lf 1153052355081388112) (lf 16846135515) (lf 16846135515)) (lf 141303956185273) (lf 837761899868667944)) (node (node (lf 1564851) (lf 1044925280483049480) (lf 1564851) (lf 1564851)) (lf 6510338129) (lf 70927023808577) (lf 1144052854018785404))) (node (node (node (lf 1243039680132513796) (lf 1080969474959999016) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 12819325087) (lf 90165322530852) (lf 12819325087) (lf 12819325087)) (lf 132506789388457) (lf 3522871)) (node (node (lf 158336117096476) (lf 9372063005305799114848) (lf 158336117096476) (lf 158336117096476)) (node (lf 184724396580942) (lf 8781541995173441486908) (lf 184724396580942) (lf 184724396580942)) (lf 140753663525096) (lf 3539315)) (node (node (lf 7315234853) (lf 891816092325429308) (lf 7315234853) (lf 7315234853)) (lf 12839366271999406669852) (lf 17114816731) (lf 1135001674298916908)) (node (node (lf 12953526453) (lf 999902477677985800) (lf 12953526453) (lf 12953526453)) (lf 17181712604) (lf 141303956250817) (lf 8264952078723155656732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084324430306089467934) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35738222026805) (lf 1062970465587003400) (lf 35738222026805) (lf 35738222026805)) (lf 128108474425509) (lf 3178773)) (node (node (lf 85232590831888008332066826) (lf 900818893063749676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1736904) (lf 1044925280483409956) (lf 1736904) (lf 1736904)) (lf 1639370194860933164) (lf 3260753)) (node (node (lf 125905424130211) (lf 120958292295688) (lf 125905424130211) (lf 125905424130211)) (node (lf 6376054855) (lf 1153030364848586822) (lf 6376054855) (lf 6376054855)) (lf 8389599349) (lf 16107372611)) (node (node (lf 167128854790184) (lf 135804584968272) (lf 167128854790184) (lf 167128854790184)) (lf 69825364451415) (lf 139104664527069) (lf 1026926278358106176))) (node (node (node (lf 1188972292462395396) (lf 9150359772062875484200) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 95507501207548606221221916) (lf 8117306067439661121562) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 61029942616135) (lf 3277089)) (node (node (lf 6241361947) (lf 7896071253637961613364) (lf 6241361947) (lf 6241361947)) (node (lf 15638012103) (lf 103359462211626) (lf 15638012103) (lf 15638012103)) (lf 1957999) (lf 3244383)) (node (node (lf 1384489) (lf 1112497969947000858) (lf 1384489) (lf 1384489)) (node (lf 189124053827670) (lf 1062970465587003472) (lf 189124053827670) (lf 189124053827670)) (lf 991351) (lf 1116978479696379932)) (node (node (lf 846777897163571364) (lf 990876586591076360) (lf 846777897163571364) (lf 846777897163571364)) (lf 9371954918371161194654) (lf 141304358887615) (lf 1117010365533585494))) (node (node (node (lf 188435) (lf 9297969753449839362088) (lf 188435) (lf 188435)) (node (lf 9298010295745849426076) (lf 999883785980477466) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 57731273498665) (lf 3178801)) (node (node (lf 10671579287) (lf 9298167925027583557696) (lf 10671579287) (lf 10671579287)) (node (lf 6375989319) (lf 999920069864292394) (lf 6375989319) (lf 6375989319)) (lf 9372026984762366017710) (lf 3244397)) (node (node (lf 90067113590792198824411146) (lf 1112511164757819428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14967070875) (lf 8707908159957497610334) (lf 14967070875) (lf 14967070875)) (lf 2056315) (lf 1008898685709058088)) (node (node (lf 1564823) (lf 103358119886856) (lf 1564823) (lf 1564823)) (lf 70925010313297) (lf 70926889394241) (lf 1080950782456741916))) (node (node (node (lf 10268893319) (lf 1008916278968844328) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 7305757420083579682852) (lf 1581121) (lf 1581121)) (lf 132506789159081) (lf 3178813)) (node (node (lf 158336117375004) (lf 98417296834568) (lf 158336117375004) (lf 158336117375004)) (node (lf 14698586323) (lf 1044938474622943292) (lf 14698586323) (lf 14698586323)) (lf 111830139851395718072385586) (lf 3449251)) (node (node (lf 12684992677) (lf 103362079621180) (lf 12684992677) (lf 12684992677)) (lf 123709890978005) (lf 2072701) (lf 1008901984243941422)) (node (node (lf 12953526425) (lf 1153024867290284040) (lf 12953526425) (lf 12953526425)) (lf 15772459235) (lf 9482770506747171700928) (lf 7822284264148849655836))))) (node (node (node (node (node (lf 90117) (lf 9298023790048298139676) (lf 90117) (lf 90117)) (node (lf 1531963) (lf 1062958370958917640) (lf 1531963) (lf 1531963)) (lf 1053968771944571042) (lf 3195139)) (node (node (lf 14429642887) (lf 1080987067146305576) (lf 14429642887) (lf 14429642887)) (node (lf 532537) (lf 8707709969688055742500) (lf 532537) (lf 532537)) (lf 7449960491) (lf 3547567)) (node (node (lf 11208532131) (lf 103366105989128) (lf 11208532131) (lf 11208532131)) (node (lf 981902380739747986) (lf 8781641074365243818044) (lf 981902380739747986) (lf 981902380739747986)) (lf 2007219) (lf 3391869)) (node (node (lf 1433647) (lf 990900777659367494) (lf 1433647) (lf 1433647)) (lf 123709890928797) (lf 68727329366109) (lf 131953476173876))) (node (node (node (lf 73733) (lf 7084387480700872769566) (lf 73733) (lf 73733)) (node (lf 33539064504349) (lf 1071978764487606280) (lf 33539064504349) (lf 33539064504349)) (lf 15906709733) (lf 3326229)) (node (node (lf 120409073901723) (lf 8265006130714777223212) (lf 120409073901723) (lf 120409073901723)) (node (lf 56630687948871) (lf 8560280132286187012132) (lf 56630687948871) (lf 56630687948871)) (lf 132507057873069) (lf 3227993)) (node (node (lf 1026919682631049378) (lf 127555362160648) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1108007568553951430) (lf 9445723866517553774662) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389566517) (lf 131956428505155)) (node (node (lf 417827) (lf 130853897093200) (lf 417827) (lf 417827)) (lf 105785658228184424395685918) (lf 9445872513900345000124) (lf 1144019868669952064))) (node (node (node (lf 145138219294724) (lf 8412499016312405999656) (lf 145138219294724) (lf 145138219294724)) (node (lf 139100906021037) (lf 7305757414586021543962) (lf 139100906021037) (lf 139100906021037)) (lf 128108608643271) (lf 3260709)) (node (node (lf 6241624093) (lf 131954818580532) (lf 6241624093) (lf 6241624093)) (node (lf 647179) (lf 999907975236206634) (lf 647179) (lf 647179)) (lf 13503584176538181550126) (lf 3457381)) (node (node (lf 3825541129) (lf 98417296883748) (lf 3825541129) (lf 3825541129)) (node (lf 8255152219) (lf 1071978764487606352) (lf 8255152219) (lf 8255152219)) (lf 2089207) (lf 810734804546256926)) (node (node (lf 516119) (lf 1153006175592333320) (lf 516119) (lf 516119)) (lf 6510338141) (lf 9445881521099733975230) (lf 1135030261601239136))) (node (node (node (lf 3557007379) (lf 1080966176425066536) (lf 3557007379) (lf 3557007379)) (node (lf 8523341883) (lf 8707854079378573721626) (lf 8523341883) (lf 8523341883)) (lf 128108608659657) (lf 3326257)) (node (node (lf 14966841503) (lf 1144046259633373248) (lf 14966841503) (lf 14966841503)) (node (lf 1695943) (lf 1062977062656868394) (lf 1695943) (lf 1695943)) (lf 132507192107241) (lf 3309935)) (node (node (lf 3020251173) (lf 103366105989162) (lf 3020251173) (lf 3020251173)) (lf 68725987057755) (lf 8523833403) (lf 810742501127651372)) (node (node (lf 9076653869361316282518) (lf 127550328487944) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1056865) (lf 141304358904033) (lf 8264898035527627112476)))) (node (node (node (node (lf 90119) (lf 8486529180390187106332) (lf 90119) (lf 90119)) (node (lf 94905178124558541550665754) (lf 122052099571720) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 59930430971941) (lf 3383707)) (node (node (lf 12349284502) (lf 1135039058768003112) (lf 12349284502) (lf 12349284502)) (node (lf 140750441922748) (lf 8191246171619522560036) (lf 140750441922748) (lf 140750441922748)) (lf 15906726115) (lf 3342663)) (node (node (lf 55528357437477) (lf 108859637678088) (lf 55528357437477) (lf 55528357437477)) (node (lf 7852499029) (lf 9445777904215524180028) (lf 7852499029) (lf 7852499029)) (lf 2056419) (lf 3408255)) (node (node (lf 16040452263) (lf 1112516664597741638) (lf 16040452263) (lf 16040452263)) (lf 1008927827197329564) (lf 141304224768221) (lf 1035930179077980218))) (node (node (node (lf 1543577607) (lf 6641602578033813061672) (lf 1543577607) (lf 1543577607)) (node (lf 35738221977645) (lf 1153049056546455560) (lf 35738221977645) (lf 35738221977645)) (lf 16443613413) (lf 3277083)) (node (node (lf 981886983818403986) (lf 131954818514988) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12027736550504384708614) (lf 8560289139485441769508) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104396091565) (lf 3195229)) (node (node (lf 6912598055) (lf 135805524606984) (lf 6912598055) (lf 6912598055)) (node (lf 9076798001593970114710) (lf 8781695123058330501190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114389) (lf 837755302798901276)) (node (node (lf 1466531) (lf 1112516666208354398) (lf 1466531) (lf 1466531)) (lf 140202833862863) (lf 2089087) (lf 136352864862328))) (node (node (node (lf 1409180) (lf 9371729708147047514152) (lf 1409180) (lf 1409180)) (node (lf 139101174472877) (lf 891797393983979546) (lf 139101174472877) (lf 139101174472877)) (lf 131407143526599) (lf 3162411)) (node (node (lf 14832607389) (lf 9298023806540972556346) (lf 14832607389) (lf 14832607389)) (node (lf 1925327) (lf 1153030364848504874) (lf 1925327) (lf 1925327)) (lf 140203907735783) (lf 3457383)) (node (node (lf 101166412513444) (lf 1112497970618089508) (lf 101166412513444) (lf 101166412513444)) (node (lf 6376087579) (lf 1153049056546455632) (lf 6376087579) (lf 6376087579)) (lf 8658034793) (lf 1026907586660433950)) (node (node (lf 1515687) (lf 90165322481672) (lf 1515687) (lf 1515687)) (lf 8657838175) (lf 70927023841377) (lf 136355549216888))) (node (node (node (lf 1243039680132513810) (lf 900825489865179176) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 12953575583) (lf 8707908122574102265882) (lf 12953575583) (lf 12953575583)) (lf 128108608430249) (lf 3359031)) (node (node (lf 6510092319) (lf 1135039062526099552) (lf 6510092319) (lf 6510092319)) (node (lf 184724396580942) (lf 8191246184813662093372) (lf 184724396580942) (lf 184724396580942)) (lf 132507124990184) (lf 3391859)) (node (node (lf 59926403964965) (lf 16576544810) (lf 59926403964965) (lf 59926403964965)) (lf 68725987057693) (lf 16980599003) (lf 1008900884732313644)) (node (node (lf 4362543145) (lf 891816085010481160) (lf 4362543145) (lf 4362543145)) (lf 15101313244) (lf 141304224686273) (lf 9150341751067296202780)))) (node (node (node (node (lf 286739) (lf 6641584558137745408030) (lf 286739) (lf 286739)) (node (lf 1126003273486450842) (lf 140746078945288) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 13134604257418583777316) (lf 3260681)) (node (node (lf 32437673631771) (lf 1080959579623637036) (lf 32437673631771) (lf 32437673631771)) (node (lf 680003) (lf 9445624768634053771300) (lf 680003) (lf 680003)) (lf 1126030764565946594) (lf 3178833)) (node (node (lf 88255274414894044026257412) (lf 7986610184) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1761367) (lf 1044943972181082182) (lf 1761367) (lf 1761367)) (lf 1859763) (lf 92369177829416)) (node (node (lf 4362461225) (lf 120958292295760) (lf 4362461225) (lf 4362461225)) (lf 1826911) (lf 141304224653533) (lf 954868684320047168))) (node (node (node (lf 1630343) (lf 8264916056523206393896) (lf 1630343) (lf 1630343)) (node (lf 68723839311901) (lf 738675004102967322) (lf 68723839311901) (lf 68723839311901)) (lf 9003074085041039229092) (lf 3178785)) (node (node (lf 4093878299) (lf 131954818531374) (lf 4093878299) (lf 4093878299)) (node (lf 963883583378350214) (lf 8781695104366632828964) (lf 963883583378350214) (lf 963883583378350214)) (lf 1135039063399415980) (lf 3342685)) (node (node (lf 15503515811) (lf 806234503587856410) (lf 15503515811) (lf 15503515811)) (node (lf 8120967253) (lf 9445804931310846591046) (lf 8120967253) (lf 8120967253)) (lf 16443547861) (lf 963856092365504540)) (node (node (lf 93091568025198314593337380) (lf 846761396367736840) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 140202699514015) (lf 115457138711701987074490430) (lf 1117009266021957716))) (node (node (node (lf 1695919) (lf 8412526037910170271784) (lf 1695919) (lf 1695919)) (node (lf 9298023808194401697964) (lf 8781541976481743814682) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9076870067985174806694) (lf 3309867)) (node (node (lf 4228112411) (lf 9298122889031309770816) (lf 4228112411) (lf 4228112411)) (node (lf 5436465223) (lf 129749620490282) (lf 5436465223) (lf 5436465223)) (lf 131407411994799) (lf 3457387)) (node (node (lf 127555698237604) (lf 135800692539428) (lf 127555698237604) (lf 127555698237604)) (node (lf 14832853147) (lf 9445732885811436437596) (lf 14832853147) (lf 14832853147)) (lf 1153058410315284712) (lf 864783497632940072)) (node (node (lf 1466535) (lf 1062939679260966920) (lf 1466535) (lf 1466535)) (lf 6510321745) (lf 70927023611969) (lf 7084261378811794538524))) (node (node (node (lf 1237015) (lf 9150449844055423057960) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 990882084149346340) (lf 17114325179) (lf 17114325179)) (lf 136904835899593) (lf 3359035)) (node (node (lf 1297089473536049180) (lf 9372081019704308629600) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 184724396580942) (lf 9445624781828193304636) (lf 184724396580942) (lf 184724396580942)) (lf 958563) (lf 3252619)) (node (node (lf 7315365933) (lf 1112497972228702268) (lf 7315365933) (lf 7315365933)) (lf 12839492374438441861148) (lf 17114816699) (lf 1144008873553674284)) (node (node (lf 12416622761) (lf 1044938474622779400) (lf 12416622761) (lf 12416622761)) (lf 6913040483) (lf 141303956119745) (lf 7084387479601361141788)))) (node (node (node (node (lf 1204359) (lf 8264916051025648255006) (lf 1204359) (lf 1204359)) (node (lf 35738222026797) (lf 1071977664975962120) (lf 35738222026797) (lf 35738222026797)) (lf 15906676963) (lf 3195157)) (node (node (lf 85232590957989897477251082) (lf 9297969755648862617644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1867976) (lf 1062939679261327396) (lf 1867976) (lf 1867976)) (lf 1639378441399517228) (lf 3293521)) (node (node (lf 125905692598437) (lf 120954265763848) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839052823) (lf 8191345269503022563398) (lf 5839052823) (lf 5839052823)) (lf 8121131109) (lf 864783491928686632)) (node (node (lf 167130062766124) (lf 127555362160720) (lf 167130062766124) (lf 167130062766124)) (lf 69825364418591) (lf 139104664527037) (lf 1035933477612863552))) (node (node (node (lf 145136138895364) (lf 9297933724652820332584) (lf 145136138895364) (lf 145136138895364)) (node (lf 95509714830349899919622172) (lf 8560027925209495666714) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 61029808136231) (lf 3293473)) (node (node (lf 51131384569883) (lf 8265006135112823734324) (lf 51131384569883) (lf 51131384569883)) (node (lf 15570903238) (lf 990895278289027114) (lf 15570903238) (lf 15570903238)) (lf 69826438291503) (lf 3318163)) (node (node (lf 2751782921) (lf 98416626106394) (lf 2751782921) (lf 2751782921)) (node (lf 189124053827668) (lf 1071977664975962192) (lf 189124053827668) (lf 189124053827668)) (lf 1040503) (lf 1134992878205894684)) (node (node (lf 9002857885867424759972) (lf 999883785980035080) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9371954918371161129118) (lf 140204578824415) (lf 1026943870544150624))) (node (node (node (lf 221203) (lf 9371756729744811786280) (lf 221203) (lf 221203)) (node (lf 9298023808193998979228) (lf 1044919782925271066) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66527500754985) (lf 3211569)) (node (node (lf 12819095707) (lf 9371954901322555981888) (lf 12819095707) (lf 12819095707)) (node (lf 7449731143) (lf 1044956066809085994) (lf 7449731143) (lf 7449731143)) (lf 8855513644349823500462) (lf 3260781)) (node (node (lf 90068884478223274941366282) (lf 1044925280483172388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569883) (lf 8781713156148537688168) (lf 14698569883) (lf 14698569883)) (lf 8523849851) (lf 1026913084218572840)) (node (node (lf 2023615) (lf 108856349114376) (lf 2023615) (lf 2023615)) (lf 6510321745) (lf 70926620958785) (lf 6641584557038233780252))) (node (node (node (lf 14429659287) (lf 131954818482216) (lf 14429659287) (lf 14429659287)) (node (lf 532543) (lf 846766895268331556) (lf 532543) (lf 532543)) (lf 9150666052579048063144) (lf 3277117)) (node (node (lf 1335331) (lf 90167939727368) (lf 1335331) (lf 1335331)) (node (lf 14295916691) (lf 1062952873400860732) (lf 14295916691) (lf 14295916691)) (lf 2023669) (lf 3473785)) (node (node (lf 130304812884133) (lf 135802303152188) (lf 130304812884133) (lf 130304812884133)) (lf 139103053766869) (lf 68727732019293) (lf 837768496938434612)) (node (node (lf 16711688377) (lf 108857020432392) (lf 16711688377) (lf 16711688377)) (lf 15369789603) (lf 9482770506747171569856) (lf 7896071240443822080028))))) (node (node (node (node (node (lf 155653) (lf 131954818383900) (lf 155653) (lf 155653)) (node (lf 33539064422427) (lf 1071965570347876360) (lf 33539064422427) (lf 33539064422427)) (lf 1876069) (lf 3227907)) (node (node (lf 12349284502) (lf 9150593959243499175976) (lf 12349284502) (lf 12349284502)) (node (lf 1056833) (lf 9445579732637779984420) (lf 1056833) (lf 1056833)) (lf 8255266859) (lf 3162439)) (node (node (lf 15235063971) (lf 135802302988296) (lf 15235063971) (lf 15235063971)) (node (lf 1744981) (lf 8560289152679581302844) (lf 1744981) (lf 1744981)) (lf 2056439) (lf 3416479)) (node (node (lf 3154468903) (lf 1112510067527876678) (lf 3154468903) (lf 3154468903)) (lf 139103322218653) (lf 68726792364093) (lf 864793393237590074))) (node (node (node (lf 2483101701) (lf 1080969474288910366) (lf 2483101701) (lf 2483101701)) (node (lf 68723570860085) (lf 1153043558988234760) (lf 68723570860085) (lf 68723570860085)) (lf 130307766132901) (lf 3162395)) (node (node (lf 837756402579759250) (lf 8412580083304722071596) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12027736550504854511682) (lf 8707854084876131860516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 139104127639781) (lf 3277145)) (node (node (lf 1026919682631073957) (lf 127551335628808) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1108007568553951382) (lf 8707863110767084290118) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 7852564533) (lf 711654513232298012)) (node (node (lf 417811) (lf 140749501890640) (lf 417811) (lf 417811)) (lf 123710025195735) (lf 9445872513899808129212) (lf 117661167190102))) (node (node (node (lf 221195) (lf 8486285992607378423848) (lf 221195) (lf 221195)) (node (lf 106115557138605) (lf 846761397710192666) (lf 106115557138605) (lf 106115557138605)) (lf 131407277777095) (lf 3309861)) (node (node (lf 12684861595) (lf 1144046258828066868) (lf 12684861595) (lf 12684861595)) (node (lf 876635) (lf 1044943972181000234) (lf 876635) (lf 876635)) (lf 132507192090855) (lf 3539301)) (node (node (lf 7046897705) (lf 846775147242684452) (lf 7046897705) (lf 7046897705)) (node (lf 6241869851) (lf 1153043558988234832) (lf 6241869851) (lf 6241869851)) (lf 2023655) (lf 864778000074801182)) (node (node (lf 93696104730989123072213014) (lf 90162772344840) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 53332690051153) (lf 9445881518900173848766) (lf 1144037460855996512))) (node (node (node (lf 5704687645) (lf 9150422822457658785832) (lf 5704687645) (lf 5704687645)) (node (lf 8523341871) (lf 8781641055673546145818) (lf 8523341871) (lf 8523341871)) (lf 128108608659625) (lf 3375413)) (node (node (lf 999903581552459926) (lf 138554572865660) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16040845519) (lf 1071984262045827114) (lf 16040845519) (lf 16040845519)) (lf 141303419363565) (lf 3342703)) (node (node (lf 4094009387) (lf 108863664209962) (lf 4094009387) (lf 4094009387)) (lf 68725718605909) (lf 8255266875) (lf 837764098891923500)) (node (node (lf 1515577) (lf 129749620178952) (lf 1515577) (lf 1515577)) (lf 8657838161) (lf 141304358904001) (lf 8412471988117571960860)))) (node (node (node (node (lf 155655) (lf 9150611967044938924060) (lf 155655) (lf 155655)) (node (lf 1126004373065261234) (lf 127550328799240) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 64328745918501) (lf 3178761)) (node (node (lf 12349284502) (lf 9298275998224501112872) (lf 12349284502) (lf 12349284502)) (node (lf 140750441922744) (lf 8560181053094384680996) (lf 140750441922744) (lf 140750441922744)) (lf 16846266603) (lf 3162443)) (node (node (lf 55528894308389) (lf 135802974158856) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832804051) (lf 9445804925813288452156) (lf 14832804051) (lf 14832804051)) (lf 2056403) (lf 3441023)) (node (node (lf 16040583343) (lf 1062958375723958342) (lf 16040583343) (lf 16040583343)) (lf 1135030266232520860) (lf 139105067180221) (lf 131953878827066))) (node (node (node (lf 4764803079) (lf 6862963506918730334248) (lf 4764803079) (lf 4764803079)) (node (lf 35738221977629) (lf 1071986461069115400) (lf 35738221977629) (lf 35738221977629)) (lf 134706081079461) (lf 3293467)) (node (node (lf 981886983952621714) (lf 1080987067414741036) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 127008023060679) (lf 8707863092075386617892) (lf 127008023060679) (lf 127008023060679)) (lf 139104127590573) (lf 3244381)) (node (node (lf 11745435815) (lf 130849266098184) (lf 11745435815) (lf 11745435815)) (node (lf 6510272597) (lf 9445777909713082318918) (lf 6510272597) (lf 6510272597)) (lf 16980549861) (lf 864776900563173404)) (node (node (lf 1466515) (lf 1112518865902731368) (lf 1466515) (lf 1466515)) (lf 140202699612375) (lf 70927023726687) (lf 963886878691082324))) (node (node (node (lf 1302663) (lf 6862999535715749363752) (lf 1302663) (lf 1302663)) (node (lf 139101174472861) (lf 8117459189826991996954) (lf 139101174472861) (lf 139101174472861)) (lf 131407143297191) (lf 3195179)) (node (node (lf 120958896808090) (lf 1008916280579457088) (lf 120958896808090) (lf 120958896808090)) (node (lf 1925339) (lf 120952453726250) (lf 1925339) (lf 1925339)) (lf 132507192058031) (lf 3539303)) (node (node (lf 1044936279962468516) (lf 90165322604580) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14967087323) (lf 1071986461069115472) (lf 14967087323) (lf 14967087323)) (lf 113643749955258445950943288) (lf 774711505085366312)) (node (node (lf 1515671) (lf 990882084149297160) (lf 1515671) (lf 1515671)) (lf 794719) (lf 70927023841345) (lf 138554572472444))) (node (node (node (lf 1243039680132431876) (lf 7822284270745919422504) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 17114341567) (lf 846766893926006820) (lf 17114341567) (lf 17114341567)) (lf 136905372803301) (lf 3408183)) (node (node (lf 6510092317) (lf 1144046261780856928) (lf 6510092317) (lf 6510092317)) (node (lf 184724396580942) (lf 8560181066288524214332) (lf 184724396580942) (lf 184724396580942)) (lf 140753663541484) (lf 3424627)) (node (node (lf 59927477723179) (lf 135804450734122) (lf 59927477723179) (lf 59927477723179)) (lf 68725718556701) (lf 16980598971) (lf 131952939302956)) (node (node (lf 8120705081) (lf 103359462211592) (lf 8120705081) (lf 8120705081)) (lf 140752589668572) (lf 141304224555201) (lf 9297915703657241051164)))) (node (node (node (node (lf 548883) (lf 8264898036627138740254) (lf 548883) (lf 548883)) (node (lf 1126004372998078618) (lf 999920069864292360) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 130307766132963) (lf 3293449)) (node (node (lf 50031738740763) (lf 6862999537914772619308) (lf 50031738740763) (lf 50031738740763)) (node (lf 811075) (lf 990882084149657636) (lf 811075) (lf 811075)) (lf 1941613) (lf 3211601)) (node (node (lf 88255274414894044227608580) (lf 16576544776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6376054867) (lf 1062958370958999622) (lf 6376054867) (lf 6376054867)) (lf 1728691) (lf 94568201084972)) (node (node (lf 4362444841) (lf 135804450734160) (lf 4362444841) (lf 4362444841)) (lf 53332690001999) (lf 141304224653501) (lf 963875883574804544))) (node (node (node (lf 13355901063) (lf 8412490009113151242280) (lf 13355901063) (lf 13355901063)) (node (lf 68723570810925) (lf 7305649328194964455450) (lf 68723570810925) (lf 68723570810925)) (lf 1892455) (lf 3211553)) (node (node (lf 6241361947) (lf 7084387492795500675124) (lf 6241361947) (lf 6241361947)) (node (lf 1035941177416278150) (lf 9445777891021384646692) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1135037413930598572) (lf 3162463)) (node (node (lf 11745419399) (lf 1112479278249050138) (lf 11745419399) (lf 11745419399)) (node (lf 189122443133012) (lf 999920069864292432) (lf 189122443133012) (lf 189122443133012)) (lf 16443547829) (lf 1008892088639291420)) (node (node (lf 103916265447589) (lf 891797393312530440) (lf 103916265447589) (lf 103916265447589)) (lf 9371954918371161194702) (lf 141304358985951) (lf 1008923974476496982))) (node (node (node (lf 113261375897734) (lf 1080962877890134056) (lf 113261375897734) (lf 113261375897734)) (node (lf 9298023808194401697948) (lf 9445624763136495632410) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1908841) (lf 3326251)) (node (node (lf 6375596059) (lf 8412724209487914467392) (lf 6375596059) (lf 6375596059)) (node (lf 6376005711) (lf 130849266335786) (lf 6376005711) (lf 6376005711)) (lf 140203773452463) (lf 3178861)) (node (node (lf 32438613270563) (lf 990890335318802468) (lf 32438613270563) (lf 32438613270563)) (node (lf 14967070931) (lf 8707908158857985982556) (lf 14967070931) (lf 14967070931)) (lf 1121531563521933496) (lf 109962438311976)) (node (node (lf 1466519) (lf 1071946878649925640) (lf 1466519) (lf 1466519)) (lf 8657838173) (lf 70926889590881) (lf 7895918118056491204636))) (node (node (node (lf 5838725143) (lf 9298023796645367906344) (lf 5838725143) (lf 5838725143)) (node (lf 17114325167) (lf 1044925280483098660) (lf 17114325167) (lf 17114325167)) (lf 128108474212521) (lf 3440955)) (node (node (lf 1297089473536049180) (lf 1144050660901109880) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 22549364817) (lf 990895278289190972) (lf 22549364817) (lf 22549364817)) (lf 1007715) (lf 3375481)) (node (node (lf 59927477723173) (lf 103359462211635) (lf 59927477723173) (lf 59927477723173)) (lf 12839492372788973043740) (lf 16846250171) (lf 837765198403551278)) (node (node (lf 12416622745) (lf 1062952873400696840) (lf 12416622745) (lf 12416622745)) (lf 6778806307) (lf 141303419248833) (lf 8486340029205837201436)))) (node (node (node (node (lf 1335431) (lf 1080958479172468766) (lf 1335431) (lf 1335431)) (node (lf 35738222026781) (lf 1153042459476590600) (lf 35738222026781) (lf 35738222026781)) (lf 130307497681061) (lf 3227925)) (node (node (lf 85232590957988797898440714) (lf 7084387488397454164012) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15302557896) (lf 1071946878650286116) (lf 15302557896) (lf 15302557896)) (lf 1639378441399468076) (lf 3342673)) (node (node (lf 810742502202319010) (lf 135804450734088) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 103367511432038389123694614) (lf 8560280150977884684358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121131061) (lf 1008898681950724136)) (node (node (lf 167130062749736) (lf 135805256138832) (lf 167130062749736) (lf 167130062749736)) (lf 105785658228184424664186958) (lf 139104127525053) (lf 131954281480256))) (node (node (node (lf 1188972292462395396) (lf 9371720700947792756776) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 95509714830349899516968988) (lf 9445471640749164757018) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 108203214782563847118798886) (lf 3326241)) (node (node (lf 499741) (lf 8412580087702768582708) (lf 499741) (lf 499741)) (node (lf 647235) (lf 1044938474622779434) (lf 647235) (lf 647235)) (lf 13503584176538450182222) (lf 3342687)) (node (node (lf 2751766537) (lf 84670381948954) (lf 2751766537) (lf 2751766537)) (node (lf 1794139) (lf 1153042459476590672) (lf 1794139) (lf 1794139)) (lf 974951) (lf 1144000077460652060)) (node (node (lf 1098981675520925874) (lf 1044919782924828680) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 9371954918370892693662) (lf 140203773386943) (lf 1035951069798908000))) (node (node (node (lf 10403111059) (lf 7084387486198430908456) (lf 10403111059) (lf 10403111059)) (node (lf 4362592287) (lf 1062934181703188506) (lf 4362592287) (lf 4362592287)) (lf 66527500738601) (lf 3244337)) (node (node (lf 14966579355) (lf 9298194946625347829824) (lf 14966579355) (lf 14966579355)) (node (lf 7449862223) (lf 1062970465587003434) (lf 7449862223) (lf 7449862223)) (lf 9372026984762365821102) (lf 3309933)) (node (node (lf 90068884532267570048622602) (lf 1044933530847346724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 16846119067) (lf 8389615723) (lf 131952670867496)) (node (node (lf 1368215) (lf 5369053192) (lf 1368215) (lf 1368215)) (lf 8657838173) (lf 14167680482238421270592) (lf 6862945485923151052828))) (node (node (node (lf 10671546515) (lf 8265096200508301541416) (lf 10671546515) (lf 10671546515)) (node (lf 532541) (lf 8117414159328276348964) (lf 532541) (lf 532541)) (lf 1925227) (lf 3309885)) (node (node (lf 2885984291) (lf 135800692178952) (lf 2885984291) (lf 2885984291)) (node (lf 14698602707) (lf 1071960072789819452) (lf 14698602707) (lf 14698602707)) (lf 2056437) (lf 3187075)) (node (node (lf 15906218149) (lf 108863664291910) (lf 15906218149) (lf 15906218149)) (lf 121510733455517) (lf 70926889492573) (lf 864790094702706740)) (node (node (lf 12416524441) (lf 990900775847247880) (lf 12416524441) (lf 12416524441)) (lf 15772475619) (lf 9482770506746634698944) (lf 8412580074508629049372))))) (node (node (node (node (node (lf 286725) (lf 8412724189696705167388) (lf 286725) (lf 286725)) (node (lf 67623924883483) (lf 1153030364848504840) (lf 67623924883483) (lf 67623924883483)) (lf 59930162520101) (lf 3318163)) (node (node (lf 1253526) (lf 9298167911833444024360) (lf 1253526) (lf 1253526)) (node (lf 106115624304824) (lf 891802891542118436) (lf 106115624304824) (lf 106115624304824)) (lf 109412288176133265261609002) (lf 3227975)) (node (node (lf 1017911383462019235) (lf 108856349188104) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 6241820755) (lf 8707908141265799938108) (lf 6241820755) (lf 6241820755)) (lf 2023635) (lf 3359103)) (node (node (lf 4228243499) (lf 1112511167039520838) (lf 4228243499) (lf 4228243499)) (lf 139103053717661) (lf 114852675792889672658419772) (lf 109963646271546))) (node (node (node (lf 303109) (lf 8412724190796216795166) (lf 303109) (lf 303109)) (node (lf 68723570860077) (lf 1062977062656868360) (lf 68723570860077) (lf 68723570860077)) (lf 16443580645) (lf 3195163)) (node (node (lf 981871590655615122) (lf 1080969475228434476) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12027664488512300269574) (lf 8781641061171104284708) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 130307900350637) (lf 3342681)) (node (node (lf 3154452519) (lf 135805256138760) (lf 3154452519) (lf 3154452519)) (node (lf 1108003719927611542) (lf 8781650087062056714310) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980582645) (lf 756690509506084892)) (node (node (lf 1482931) (lf 140754065293392) (lf 1482931) (lf 1482931)) (lf 140202833862875) (lf 9335178535360133824700) (lf 123158725328992))) (node (node (node (lf 352267) (lf 9150368779262130241576) (lf 352267) (lf 352267)) (node (lf 106115557138589) (lf 8117414153830718210074) (lf 106115557138589) (lf 106115557138589)) (lf 131407277777063) (lf 3326245)) (node (node (lf 14832345243) (lf 8412580091001303466042) (lf 14832345243) (lf 14832345243)) (node (lf 12175328519692063621130) (lf 1062958370958917674) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 140203907735787) (lf 3359079)) (node (node (lf 7046766601) (lf 1112492473059868708) (lf 7046766601) (lf 7046766601)) (node (lf 6376087635) (lf 1062977062656868432) (lf 6376087635) (lf 6376087635)) (lf 2023639) (lf 963857191877132318)) (node (node (lf 1515699) (lf 846766893925957640) (lf 1515699) (lf 1515699)) (lf 6510338141) (lf 2105473) (lf 131956697399396))) (node (node (node (lf 1243022086335774724) (lf 9297996775047603634216) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 12953575611) (lf 9445723842328297963546) (lf 12953575611) (lf 12953575611)) (lf 132506789404873) (lf 3391797)) (node (node (lf 4362330141) (lf 1080987070233313366) (lf 4362330141) (lf 4362330141)) (node (lf 1827023) (lf 891816085681651772) (lf 1827023) (lf 1827023)) (lf 141303419363561) (lf 3482023)) (node (node (lf 7315234859) (lf 135802974158890) (lf 7315234859) (lf 7315234859)) (lf 68725987057749) (lf 17114833147) (lf 864785696656195628)) (node (node (lf 3825639465) (lf 130849266024456) (lf 3825639465) (lf 3825639465)) (lf 141302345490653) (lf 141304224751857) (lf 8486258964412544385052)))) (node (node (node (node (lf 286727) (lf 9150620974244193681436) (lf 286727) (lf 286727)) (node (lf 9224227824150620029082) (lf 129749620490248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13134568226422340206628) (lf 3211529)) (node (node (lf 1507481) (lf 9372062974519473537064) (lf 1507481) (lf 1507481)) (node (lf 140750441906360) (lf 8707755005684329529380) (lf 140750441906360) (lf 140750441906360)) (lf 16040943843) (lf 3195211)) (node (node (lf 88253503491431971867082756) (lf 5369126920) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16443482325) (lf 990900775847329862) (lf 16443482325) (lf 16443482325)) (lf 2056371) (lf 3211649)) (node (node (lf 130854635823270) (lf 1112518863621029958) (lf 130854635823270) (lf 130854635823270)) (lf 1135028616763703452) (lf 141304224719085) (lf 1116994972370796602))) (node (node (node (lf 1237127) (lf 7084324435803647606824) (lf 1237127) (lf 1237127)) (node (lf 68723839311925) (lf 1153051255569743880) (lf 68723839311925) (lf 68723839311925)) (lf 15906676901) (lf 3326235)) (node (node (lf 1286173) (lf 9298167914032467279916) (lf 1286173) (lf 1286173)) (node (lf 118210990497927) (lf 9445732855025110859812) (lf 118210990497927) (lf 118210990497927)) (lf 1135039063399416036) (lf 3277149)) (node (node (lf 15503532199) (lf 130849870561288) (lf 15503532199) (lf 15503532199)) (node (lf 8120885333) (lf 8781713137456840015942) (lf 8120885333) (lf 8120885333)) (lf 16980549845) (lf 109961633005596)) (node (node (lf 1482805) (lf 738675003700232200) (lf 1482805) (lf 1482805)) (lf 122610245099679) (lf 115457138711704186634747966) (lf 1008922874964869204))) (node (node (node (lf 1433735) (lf 7084360464600666636328) (lf 1433735) (lf 1433735)) (node (lf 139100905971885) (lf 8191246166121964421146) (lf 139100905971885) (lf 139100905971885)) (lf 9076870068535266394278) (lf 3244331)) (node (node (lf 1302559) (lf 131954818678848) (lf 1302559) (lf 1302559)) (node (lf 15705260238) (lf 122052099571754) (lf 15705260238) (lf 15705260238)) (lf 140203907735759) (lf 3228009)) (node (node (lf 127554691580068) (lf 98417297195044) (lf 127554691580068) (lf 127554691580068)) (node (lf 14832853203) (lf 1153051255569743952) (lf 14832853203) (lf 14832853203)) (lf 141303956283625) (lf 810740302104395816)) (node (node (lf 2023609) (lf 999889283538255880) (lf 2023609) (lf 2023609)) (lf 70925010329681) (lf 70927023808609) (lf 139654084100222))) (node (node (node (lf 10182981059645553131524) (lf 8265006128515753967656) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12819325103) (lf 891802890870800420) (lf 12819325103) (lf 12819325103)) (lf 132506789388489) (lf 3424567)) (node (node (lf 158333969612828) (lf 9298276029010826690656) (lf 158333969612828) (lf 158333969612828)) (node (lf 22549241934) (lf 8707755018878469062716) (lf 22549241934) (lf 22549241934)) (lf 140753663541480) (lf 3473779)) (node (node (lf 4094009381) (lf 129754385449002) (lf 4094009381) (lf 4094009381)) (lf 12839492374438441861204) (lf 17114816747) (lf 1116987275789402156)) (node (node (lf 8120639529) (lf 990895278289027080) (lf 8120639529) (lf 8120639529)) (lf 17181712606) (lf 141303956250849) (lf 9371702679952213475356)))) (node (node (node (node (lf 548899) (lf 9150341752166807830558) (lf 548899) (lf 548899)) (node (lf 1548349) (lf 1044956066809085960) (lf 1548349) (lf 1548349)) (lf 15638241507) (lf 3326217)) (node (node (lf 85231410240267290920763402) (lf 7084360466799689891884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369674953) (lf 999889283538616356) (lf 15369674953) (lf 15369674953)) (lf 1639378441399517284) (lf 3244369)) (node (node (lf 95119098552483) (lf 120952453488648) (lf 95119098552483) (lf 95119098552483)) (node (lf 5839151175) (lf 1071965570347958342) (lf 5839151175) (lf 5839151175)) (lf 9224480056518695862450) (lf 123155503644739)) (node (node (lf 1369129474180087848) (lf 122057803939920) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 69825498701903) (lf 141304224522429) (lf 1008911879848591424))) (node (node (node (lf 13356032135) (lf 1080958479843557416) (lf 13356032135) (lf 13356032135)) (node (lf 68723570810909) (lf 738675006653104154) (lf 68723570810909) (lf 68723570810909)) (lf 57731273482311) (lf 3244321)) (node (node (lf 4093878299) (lf 9297996781644673400884) (lf 4093878299) (lf 4093878299)) (node (lf 1035945575865442438) (lf 891816085010481194) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1135039063399366828) (lf 3211615)) (node (node (lf 15503581351) (lf 98416625795098) (lf 15503581351) (lf 15503581351)) (node (lf 1549304248956272724) (lf 1044956066809086032) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 16443416757) (lf 131951865561116)) (node (node (lf 134702859460773) (lf 84667764260872) (lf 134702859460773) (lf 134702859460773)) (lf 8265145767599913156766) (lf 141304358887647) (lf 131955757875286))) (node (node (node (lf 1204243) (lf 9150395800859894513704) (lf 1204243) (lf 1204243)) (node (lf 9298023808194401632412) (lf 990876586591518746) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66527500755045) (lf 3522861)) (node (node (lf 10551960982613777399830) (lf 1080987068756918336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7449747535) (lf 140746078945322) (lf 7449747535) (lf 7449747535)) (lf 9372026984762366017742) (lf 3195245)) (node (node (lf 58827831894059) (lf 1112510065246175268) (lf 58827831894059) (lf 58827831894059)) (node (lf 16846151899) (lf 8781695135152958406748) (lf 16846151899) (lf 16846151899)) (lf 1153058410315186360) (lf 954855490180513832)) (node (node (lf 1564839) (lf 1153011673150554120) (lf 1564839) (lf 1564839)) (lf 794717) (lf 70926889590849) (lf 8264852999531353325596))) (node (node (node (lf 10268893331) (lf 9371810772940340330536) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 1153011673150603300) (lf 17114325151) (lf 17114325151)) (lf 136905372803273) (lf 3522875)) (node (node (lf 158336117375006) (lf 98416625664008) (lf 158336117375006) (lf 158336117375006)) (node (lf 14430150867) (lf 999902477678149692) (lf 14430150867) (lf 14430150867)) (lf 811091) (lf 3408249)) (node (node (lf 11068532865973856059428) (lf 103366106153020) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 12839492374438441811996) (lf 16846119099) (lf 963865987970154542)) (node (node (lf 12953526441) (lf 1071960072789655560) (lf 12953526441) (lf 12953526441)) (lf 15504023779) (lf 9482770506747171700960) (lf 1080966175619760156)))) (node (node (node (node (lf 1335443) (lf 9371720695450234617886) (lf 1335443) (lf 1335443)) (node (lf 68723839311931) (lf 1044957166320730120) (lf 68723839311931) (lf 68723839311931)) (lf 15369789605) (lf 3277077)) (node (node (lf 87421711769747) (lf 1080966176693501996) (lf 87421711769747) (lf 87421711769747)) (node (lf 1867988) (lf 1153011673150914596) (lf 1867988) (lf 1867988)) (lf 132507057873125) (lf 3359063)) (node (node (lf 1026915284316102818) (lf 135804584968200) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 122609976631495) (lf 8707854103567829532742) (lf 122609976631495) (lf 122609976631495)) (lf 8389566565) (lf 1008923970718318603)) (node (node (lf 434227) (lf 129754385449040) (lf 434227) (lf 434227)) (lf 105784551419033653416149022) (lf 9445872513900345131228) (lf 1116998270905679936))) (node (node (node (lf 1188972292462395396) (lf 6641611585233067819048) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 106115557187757) (lf 891797393312661530) (lf 106115557187757) (lf 106115557187757)) (lf 108203214755541699262988326) (lf 3195173)) (node (node (lf 761885) (lf 9298023803242437673012) (lf 761885) (lf 761885)) (node (lf 745551) (lf 108857020432426) (lf 745551) (lf 745551)) (lf 13503516619794991923246) (lf 3375461)) (node (node (lf 7046766629) (lf 135800021450778) (lf 7046766629) (lf 7046766629)) (node (lf 6376104027) (lf 1044957166320730192) (lf 6376104027) (lf 6376104027)) (lf 974935) (lf 756691609017712670)) (node (node (lf 1098979476296319140) (lf 1062934181702746120) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9371950412022486253726) (lf 9445881521099734106334) (lf 131956428963936))) (node (node (node (lf 14161240211) (lf 8264979106917989695528) (lf 14161240211) (lf 14161240211)) (node (lf 8523358271) (lf 1071941381092147226) (lf 8523358271) (lf 8523358271)) (lf 1621353597059760168) (lf 3260721)) (node (node (lf 122608365592731) (lf 1117024661869101120) (lf 122608365592731) (lf 122608365592731)) (node (lf 14966972615) (lf 1071977664975962154) (lf 14966972615) (lf 14966972615)) (lf 9372026984762097385646) (lf 3342701)) (node (node (lf 90068884532266470469812234) (lf 1044925281490239524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 9224371956933029675162) (lf 8389615707) (lf 1116985076766146600)) (node (node (lf 2023591) (lf 120952453414920) (lf 2023591) (lf 2023591)) (lf 8657838161) (lf 141304359002353) (lf 7084306414808068325404))) (node (node (node (lf 14429642899) (lf 9298113868637915480104) (lf 14429642899) (lf 14429642899)) (node (lf 8657575997) (lf 8191201135623248773156) (lf 8657575997) (lf 8657575997)) (lf 7449976939) (lf 3326269)) (node (node (lf 2886000675) (lf 12012830728) (lf 2886000675) (lf 2886000675)) (node (lf 14430134419) (lf 1153024867290447932) (lf 14430134419) (lf 14430134419)) (lf 2007267) (lf 3219847)) (node (node (lf 15906349229) (lf 135802974240838) (lf 15906349229) (lf 15906349229)) (lf 139103053766813) (lf 70926889492541) (lf 109963243618356)) (node (node (lf 16711622825) (lf 999907975236206600) (lf 16711622825) (lf 16711622825)) (lf 15504007331) (lf 9482770504547611443392) (lf 8486367050803601473564))))))
set_option maxRecDepth 524288 in
private def p22373 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18d41e680f497db09f45948c1113f60b441608b1509361b5c36d8bed0dfe1b84525865b0cf6066c0ce823d0476060c09c813d035e080c02a8a8700360074052804902392f765948bdd15cd30160598a4a97bb02f45948ae716520b046088c0f019e037413e8c0517ba2942602cb2918220b046028ba785860afc5d386d4981f2ca4608827d181d30460b98b14981f2ca416882c1181e301436b86db0dfe1b8432d867b033608ec0c1820300aa006c52583590159303e1608bed180b126c58a4c01840a2b1a5f6c6db0dc219ec11d8be3840a2afa5eec49b0dae1bfc31a80ee97a308145614b2997a2033c5fb82d516522bac57780dd14860b0424d86d50dfa18940588ba585860afc5d24b2996520b545ee827d0dae1bfc31a8bd1019e3012594cbd1019e2fdc16080dd17c6300459480b314a22fb452a4b2984fa0b045948a5114aa126c1f286db01ea30363708638965309f416182c1057e2ca424d86d50dae1bf437f86250c6a026c07a820507ca2b2a594c27d05860afc59883e501ea2ca431a4be397ee2f4406780dd136a02cc1608be30936280a325c64b18171bf432c4be384fa2f8a604c6ff0d5530065e880dd17ee033c60085b701c60b4416182c1057e302424d8a5104fa02cc108865b16531bfc3138ba4842329440cd819d0306051c59484e709ba12441088ac7113f08143fb8049113d302606786d70dfe18d4603c27d180b02f40774c0185ae0b045978a53093609f40598be38dae1bfc31a83e101e92f4616b8bf717c60b5416882c117a22bac5798aef15e2126c5fc86db15d21b8435782bf07b602fc1b94bf18a8e0c9a5e8c2d717ee2f8c16a82d105820afc5e88a0317fa126c60289fc97a30b545e88bdd0dae1bfc34a8be987c20bd25e8cbf717c60b0415f8c0117d2126c36d86e10d5e2f445f88b2297a30b045fb8be90936301c1688bd10b6e0eec1668c0897d32c7c1ed8be8981309f416882bf0dae1b6c37f86e10cb61abc0cd819d0306051c26e84e7163a2fc61ed8bf097a32fdc16083c117d2126c36b86ff17a12fa65f48b1e980f0b5c16082bf165e2c8424d8c0587b60304601c6db17020dca600c27d05ae2fdc5f182d105820d346018b3316620a2c24d86d70dfe196c34a819b0306015400d82cf0922300456589910b7a2ecc10688c9015a081452a4c0385a20d3413e82c117f616d42db8b2f09361b5c36d86ff0dc2196c33d819b033a060c09c813d028e01545488b2b003a0b3c60181af017a08f2601c1210832124a600c3bb07820bd25ffc20502b92ff64ff8a05140e2fe61a685b717f12fee1a68bf987ce0eea5fbcbf715de059c55b4bf782e605945634bf587b20bd25f9c52f0b412fc6060837297df10a414d4be385822f8c5f6c49b0dae1bfc34a8bea97c72bbc13f82d117c60b5459285c705160f945f48b1f069a2f6a5f5c3df05e92f8e57785c707822fa45f18b1e97d32bbc06182bf06e62f9e35786e10d320bd25f1c28b17c52f96340869d05e92f8e1e0827f17be0e145f0c04911512f7e16882f50d361a7435d86810cc218f40cd80f9030602cc02a8a51003616a25eec2c1164a2bac0b9849a97b70eec46b8bd9976613b25ebc2f517ab06745e9cbbb0d352f4634a82f4979f151c2a183be979b151c2a183b49797074c289844e979306bc0904bc787be2c8a315c6e10c552f1624d8bc3877a1ac25e0c1ad035600825dfc44505720ad25dec57909352eee35d866097731a7435982ed057e0dc21e5c3cb17720f241e98b5297730f2c59e83c316890f2e1e583df07aa2cd25dbc12916b91b761ed82f4877b1aec36e41fd83fa02321dcc3bd05920ee25dac2cb059a0eda5d9c4cf098e0b3a5d8c07f0649170e2a185c283eb069c0fa81bc975f183c01d46918d220b1a5cfc6f30c21155e2a081fb08ee155a383cb9f0e0d2eb637f86d6841706841054bab8e121c1a5d4c1d905192e9e37e8625174b016c04c4ba3810219ce17b832688d31c24339412f88d204bc2284ba1882a145a3d6c27509b518c60e287ad0c612e7e38486f48c931b9c32441c1834e07025cec46f09e12e6e0d381f103792e6633386f68dd31bfc31a46cb8dce1b2a305c60b0dd213e25cbc3f708a1199e3828666972b182c33581c48d8f1c243634b938a6a06fa0ddc1a7037506fe0d381be84130684104469f8e121a7a5c8c6e10c3d16a61a980a68373069c0dc45a58b5213f42d24b8f8fbe213c111885c971b14b42d3850b08652e2e29785a69713151409983ff089d1ee627e850d0621023e04781cd010d0a3e03d808685170a3c0e4828a8f6721dc43785cf10e51b460fe81508c0f181c36847af83f6155a3d6c6f90cdd054e2a384c7059e0bf41d68571064a07642e1414f829e072c0a941ff83fe1552196c7ad0f661ee419687c08f5b1eb43da832f0f5d1eb619883330f592e1e09b83f7089d14a62948552970b011c0ad4b838dfa192a5c0c6e10d5d2dfe01281410079194e303865296fb122416746458d7619125bdc3550a2d2de637f864c96ef0d641674b75805a00f25b9c4830312056a5b8c1f905191a1637e868496df18fc37f860e96db120424c4b6b8dfa1892320c6f30c812da620584988a430d9c290858896cf0b9426f4b6584e615cc1074b6385d2015208cc11900412d860fc808c96bf04bc2274b5d87e610f208bc1170041) (ReplayFast.packedGroup 6 0x2cc2d48a588bc308ec11e81af0bc1227e14582d3113e09f45b28c3382ca2b4a5b2c2d3069a0b4416182bf104a033c06e8a5d01662d942bc8bfb180f08ec04d8b6b0cf12fee1028ad296cb0b4c16d8b4d1342267c1688a4e913f0d3414582d1058205cc13e889f09361b5c37f863516ca20925edc2db05a62e9452f482587762f6c5ec882496672ccc453489f85b60b4c16885790afe269c5a889a5149d16d602e82db05b20b4c16885b516822d345fc827d019e037452e80b3182a15e45d286250dfa2b4c33c8165181d16d602e889f058205cc24d86db0dc219ec36b86ff0cb618d416c82d30b6a02f413e82d1047608f40d78c2f0bc309f4505819b033a060c09c813d00aa2a5c00d801d023a01242d48acf040a29622dac2c102e6126c36b86ff0c6a0b6c16982d10b6a17845fc8b65819e301a565c27d01dd178613e82d10bc2033c06e8acb14bd17865fd85df0bc2235c412c825114e03a4599c0491001227e2bc805d0b6a0b4c16c8b6504fa26644cb82db168605cc1688a0b149e0b341a98a591666227c2738bdf167d30c62028498913f29644cb889e96cb02bc059838d06a6296244fc4dd16ca227c56747f780921fda599c18303362ccc56745b585b60b4c168834d182a0e341c480af018e09f452f834d05a216d2617c0cf01dd17de2db85f695ab081456a4c2d8dc2184a615c30906e130a606a8c27879a03c2612c28507c603e25fbc3711653302434a405d80ba2b9c5778b2917ee2ba41ed80bf18461bfc34a86dc98470b0415f86d70d5612641b88c1f880a3066182829e8bfb1b5c37f86948bef17f42fb81fb050e038c0c683bb059a13725f1c18303352ca602e8ae705aa2bac16b8af117ee2bbc594857905a20b041a68c1907820f9c579828b050a2f8c5d98beb0d2a1a5c34e86ff0de61a0436b86a30c7a126407b8405019e0a7c1df8305183b0c4c19a4c19869a0e3460a8af305160a141f28049114530565fc80e1181530460348c058c1e186e37f861a97ff09f40214bfd8cba1bcc308808683f32d840fc8be583b20a1a5f1c08f0f392f7e13e8ba3828e010e01180431663067452ac6110de61972527ca4f07112946187830d1801293e1878985861a308240fc547174516d6187830d0b6a033c4c845b5979e0edc193807f0b69206e31286fd0c3201a23ebc5fd0bee07ec14345b5979e0edc1dd83270b6a07540418517059e1004010461d8de618723eac77d044a1e121cbc12d031d0e560a380878046010a03dc1a904190176594857900f62c5460e81730afe2c640438c150af20b0c160827d00ba033c1ca80d9018e0d4c1c683c113f603dc31a863b0c721bfc35d86e10c9a1984309819d028e2c4c2738abf072e08a40af861f800e003c01d43978e6e2d844004395819e09f4602899114950cae31282118dfa18ca02ecc1505a201741688b1104fa25fc16182bf180a292c06a821100aa00bc19583c1183618d437f862717c50cae1cb8049071a1f5c1a7839506561f521cbc819103620741cb85e5103d08465ff8a4a810f2c641f3834d071a09f41c48305010e031c525805b015e27ec01180690c3a1bcc32e8c10810f2c641f3834d071a031c1688b1717f2033c0708a5480f72ca416a808700f62c6c2c28b2480f72ca40438c1f05ae2fdc168807b019e038c06e861f163e2cbc598827d07b603042db8c1b0c76280c35d86610421187e2c28a4d01660f845f2407b9652021c60f807b163e09f41ed80c117fa1b7203dc2d705a216145908b230b6e09f403d8a4d06b20eec05e8c1880f709f416b8b210b6e0b440598c1907760ee41aa8985064e0f840e681d900f60a1c3cb408797ee0b5459485790c3e2c9404380cf17be293c0638353071a0f0452880bd18352f9660d8a5197ca18f2043c2d5182a0b445288a4f00bb031c1a980a70036017402a82cf010e132405e873694a30b545284c1987820bd45fec0f917bb1a745e8c6810c79294605982d113fe09f416182c1057e016c0118a510de6187403381af044a06c404e8a8b0c4a1bf436a86590932066c0ce8405030604e460c812094a318a45e8461f85ae2ca42bc82c3057e187c06780dd01c229542bf8a5107ca02cc60d86350dfe189c5ee4a5585a22ff46058bdf14a9308660082ce98170d341f385b707120ed4339c5470ce53006248848f0a2d2ffe0c1819b181630025feca5317bf09f4565c0b313232e944c6c6250dfa18cc077461f97ee2ca42bc861f0afe09fc1f2898d018e2f7a4c6cb290af20b5c5fb861f0afe0f94597898d0b8e0a2c13f834d05a229441678491158e084c5ef82050092227230fc34d05a2187c5fc828b04fa02f41688991018e029c400801b059e132402a499193220b4452a82cf09222b2c1098205113a01243f94b338cb62de45ff461f85a20b5c16a8bfd069a2ccc1f3827d071a0e2405780c7060a294c02d802300d2187430f86f30dc21974309819b03060154014803a983f15fc2c08b1e983b2c542c28b0e983709f407a4bd185860afc02d8bd10139306600e8054982f07c41434c1598262c5c16e8b1098270b5c16a8b269823066c0c48abe8b7b16f41dd456d8ada0832607c205047530063128ba497ff0b0c1608bfe97c72f8c04d4bed804600ea5eecc0101352ca65948ae7017a2ca45ee8bed019e09f460882c116222c5424d86d70dfe)) (q (ReplayFast.packedGroup 6 0xb6457b828515fe09e44bd8977005a01cc151804180822be2151c5b709ce2d9c2fc84470aa2078a020c147008101ce142827b050609e403941f581e6017416982d915ee062c06e8a45019e2bec16081f50af20a3e5d3849a83eb017416c82d301e62bdc0c580dd148a038406782db15fa0b446058aff050a26420c5c05d05a603cc16d8afd15f60b6457b82d105820afc1518af505560d640c5849b0db61b84357837307820f741dd85b715fd062e0fa82d905a62bdc155835905a227b416d8afd0afa2bfc2db85b503160efa0fac2d905a62bdc155835905a227b401682db15fa0b0415f8279050a0a0c13d8aff0b6e0eec1df83c1031601cc601849a80e715e42c18072831725ec02a801b005e029c193804905ee0a3c184876880e72bf40c1818b031a153c57e8af715fe16dc4bd8977028e07d457c807309ce078c2a885f885570b4c16889ed05b62bf416c8af705820afc52282ab09361b5436b86db0dfa1bfc37086250c1e196c357837307820f7457f85b707760b3415e80eb033606740c1814709ba139c57c42bd85a627b416d8afd05860afc15e809909ce001457c863d828e2dd2155c2d305a227b416d8afd0afa2bfc15585b500aa00bc2fb84e717462be22fbcb3316c217ce39b80490ed916d616d82d315fa00b416182c1030606340cd8ab90cb6197437f86f30dae1934308849902b6101400380fb01fa29ec01c8139028e048457c84e7182e2cca155c2d3148a27b40168ab90556064c020c5b50dfe183c02045b587ae308a155c2d30afa2bfc2c1857913da00b416d8afd05b20aac15e84e715f2051c2a7c1990cba1bcc3088040857b1f64024881c855709ec141827905860b0406881f50332196c32e86ff0de6193430882ab02b507d657e8af715fe16dc4ba89790276051c09e81c515f219ac33784e70e121be42fc86650e1a153c0d985b3118a07d43e742ab800e00e2151c2d305a227b401682db15fa0b6457b834d17f22bfc1458285104a0f0444f42118dd613e2079c05d05b20b4c16882c1042203cc59a8b410b0a03040b9827d09361b5c36d86ff0dc218d432d867b047a06bc617827d1416066c0ce81830272051c09e8055167e2a5c00e823b88520482079c21100ba0b4c0798b39018209f4619823b019e037452e82a317f60b0c15f8c068547017416980f3042208ec06e8a5d019e30cc13e8b39018215e42c08b4f17f60b4c16d8b4d05a20b0c15f809b0c4a283c37e85f30c66051c07a8b470782139c2fb423b85a630cc13e8b390182283c11d835905460a2c2d28b4f0b022f8440142a3805a09f416982db169a0b4415e85b707760efc1e0831301f22ffc31d863d028e1aec3408b470cc21a2c273819b0556060c21a8b6684770b4c52e8bfb04fa030416182c1057e0a8c11d867b0cf21b8437e86510c4a16d2151c2d314ba2fec13e80c10b022d3c16982db169a16dc52e82d1141e267c1518055005e17cc0a38b4709ce1374599849116c2084c3c645f385a60b0c16082bf033a196c37f86270c9a16d604e801302be2b4a151c2c30582060c0cd8ad30cb62de40ae40f38422017415182d301ba03cc1c2c0b30182295a079c2a301ba033c0b982d3058216d4079849b0dae1bfc31a8aca81e709f40b982d105860afc2bc857f0b0a2cf452b83850136189437e86590c6617cc59b84e701e617da2f9c19d028e28222dac17305b60b4c1608b3b0b0a126c36a86fd0c4a2f6a151c0bd04fa05cc16d82d3058216d41ac87ff0546126c36b86db0dfe1b8432d867b0476080c056801b17c62d8a151c2d305b60b442da83590ffe09f40b982c1057a15fc2c282a3167a28241e085b7005a0efc5ff831301f204e40a386350c7a2cdc37f868109ce1b5c3458b3309320aac2f98405086a11ea3ffc27d02e60b441608b3b0b0a126c36b86db0dfe1b8432d867b033608ec3fdc183040601542f0c01b015916d6168827d02e60b6c16982c1057e17842da82d305b61784066827d02e615fc2c28b3d14122ffc0a38b3709ce2ccc0fc873685470b4c2c28a090afe2cf42bc82a28bc309f40b982c11676297c2c2849b0db61b8433d8ad5047516d624d86d70db61bfc370865b0cf61abc11d838506e60f742f083c10b691786530820515ad16d613e85b707760b342da8205136e066c0ce8183028e13742738a5a8b6b27740cd819d0306051c26e84e715a10e1652b820515990a8e0b982d305a217dc2738bdf166d08462da8b6507de01742da83c104fa084405e82d3168a283a079c3c101e5084605e805d0b6a2d94145827d069a0b6c16982d10bc22f6406780dd0752084440087fb059e0a8c26287fe84230f0416982d1070a08442bf88e111a60b3c15184c511b908461088a6097b309f41a6828b179e30d440082cf17b2132424883bf00aa00bc193850105ee16841c74c3582e609f40478ba580921d9a5b2c05d0b6a02f41f383c116c908465d28625042203ca5b2c27d05b20b4c5058b45805a227e07c86390dc2184c5f645e196a213b42bf8801070a23822dac05d0b6a0a2c16c82d305a20b0444f8b45168215fc13f817309361b5436b86db0dfa1bfc37086250cb619ec2f080cf017a0b6416d82d316860b4411d8b6506a62e9452c4b65840626644cb8acf040a2964063880301560e2c167805f0a5e30022f0c19b0306015400d85e1015e) (q (ReplayFast.packedGroup 6 0xad4190806100422e240998429020d0466522805b13da008c3af808f18b60ae457c8033028e021c30786150c36189c303806918762bdc08c8a7b029e1c9c024874d02c62ae208cc305053e1014230845f0a960ccc21a8aff056e0f9c18f83210eb2018408c475f95ce316c4f680230ebe29140638353059e111c3098c0d188631762d480a90036312e2ba8c4b00a91d7e4f68ae7005a008c02d808f088e183c306861b0d0a01a41828299053e0aec239842908ea108c53d8041027a0a9c197875e98b70b8c62ccae713da008c1738c5790062bda62ac13307fe041a629c47f09311ffe1a28c3b078e2dac3ff4c518a5a10ca60ecc1d056d313e16e866c989b188c3594c4b84de01ea624c0fb0b61311e00f8057024206bc03340e181c2038c0f14c4585fe2fc2621c0cf01ba03c41e68af69007111c01682d90632200a620c2cf015615d403d4303863e0c0a61fc0cf01ba03c41e38af6987b082c33b84f8987703541a580989873120c5c24031805e00c40f146f985b61be261bcc0b059d30d62db83f0986700dc0f14c2f80b601a2616c48911b9308e1c780ab04e215b25bac14116e91bb617086ec982f108c14d4c1582fa012a609c4890d5d302e246848b0a2d301e29a81c0980715e41b74bfb86320a9a5fcc58b0a2e12341674be389060b1a379c48905c2138c3794be1803e047a5efc42f05352f6e20d842b052e162c1c78bd9894a0b3a5e5c35b0a2d2efe25785998b32162c1674bb784de15b25d8cb9f00752ebe2c984ae974f10bc14f4ba188422e825cbc3f7089d2e1e361866e96ef0b2c2584b7385ee0c925b3c48909c612c25b2c3450139238619f88e096bf10ac25a852f053d2d761828068969f1a143064b45896a0e1c14f42fb85f60182599c5b707692b5602d80b901312b2e2be849c932303f45c242b1888a0ac2470c3c306e123761728b7691a71804306803c918b14cc219489f804e045460f806e904b15f424d481d890203f430486909007183434282a68fb31f645c247ff8d520dc23ecc6550d21106608284188423084436447cf85c600cc3d7c18300a9040e08180208e0b126c16283728e07107c2188516802b2dac1a28099002a19b237fc3450dfb016c04e46f9887206ca379c44509b5106620c844108051bc6171803300a91bbe2b9827300f51bb622282b48dcf00cc3464153899e054a370c2d305dd0a8e17482a2841f030410745bd85ca16f2369c53d176d0566023815882bf011c0af45b38a7a2d7221fc53d087d10f629e843c82bb011c0ae45b1808e2dca18ec53f0639153629c854c8a7714ec2d845af8a7616ca154c53b0b5d025e0228096813b011404e409b808a026a152c291054906ce14882a88133011404c419f833e06ca153c291054d15b60d4856c8d9f0b4c609468d85c22efa341c2e517f119de34186768caf1a0c32b46818df21a320e2c6f90389182634086088cff1a0433f46558d021952323c6810c8d18be340862e8c471a0431142c78dfe0b1a00cc6ff003118fe37f863e890f1b9c24346c38dce1b0a108c70504211b0638287028d771c14360467d8d7619f2352c6e10d49181637986048d6b1bcc36746a38de61a8a343c6f30d0d19b637e866c8c031bf4300468f8dfa1ad227cc6f109f11a3637684f88cdf1bbc27c44878da6121a163c68f058d19b634682c6838b19bc0e246038cda071200cc6030031182630480188c0b181400c46018c0200622abc5f10aad04be2a2812e8ed30bfc5d8470f8a8a2e5a294c5410a511c262a087ae83ff15040ff46eb8a8a2e1a2dfc5430b7d08560d48214842706a410945c18a8617022aac5410aa9154e2a085528b8b150c2e24061835a01820dec1a7037911462a2845088a7151422946e98a8a2d7a227c545089d041e0d581068647151c19143258a8e0c92194c547065114262848bca8dc70c3c36bc431053d1abe17082ce8b170d442c546ab8d761b8a345c417084e145a33dc2bb053519c62d684c08cd711fc26046658af2198e202849c8c2f1a0430b46618b0a0dca328c3d701f1164617c835e8b170d3c28b420d86a616442c58651041a02aa328c05f1841193600780388c73071434186708c4f1bfc3134625985a18e2308c1f7050d17de37486aa8bbb124416745b98236053a2dac02316e9153e0168bec888f00b401d43278ae2170a161c58509350af644688870b9e2242155c30900d10a8e2dc818d09b90a3e0168bae841f0afc2c083dd06e507d60d4820e8317072c0c7415b84fa066a079c6810cc5017617b85168083017416980f315f601040b38ab88083017416980f305b62bec16c8af705a20b0402080bf15ea056c2bc849b0dae1bfc32d870f031615e41a68afd12f62fe457f828b050a066c4128183078201542ee802f0b560b3c1df8491064e14042d0415b85a60b6c57e82d915ee0b4460a8aff050a056c0c5c0dd0315056e16980af05a227b4016815b00aa006c2d4818b816229120adc2c30582060c0cd8ab90cb6197437f86f30c9a18440ad8073800e00ea020c05d05a603cc57d82d915ee0b040c580cf01c603740708a4503ea0a3c03982d315ea27b41698afb0afa2bfc16d8afd005a010427385f680e70b4c5228afb05860b0415f807309361b5436b86fd0dfe18943078099000a003401d89ec80e70b4c57a8afb13da15e416d82d315fa) (ReplayFast.packedGroup 6 0x13625ccccfd173218c2081c03702052fee16c8bfa9a0315842c44cff8a3611740f7c1ef0a9933f628e819e837714c40dd4cfb88d2082a293c5270aa533e62e6881d8ab614ea137c26f04290576013881c82b3199c0cf409d97062dac0ae8159058a004c04e4cf78b121b0437b4cf58ac614ea5cdc537173507ae0cc81eb033533ce0658ce499e3031c0254cef81fa16c2676c3dd050a03e2675c033004133a60b78cba99cf09f4060865099cb05e40254ce384fa03e2670c08f0ed5337e05f80f099bb0cac56a4c7d890631f266dcae705e933660128446999b00b466686e0897b041c01043a180661a6c1d086ab058a12f266bc05b0c36019a66ac3090669334e3518696803b00745c482b496eb00945ba4cd1897e1b9632a86e4999f00fc6028066999b2b9c01e4ccb841a1a5a664c1f30371331e0608c1a898710b420e851687430b8c34d86930d561a3c1d0839d019e0c4c02a82b7030610d42614c9b878a326a31cc1a104c218e221fc3f3087d169612585a4998b0ba4019844b0569330e16b82f099830d741674cbf885a10742c54cbd891231d419382ce884b10940be8b66836f047c0928105036e145a65dc27d0339198606083c7067e198265cc49f094e20da65bc16709020bc42fe84988cd319a42d944a1859a12841c74cb5805a06ca659c08f0f5132c617b8caf81020c92656c425096d32ae297831098670f8455ccca505e91b461a683e7157100d601a8c3283fb07f40ee86d098db031c6364ca981ba02b2643cc0d190d1e4e3c9872c994f06c439447938efa01943c94ca595ce021a651c03305c60aca158c2e1056129b615982df07dd22a61f082ec914311e40a7489b8196012a44ac703053d1a662228033064a0ada10fc21f1152226c10c88a0843f087c44e8225112d087e10f822f112901e60b9816702e229b203bc07900ee0082315c62b0d31045609f81b1022912ce27284b2994319043144c9f882a162a63cc07f00411eae22582b68e17156c63c85890d821c2a3d3c7a50f4e0cc43d54c9d8792326e16a82f29933051c09f89d2992f0b3427284ae8c6314743184c958a8a150c26b4c93806a0ad2648cbbb12ed323e15f82f0991b11fc16b866c8747033c18983a295fb2bf41784c8b8d2a0bba644cb81190f1a641784c85867e0b541634afb808e2bea56ac34515a9320e18488e08cff19fc3594c818902057a2b5c137089d04c60108bc10262078a154c5690ad60b3a132c265055131fe00e812298fb06240ae4c7b8ac6082a63cc55b055131de26585c48967122425945678ace170a63ac34d05ca0b3a639c2d705dd318e19e8c6298e31b5424d466981fe04ac5c246498c9219a2611cc23014d31be16684b098db0d4c1c54c6b87ce2cca633c3e118ce00ea634c02305a60f842238c6795ce0bb2632c3530155318e2bc838c96670b94599447b8a8211ea630c42316cd317e288849298bb0c1462dc429053d2f265e4806c95ff1234245830f061a145a00cc0fd00312bf63368692903b016c1a2881c95ef05ac57b4af987b60bb257bc4810816126408886478c8e1b7a57ac02516ea1b84573c6170d392ae62c98388948b10bc33d411181fa04424f6c6870d2d25ee5948376876f0b9c1db49778d360bba26ac345058d08360118bb081b30f9c1c640d793da2b9c06b80af05c600cc05880bf148a2bd41a982cf09aa037406c8977057208324bbc29905660c34192420d95ce035c0588a45015e02fc57a835300960b8c16784d501ba2bdc1e680db019e023c57c8147010e18543098bbb181a03dc1428aff041a053c3ae84a3030108361a982cf01ae02bc025816112ee25ec3718ab90332062457e8c01041a0c341c74ae795ce035c05780b1017e008c5228af510060d4c57b82e701ba31741674c598c9a044262bcb6f0221312e012880297c70b6c5f14c43827a1d3261fc35706aa29ea61dc3fb16bb04c40834b4f890219b257dc481058d25e62db84d692eb0b84610475f8902059c5c246f989022e12352c01317091a262be83dd06ed18c60f4854c8bff07740c745498a9201a22b9c38d071614bc2b485168a93003401d44d580660b8c62580a889a7016c61d42738ae609cc2e043ff8d82161a08cc0cf01e1045e352868881af035c01982e30232045c14d8299056614cc17b8310822f035c01982e313da008c08c8af505722be4047830907ae045c0a380cd010e183c309861b181a1a940348c3f0ca20cec19a805700aa09e41428549062600840988aff056e0ffc22784cd09aa134c2ff88dd07d50c6e31280f081af27b462c80d684bb0d741ad8a7a81af2b9c016802302322bd44ba89790076183c30686130c361a1460686a50df22bf416d8133054e06cc21d830907ae194419d831b00d203c412e81ed00b618c406b46f980462b9c016803b0c26303408c8af50df230fc3af8c5694f7106c21585168ebf1834342860f175a2b9c1ac88dd08fa122455c8afb02ce010441282a715fe0c4c2db83be8df3008c01d860f0c36046457a8a4500b60aaa30cc02d00461be45a7803a8267008c40141198ebe023c08c80c700661cbc08bc04b13da008c15c8af9028e021c393860f029e186c08b811b00ae2d7414f411993da008c3af8c5b12ee25ec522805b02320a6c14c8305061e0c34034861916d630ec57b834d059e0fe460080330566)))) (q (q (ReplayFast.packedGroup 6 0x1ff60e881c7050e1ff44818dc5128a009409e8bc1006633344b847fd84fa05943fe827d1b8a140c0e981c70a2a07540d481a7029623e46e3814712ba108c14f808d07c21f543cb87a107020c423fec1651b8a2f040e981d1038e07540d481a70296225c6e3813f027a369421188bd114a231c11180490ff9371e0d481a71b8d225e0b281a9034e013444b8dc7905e01245c7489782ca06a40d381ad027a043444b88b50092081405288f69b8b05f46e04dc381622a126e0c1ab034e10bc0914899836205a444c423b8356069c11d49ed85da27b468147ff86121ffa055c0c70155332e169802d19962be2680c5231a0112f622a84ea889305fc02540ab86a602aa159c03305c60acc15a8769089212f26cec42117f1002e005803a9a931554196401580660b8c00a4c8d8282021a00ecd9d13dd0056159801d1a91004605a80148017002c0088c8c86370c6c043429d8daa1aa424c8371080a0c1414e4dbf81021bc2642c011190936f615c8bee867310d422d8339056d317e2868c5e9b770f8c3df4219819e08640774c9f8842327a61cc18318710b26164838e9b73101433d4db78d36326a68fcc851a3d36d65c88613088d36ce06e8054876f0d6406e83b69b6315e41bb4daf8b2612da3d2c3190f491fee07e8d570ff63202668c35901ba029a0aec04702b91af6061858506ed19d633a820a8c5f165c682439f89a60e7c31786bc8d73120c6688c388b4314342d046b7804e02f40d880668d0f18fc31a434b8bfa314a09ac16b0221026618c80d5073e0d2c05986b70d72189c34381350131320e0578c8286ff0dfc25a4b53891a1702252c3db16a5026e2528388812f025c04d8013058a057a68ec3df1a3904d60068bfa826304c409a81e29a5b34b450a83cf143936b6166838e8b7b167425a44a18b3a128206fc0df0b7936ae13684dc9b5305040884da786be0b3a175c3cf05d53696493892303c500d601a8321056d368e2a184d89b430cfc1b74d9f858a0dba6cec33f13e10ace01982b29b370d4c064838c9b3336641c74bc9802603ec5e44b0b878e2c2a2f0c3590bc136662cb83ee8483099c120856c9b2f0414010466d85ba19b26cac0b900d12f0e5e1849c95fb0d1457e4d938312120c07e87d8969f011c5a74d918872117a6c7c5fd09393566134818e9a4316142fb432b816634841958d589b1b16c43258d68931b03544c684d29b1702f40344d8982c62b4a6c3ccf301ae19fe13e8bc48cbf303432f45c584da171211ec67f04792ef6063835300962ef41c74d858aea084a6c1c44d056d34861028d2082b709f40ad87cf01ed2ef60b08bbc9b0319340874d7f8362043a6bec173197535ee08284029af311f43574d778902059c24d4c4f808e313a6bac27d1ad1331e6a98cc68fe7081405987f29ae702cc07c40d9869a03626b8c05109b135be0c980f69adb05cc2c28d6b88fe126a382c1730b0a03043824d69831205940cd46cb8d961bea692c0451a491c7e38f8c848bff07642ff4d67845e2e626b2c2851731358e0d381ab024135861778bd30331357e0eb80e49abb059465d4603830a061c3014d5b880a2db20adc17302b5356606a8c1a9aaf12040b589909a77059469d44bf890612fa6aac69b17d1354e0cd87cf819e1f3a60dc0b3183535460718d4f831a1bc2698c2e31a6135361de8b6c9a9705cc1614d498ed200825b6c16716d935161a28d448bef03e42fb83769a8f06242604d45816a0dc22d4c01b018e01342d44d43831a038c5b14d41808a0d1457c8c8d0d25005657c80150d2534fe65b89da9a7b031c1a9838e978b02f407c481b89a602c402d881a873f03541a5839e8cc319842c28bc49a7709f405982050336027432c41b582f206d269cc0c701530d4c054466d808a19b269bc0c9015112fe0c484be9a6b0a140ce4d33952a2cec61c8acc8bc303742f08b629a6315142a38033056d128625b84a1096934be16b82d3140934b61e283d9144934ae16982d513fd34a62a282b6987303f461c4d27936e134c5054d2585aa19b61a5866c989f0cfc2418c4e9a470b5c1698b209a430d2c06a809a815706b40d480aa96a70f441f28b5281eb064c07a4bcb86ba2f2a68fc695193534762a5833a9a37195434e41b5836a049268cc2cb096911ee2a2847a9a2f1804306467185ba19c208ac02702290056022801499fb0b4c57c4be3808e2f8a3ffc0b50ffd2e660f48b9899f307a467e425f84be33e267ac26319e91eae17087aa98f7098c63d46ff81721bfa369c4590da5106624784188ed3151c3b44d1586a61aba689c28503352d960d281a116c91eb63d684d68c130bbc304869c996b0b4c65a4d0586a603241c74a8587c203c24fcca8513f118ae64e862b09a52c3616f82ce86730c4c19c4b0b867e0dca579c60b0e021622269c0b109a51dfe032877e8c2f05f425a45499772185c3118548950b2bcc06b82ef0d2e2e7c0438147027a2c2c5428bef05723412579c0d705a60b5c5798b0d00661a345858d1187c2051c55c4c2f816230ba683c0251a0d343e012813d19993436295855289bf30245d684df06e1342e320865c9a130c341bc8c20807f184c01f4d0782822bda682c54f15e5340e0168bfa99130dc416a8c88976f008c2a442f3994a0bca5b7cb6f021d0c8e17b832289bf0b1424c424384862eda26cc4df0596) (q (ReplayFast.packedGroup 6 0x9432d865d0c7e2e7c6c04039804a00e2555cafd1556273257ec13f027a285a04cc2d901310fee1fd810695df00946d44401820e144428584011b4d2bae0eb81c90295191e09a864716d92ad661f8c36918330fc25382ce917302d4614434b8696330a45bcaff053d22d605f85489043300463a477f8efe1cba11ac18d16c507ce5cf861d176d078e0d381f303c508ae46088b907362082113c235044e22d210dc21b046208ac45b4ab388362fe2469c291005a234a551caa3156304f4555c14701ed2a8e4f9813f138d064e2e8819295330894680481b8046206a546c29117c510760b18cee85f7107417d490384c6240a1d4c081075101fe03f8c44933f02144cf469985c21a623ecc0470fb10e8616e83a0950702f466b4a818046333a0dbcd63036d15ce166857294ff15bc16749f593ea035a528c3d3185527d64fa83e105ea294434b8b9f010e04f40a38a831b7a2c1a53ac60d17d9294657782d307c20bb44fa8697173e153c5774a3b85e227c61828bf693db336c5f64415882a367217dc10508960bea4e8c9f101ae30cc06b8147027a2c1453f8bef057231a45754977827a30ca2a4c0230a9125c626b87ad064d257e14289f892b70b2c25744ff8a2213fc18848d999262dca1d4c3a916e51be6268819584ea17020c9c5c90b9e236207bca9903262ac437c8aab01ee2a8c64d8695175a0cfc1e4819512b6257c53a8afb196e35dc14a82930a3e10442bd8b8683271be455580f71546326c34e8bd10792064c025817f1502030467141938d2a302407b8aa30df2320c55540f78df22aac07b862b147503de37c8aab0792274417a8697173e2fb437c8aab0792274417a869d17a225dc0678c27015e03dc34b8b9f010e25c41a982e3059e11f434a8b79001e012c0b08193170a29d24bbc97106a60b8c16786f915560f244e882f50d2e2e7c34a8b7917da003c23e80c7009634e40b0820302be29d24b8c9d10df22aac1e4819513da2a324b7c3c5067e32224b2c405053d255614f804b095a0e3a4a1c29f095e0c1460147af87f210ca37cc943156229d40b389d112aa1a5434b8bad0c362de45cf8b6d080a0a7c1828023185e2fb451d800f0052037437c82e70f5d258617284e109b616dc278495d840631f24aac19505de2a624a2c3591619250e4a1802313a1250e4a18aa3128a25260658448928b2a644a28a811292031c4aa8ab50da209f45408a3b07c20c1402d80f90c6a186c6c54955832a0f941408c8701f125264aa85931291255606c894995022ad4140828b0e2a13bc4004945815e112405e8a809287274405f8a990a930f6c184854892832bfc167493781ba0eea499c2991233294463a44b387b60b4657c869518122eb4382420f82fe165425941959232083c5588a9905a22a8c4e880bf07b62fa434a86970d3a30245d68b9f17a2021c16082bf06e21944182819518620a7a168ca9905ae2acc168834d14ea083c558896112ba2fa434a8bad1aee2db4494c579080a0a7c5278679861e3422107c20f0cf22a32107c20f12332aac16a8a98841f2a6416b8ab30e2a2a8c1ed8c1306aa0d5c15f896112ba0bd434a8a7b1812083c55982d71531083e33c8a8d041e12242bc89191556237451d80b506e60f6c54c4919817e2c2a33cc2d31531083e2448c13096a325c0bf8ab5041e2a0211cc0c519c90276102809d0cf208e2324c1631b25122e2eb8d668293067c324814885f7122c201409f80fa027c17d481f869a2ccc40f86829207158c10443ab87560e9c16748ff885e047a47bc59309650bfe17f807f00c1231e01982e3056922960d581ad19d5225e0e981c702a206ac0d3842f02411fce188829e8fa7108c15c829a8ecb16c40c4864b8c9606623a7c2e7069a0b3a38ac34d0e270b945be4711884612ba304c17b1b8101360d481ad014a01345e0408583a6071c0d581a70fa602140bc8123023a10a40a8415d85a6024e6a68976810b2f0438a876502ba071c0e9814b0052021448c88ff0156011c07e802711ee016c019890905220b4c304408583aa071c0428bc1027a009401481a9034e06b4388875100721c4c3a78049009a183c39380a50e7e024c0318019126d1d9647c803318d225220aec1c703a6052c3e9871502fe2f0401481d5035206b4042876500660134052815d027a02fc393415d91fe23dc494890905220b4c0ae476580921c5645287d31782074c0e381d50096226c3f980c502960214019804f118e1c5462188fe8e2b07540e3808507b6011c0e381d3029606a43b2874d0e2a1d840ab813d112e23dc1698afc918f07540e3808518862462452c1610fe6058c5e088ff0066008c09e8ccd12c91fce3e9804b018a02bc44d8bc112aa24cc1ed83450fe630aa3fec023028e33323f9c0290d5a2e7c5f688f88fab2e9439647d38fa6240c5e0803318d225c23e9c27d0ffa07440e382871782013401980410fe605cc452818100921f4c0b9827d038e06ac0ea81a9034e021445e83c105e21a5434d8bad177632ec09c8121080a1f5424e47d38352069c41087d30446208a45ec79701d21cb2452c1c703aa02143b347f384fa143c28181a9034e25bc0b287f30092087c44e85a7040a02ac4a047f3835206b405287f31281225e484813d12911ff66e281d1038e0a1c3fe896304fa250c0b781d3038e052c47f813d1b8d) (ReplayFast.packedGroup 6 0x1cfa131c5e509da09b4131836b901e2eca131c5e504da0a340fd8b710f4d07a60f4826d0bca0a340e682630b860ec45d941498a4a04340a44263899e131c2dd8cc101c907a613685e50b8215bc2b885e50b8a0ecc16741278bca18e411f826d16e2049c3c785570f0d049e13685e516e207a42e086f90b8618e41258249047e085c144828d03ca07dc26584b90ef61cac3c887750f161d44093845b04c61e241b585d509ea18c4365843c84c7131c1d541e98c7208fc13685e50512098c0f4877a84c709b42f2845307e20fbc13185bb09d9114e2b785710ab2142c31c824b049208fc10b826d0bca0a2414681cb03ee114c35d836b0a3a1fd21b5c36b0f1514762ac86390496092411f821704da179414486bb0e560dae3a8877b0f22116c28e85d506d633dc2a646bb8c7208fc3c446398bca0a2a26ec73306621cd2229c4cb18ee2c342294129825214f436986cd0c7201d43c086d30d921aec1f98459021a1494208419f8da61b2433387430a4a04340cf82230e490a260f88245051104de26b813709b91ece24484e309ad13ce13f81651b19104e2748dae881f103c27984128eaf11fc2408ac88e37327c58346f7936210744e042eb85aa0baa294c5291a1a0a7a360c30506751ae62d685d791e223cc2eb88da8d23112c6bd44198dc610a420c829f0c97162c4c246118b2a13a425b45f1827e06722f3cc3f0e25177e1a683e7103e0e222dccaeb0c21143e0b1850e8943032c25045b385522fca25dc1d7039205421d7c3af195d04ae09584bb0b651626647836e814f0d64053456395fe2eba2b0cd1b18e5156e17e83ad06bd15563dc829e82ab18040aa86fe819303246324523863e0ada290c30d1565145645585b910f5144e21c850f83121ae2219c2e908651426297850385f20c42238c64b08390b0e240816d058510ce1c1837d070e293a15ecd970a2d0996136832684c71c545a983aa8107020c63c4255982a10bc5d38aff070e185a0d6c04709060b6c34841a9835206b41ac8ca884a3016c5be420d8a2a140c1884089841a022411dc08512d102264cf81670111083610680851b8a253a106c089010a058c4b441ab8f660af42e685d70bb223c2044c0890356074c0e3847902a106ae04481d3038e0544238829a834f0fcc0cbc6c90d761042044c085011224440a3813d133608ec4a74089810a065c13e80d704f208340d481a7011209542cb85e913260f5c05f87e28113032c28181c70a2a07544c9808906220c243ab4197835610cc275820d0a12065c23b85f110d5065e22a825101ae06ac4d185c70a0614540d481a704c6213c42e871b10e6158431886f50dee1b0454c8361032e21dc2f1886f0a420c444364197975611a4132890319ea065c627865884c7171c0d481a70bca17d4131882b109a214442b885b0492158428c87db06d603a42c488130e020144132883e84c706a4291826310722194442888f049215843f5836b01d2162440b870100a2099442342638a4618c437a86f717561b04131882d10d2217c124855b0fba0dac2c44263953202fc2878249107a098c419450f8fc61fbc131c3c704c62072128c0d70b8e06a40d3851304a217942f5889110ce216441d888d0ac6098c12486310fda1bd40588cfa84a3144c06b85c70352069c417884f10ba21d4439859704a2177c31889930fbe21dc37a80b90ac6098c67d4509841a142428785138be2179c43a450f841a10cc28482170a1e140c0d481a70a262e3c43a88730bd2169c4378387066621b2289c21703a2071c1434509842e07440e382870352069c427822510b910ce0d589a3041a13a44cd8969035613a4284850303a607440e38189031e20a442284a91086115c2aa8846841b06ac28781d303a2071c2e084ed010a268c4d2818f12d206241068829129e05ec144843301ad08360d581d303a2062420e818f1052212c5c184ab0cb221242e68196835708340d584e5010a21fc6e289a513361f544a788a512fa2dd430a8bbb1a6906ae0d5899e886709fc42041ab841a06ac119c085133506ae10681c703a605440d581a70866358c08e8405009205e443f8bc10052051c0d385130c1e08cc5d68b6d12c5144e011803c8467183c30a8bad177612740ce822f04661f6a219c1c703a6054428985030352069c3ea8433178200a443f8085129e102c5bf883510a62184307861500922eb45dd87e5093a0674111857904f2095406b487f810a24423eacab103a607440e381d51b4a04fc47c420d810a138c273899f134a24444b48481178200a43ea8993104a083436c47d5978226940e881c703aa16a4046828d12760a1405887d490fb10ac55a480f875a0c9a3d7c8eb0b9223b224fc49f0f5d0536238828d03ae05323f0c2690519141e283831086db15f41ee88ae86d3362454d436786d20db41b583670fc10da643f888706d21fb21b6c36d0fc520361a9834f00c1202e50e83df14111f9e3f3880f10191f9e40587e508ae1f9a405c45b08ba202a1b6c87d06da221a5c2c26b01c900de01b82e11b05203e40784590fd509962b184691756240c0c4826496fb008c1848d9496e71a8c19a4b6387c21efa04dcaff01360a7a2b3c7ad0acd2cce5bc8afb0312005c3af47038ade16fa091c703112a145c29b8122960f0ba45be497b87b625ec57c43ff8a3a18c41ff86f6960b))) (q (ReplayFast.packedGroup 6 0xfac18c871e80df0f6c661869b0d562eec34a8b790c362eb416984b3138a02fc0b384bf151a06245b684851aee10ec0cc800700260d940f3806e83430d0c16984b307b60bc434a86930d0a06841a38171058210320d0cb7902e20a4407e8c8103420d0429e853f0549103605f89e909ce023c2f9434785a612cc148892d125e279c1a0cb79175a05c407e848116da35dc6ab8afb19021354203840d0af6061c1a08c3c868727544e280bf07b60b4c17886950966271c148816709020b0426a89d7135e139c062808f0e6d0c5e0d98ccb13a60f6c16982ed0d2a1a5c34e8c090c361a8c5e88342854f06840af41b38dee0b4c6878a1911521a4c3428695122e246c1698701036628541e88319054a277c108c2d305222bec1a382108367286c0d9800f13be0f8434a8b7902e20b4c6ab8cb71902060c2028203053e1784182881c83670f8434986850d2a245c48d82d3054e06cc18b89df04232de45d6817105a60a4465b8d7709022bec3348407081a157c10847018d2a2de440246f798d22732337c27d1ae512160c4875e858f1214163458785ca0aa440945038cde140c2c3463b85a62be434e8bd107b619fa281c63b05760a6c14c8b070856140a31dc3db09120b4c2718af90d2a30242118c610e22250c14f817f0af20cf419f83050e2625ec06089d08b0f19bc04285871352053c55582bb04c60f841f588788b0f12242718711084631842bc829f02c205fc2c38c6102fe18ec13e83e105a60bb433ec69d17a22f1231dcd0f13dd161e5398a7d07c209f42c38a39185a0fac5508323063223440fc87b48b0f02cc2c380f90cfa18ea337c6f70cdd0ffe0d8830900e10d0e05f830914a201c44bd833b19da0d0c0d883fe8def0b4c57c869516f21bdc07b8d0f101628a237bc7fb05a62be434a8b790c3630241ed870108460a7c1828d45102e112406286f6902f207c20e881713b1207e4fb8817818206c403847fb85a62be434e8bd10d2a30241ed8423053e0c146a28ccb135e19fc2dd89c68cdf19bc211829f060a0f843fd8449018a205c17a881d8d2a1a5c30d8b9f19b226e40138c2e902f273401689ec8ff71fec1f082d305da1a5434d869716f22eec5cf881719b209f450d8d6913bd1fee5538a7d17d209f434d8bbb0ff5205e581841d1575205613e895e8e7f1cfc307481385ca32545bd82ce847b030411e8b0a901710744f1470199fa2b9c66c466f81ee285c5ab847115b5182e06080b51365161e0598c0e8abb060c6894487981202d41a284d506e61574305866f0e02121c2c381631a69135602284d4900b10744ef47fb9ad229ca139c273077d1fde2408b688feb2eb41748afb16da35dc19e89288fdf101465b436382e20b4c148841d09ea194c5c1869b0daa0bc41b18d6a8fd7031c02f8c228fcb0c3c213829e8fab0624003875e8f4f1a54604836a8f2322ac02488048f1f179c14f478b860a25ba3c3cb070ace0d3c1a8878194f619ea3bdc0dd0a151dd657d8c8a8ea3307c24e474b8aee084a3a1c61b0c7e227a39fc63f1afd1c6e2748bae8d771b8c174829b0532107c325456789122c1c27182e90e2a1aec64f8441095e2ebc2b387b28e0f15146d146f9986a0efa36dc8c505760a62070c0e100611b361a68c6a8d970fcc0cb86688d930a7c182804b096a02bc6d846bb89120ba438d8bbe8c932fd413f8bd48c7302ec10287f68c6317f45b645f982fa2f7c63082ba88e3062409e816308e1041608f8125020a14dc28b41bb849e06ea075c8bd01d6039c39a405d8a6601722c4c2b9118e110c15942c18afa17e4182858909360b0416282f116520dba2c4c6db077a2e0434d85888bf30a7c2028d8f17d501c6038800500d5179631384d28bbb0a2c3cb427584ea04c2193c32714fe170a28cca29027e27520f6c51903d9097e066804904a507b60f6854d0e0e097a0dcc1f1037117560e68be48b8b092c14545c1810a253a1c2c38501ad16ee06284488b43072c0eb828683a3071c0e841e783ce05222b7c1cf03b60a1a2acc5410a8617e22abc1cd03ba0542040cbf101020eea292c0231b1500d60ea8034894305fc25041ad852206b212acdc504a9089e11882268a3b171c25243af85fa0eba285c16b0ff513d60238648806b073401a42ab817e0aaa26ec3e7103d019e011806689a302c44c6411582de0452267c4771a19132e22c80f6898f0a143c9445b84d236aa0c5c26903161f820e8c1d10519114e0ed828c887b28ac0a3813f13ad0f56009810e876703f409e88d287630b9c1ab85dc874f07345d44117822e0cd2045c1d5038e022a1bac5010b410dae1a280b914a102661e68098851304dc38784d684cb0d5426142638bce0a6a124c29905360c142028bc306e907ee169833519a60bb20f4c2b9056107965d68c0907b215f46cf8824833f0d64173893682530d341c641279362343c519403180620152074c38d0f7100a62f2863902fe13b40148bb3074e0992014c5e50c7205fc13682890492049c0f484f109da133c26384d1099612e414681fb03ee07945b8826308de0dac5d9826518ea01543788029033e03a41eb812881d303a459e83e3025103a6011803b076618345cf86850d2e0bd45e380e905a606cc1d8874a8767137439c419f8252202c1e983d5142504a63de819f0f7604a43ac419f904e067c40a43b1833e) (q (ReplayFast.packedGroup 6 0x68634e8bd102270f8407c406b80de044c035822f05a62be434b8b9f09720684237829105a61a5424084d5021212cc1a081e713e511be2a789e2834310a414f8305021206821cccc6913610d0634a8481175a2db46bb81670b061a4c342869516f21b2c65a42ed818a029a035c22f05a60bb456d82ef0d2a2eb45b6840500d50bb6214806b853e0c1408482d305020bbc34a86970d3a2eb430d86a317a235dc17683e100b602c419d806b091603e2176c2ed04720b4c177869d17a231a44f7831787c219fa176cc6913710a0663489de845f0a041ed82d3045e0bb46658a2685db2c1c60a8ba7067a02bc51d422f87b60b4c2128429053e0c1457c86951812351466589bf047202fc11789f485030a042fc8b54850310942148a19053e00b4182828113ea33940628a63051b2fb40118c05185d0a061f0802d17da189433f421183122bec1cc866a8227044c03741fb8c362de424281bf800e2f22089c113037e31a450b81bf05a612cc1698291145227cc6a081e7847226f20dfc10905a610a414f830507c20bb434a86970d3a186c3518bd118d2079c0d0c3e105a60bb434a8c090d7a1a5c35180bf0d1206fc0d041e787c20a7c18281090cfe0cec4f78ce5015e03e46b28070837f2e6419d411382260aec5ef84eb1965044e63483e105a610a414f83050226286457c8695181235144df8239029713cc4fa4113860a305405783e102120bd434a86970d3a186c3518bd10cfe01c419d8d6501f101be0378211000306fc0f38d0f029600041f08a1f05760c6414c830503f500061f082d305da1a4c34286950c7e343c042828106322fec0078001011e07ec182829f0532101423781710eda044c02480650e6d0a063f282e905a60a4448f89e115f60cf41678c01061a09ce3f7829e83cf14f40dfc14b010a06fc0f3827316b2312c5134273829602141398085124e1e1a139cc4b062d079e0a58085037e343c17481e70fca0214510892b0c5626fc063835319e20b3c0c08c01061a366463641e7810a09ca0dfc0f7037e04cc14041bf84e62ab20a5cc75068214f468782d307c20bb434a8bad16f211f40b8814b09320c3c4b2414b98ea023c23e808502e2126424d84050af20a7c2ef830d1042073c0ed81df120224c40a581bf051a355c142857f0efa1d4c0c281e68a7b021463482d30522271447e83e105ea1fd434a43418e2a02141a0853d135a0aec499453d9a1e1c5463a87e5010a023c4f2892b02c624cc410830d053e11bc231853d145e0a143b6879d009206041258dac8a7b16dc6b8868286831c541a040978c4e2de404b450389122eba1a1c4d313790c5e4d58786854b32741a986950bca26f2140c9d311fa159a139c48909c6159c1748c94842301bc1408211054a343c1f08cc30d3a2f4434a8b790c362eb40b88c53083a35ac2028579053e0c140138c2f03f60c4c18c867f13b2032c4d889e106a60b9c06e80d904e602a2152c21118d211fc148808f07c2330c349869d17a20a944d7866d0162370c33789cf01f2271c13c8285019603ac1f389d6854b0f84661869b17761a545d6847f018e0d4c2d48cf1177a05841828d6b03f615e418c838d139e0f9c17380dd13ae157402a4211862e343c01382d307c20bb434a8b790c362eb40b8821114460d343a782e708fa1264202829f060a30bc4f3877b1381084616983e105da1a4c3428695125a24bc18c82a50422279a18bc2d307c20bb434b8b9f0a9e2752140c06f05020d0c6878317145913ce1f084a384fa19f417a4317862e27921a1c28106830f8417a869713a62e7c2a7428186820a041a18d0f094502760c4809c8947021427984a30576278c493867b05320624254841b08560c34459805317f1128e2c98085094513ce2c98a29094713a41a3871088770f441954343810a343c4a48cf108260d0c50f89f3013226f2209c34d07ce1b441b182e7179a0c3443e867a85030a040bf828b07c2104c1f7817f102a233446b82bb095222843f288d510de070408688ba882702143a78347894e19ec1a3829e8503252468780850516104c1f083ef050210ec211842b0576278c4f981c1113110ee025829f168a0e1c3818aff0a8224c435c891e8503279c51889f70502058c4514413810a023c1b182bb09de1ea2206c0fd09e50d1e21184a308190d0607b834109d2164c042834302fe108c14f871115fe15bc2ac43438846104a1a0c0f7010a0d0c1a3817f051610ec3a7834107de275c4e78423053e0a1418c832311a110ee25388fd116d0d1e042834707de108c2814347869a0b9c47e8347059d0d0e07b802d08760d0c0998aae8a07252414f804b19e22d141be809b128e256404c8934887702141a6836308760b9c167443b810a128c253829f081b2bfc0e781df029611ea1b1c36305960d962118b4500950d8e1a682cf0846012c14f8aff07062f321a3c423116d0d0e5f68ae717d50d061f283d1155d01be281806e85830f6c16984b305810c5e20e86531aa908be34a869d1812186c5e881b386ee01c411780f880df01bc0d980f71a1e289c4f183db05a612cc492892105830b4c14882f106821a520d0c3db06122ee4311807080df06cc6658317034201bc0b8836307b6330c34a8bad18a6101414f847f05a60a446a084b913620b0417383590f7213fc24982ce85830f6c14889e10646) (ReplayFast.packedGroup 6 0x27d413e808f017a1cb4397856f0153106415d406b8dc633cc1a982e9059e123c248847d018e012c0b080ab05de1a545d68bbd0932192c2028545039e076c2a1829b0cf606f4620807b003e02a4090805108f21362000c01d02260d4c06382e9059e123c02582a10002060422a867b118a01aa0abc455028e146205cc1611292115433d82bb095212b428a8791118623940a3813f046e271a035cc511a0900762c3845500d6055c05c801d054208e45228a1913ea2b740168bed028e059429e861480d70a8403580b9045d017e02f80ac81730e6400e82a1061602e411c8a450c7627d21ccc2a100d61b8434a8c09175a122c00e80b904721154665855d13b10c2e22a8586803b044c00e830b0b0e115455583b307aa286401385bb073227ba1eac01d0b0e11545558c3287671b842058af50d3635344ef439982de06c467480bd0cb618fc1ea874286171bdc00ec3b3061602142c3811305a60a8457c86950d361a5c604861b0c7e2de45dd8b9f16ea0fe42dd83db027e33a405f801d13ee10744ec401d920a30b4583801d06b60d741cc837087f311540138c990bca27d4062804b13ca058430243b38b0e0c2c1698af90d361aac1d98ccb13aa10e425f89c487670b4c0898af90d2a30240428ccb13a623f46168b07017e273c1ad835d11c20e6653d8c188617161c1cc840b07b61b8434a8171017e0c2a1ccc587054231a422a855d13890dfe0b88b6886170c2426f41e78c0229d2089c15702260b4c1778c6903ce1a745e8830b08aa0a8433d840502ba0e621a3c1710fed0c2e150806f19e60c5c4d941e7822631a416982ef0d2a189c5d6815709a6079c1858cf308aa0a8433d840502ba27640b9849908fa14fa185c2d305de1a545d6862709a6079c22a82a118d219ec202815d138a27840b88b6908fa1d3a0f3c2a100de33cc634808506fe27cc48289d1012a10a41854115828e35f2089c157022a079c679818f13ea09f40ab8cf313ea00b45f680bd0c263034089430b92320a7a0f3c2a1022a1ff4037411582ae0454679818f029504560f389bf054201bc0ab894908aa19ec4d789b3080a04fc08a8d0b19d1079e0ab81e7031e33cc4fa82d307c2321c337418f99e630545d3842f02fa09541c18387168a15042a1856f096e12242fd818f09dd079e150815700de11540f3862b144219ec3a783f90db5079e0ab82a100de18ac4a4808505a60a841d981e713b2271c18589f683cf0a8404283b308aa19ec215894905a609f421b874f068e127c15d841303cd10de4f089cf1446059428943b38f0e1c5448f437f87c22fa45ee866e861710e4287430789120dfc58342c18b2a13ba140c163004e32ec0d88a830cb5055e150806b0172055c117c28108aa0a842ae4157854201ac05c815714c626e40168619028e2fb45328615173e2eec34b8beb14ce083c0668a47182a12ca0abc0b9045e0a84035845502ae1ff450c422f854201ac04280b90582273455289570c5608bc30c8aa1060a1e3c55342c1854201ac22a80b91556011404282d30582009c02d830702c6144c1d98a191436083c50e8beb0d2a18fc311430793be2b744b6862b045e186456c83050f1e2b7a160c2a100d6115405c8aab010a0334025818109e619ea104c02301fa159a05cc5870172157c3fe86e10d2a2eb422a82a1136226fc6dc8b6c8173161c22a80b902af0a8452240b98b0e177c05c412782c6055a05cc7fd0dc21a545d680b9137e26bc2058b6d024d02e63fe82d305220d1405c89d30eea271205cc6e10d2a189c56a86ff04c20a4416984d50aca02e45b2805b0d36181c5dd863f0c36302409f859307b63514182830706160a7c2028d9108c2117c29c843709f2121c33b82c10411177e2c387fd0dc21a5431f84550542177c4d78027027e26c4311c1630c0b36e408845e5804e030c0b781b107aa164a2efc0850ffa1b8434a862718120b4c14884d508fa177c47e83db1a8a134c18289cf053e0b9c61f82ce8bbf1b8434a862701722d9414882d300b6125434d8607177618fc30d8c09027e164c1ed8d45060a0c1c185829f080a3644230845f0a7210dc243415782ae06622c9c16f0362227a2c3c2a100d5159e09e873f19b114d629a829e8abf0b4c2af4019804e00622afc7a705dd15766dc815c8ab302dc02d804501fa081430286290df9153e650810e8a7f1d3c4f0453d977632ea279c40509e612cc53e89ef157603f40168b7f004a058c62b44b39aba12ca279c4050cba2eec5cf86b50d36364417a83d109e600b45bf8957154e179c55044f3923a286c2f38a14896729cc4ef8ce9005a29545bf448b87b61c12237c2bb0a290d9617283b10b0e168c220897886c70f4c1b141e5975a2b2c60f81e486c716146cf8d4a83430d5c16741498b0a27e204ac42919e60a7c1828109031e052c04a80c706a633c40b08c6906c611fc63985610d2a1a6c34b8bad0c362eec3518499093615e41c683c1029202f40d0833b091601c20a4c9d90b620624003801301fe07ac0cc814900d90d061738db2812b31a41b18c730d2a1a745e88095017a0d0204acb7905a60a444ec89b31b86059c57d809518f90d8e27989f6868309f40d0428d9aea2f4c5f4422f805a0a320c7c6e319e610a4042825502fa07840e781db03be33c41b28363037a063c07282cb18fe01520f3c28b119d))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6a070cb1b07a22f5a01acc13021a30b4019848b029e34c41aa83b1006a0b8404284890bce098c14f84130376145c14481310a5614dc04784e5056e0a2c10080e0837705840dd8c13185a00cc24582e10912112c3d583ad074a135c27082a70956133c0c1828b0092087409f87e7045206ac50e42298c9202d44e1421d937a34ec4f141bb982630b4698833d010a27bc30583db0bce0a7c4f88be8832720dc43180490fd2088c10e822910aa21c444581f103750436019803518260b84086848b029e00dc27e857105520fac1f08235026e2aac551828b0aa60ab42eb8581032623ba156c13f145508d61f583e1026e0a2c20141378912139415187d6821b34c460982e1010a12241ad83eb07c2036c0a7839d02aa1394209808f021a1d6455580c31545036e609835b06ba34c417084890de6138c2228ba1031a31bc25787b300f6012406d8c130092139424484ad0b1e0c1a098c2e1055e0ab41d682ff07f2138201acc13076600cc245814f1a620b84042848900ee35442f38355053e0394188808f09ca14dc295828b0402038415b8035075a0bfc09884e081c3354469882e1089a1334070407780660ecc609803700ee155425480cd009501de60983b3006600dc17082a90ae213f42458489026e12bc2008235039a01dc0418ca3052e0fac6a4403785c200da245c2e1088a1ecc15b85710ab50436254829f07960fa4188853700921f8c403810d0fe1118617a8697173e2ac404343b38766138c0a784e518260d641f6828b15621294201c81510dd0ece042839d85c2122464a83b318250c1e1708c9506ba168c5e582a30896100c2b684db003e014405243019796304a17ec48909c632541678cbd193e057204bc3130739004606a82d5016a004457c86950d36025c5dd812684570b541e880d5190e306a104c20914f20594537420982de058c55b41f5861225ba01bc30106be0bf401b41db875e0ada072c489192a0b3c2f380e482af1a54604815681cb0d5410440b7817e2822026c001016e3054212817d009a33c46e280e5127e0c1a072c0b71b8a1094026817d113623dc1458001102a122463a8cf108c2035c2a381e1039e076c27d85050a86266407281bd03ea035411588190442208a230c0b7182a1094026817d060f2c1c65f8306816f02dc230448787622e845b340b780d6000415080b7129e254c3c340b792920a8400080b7127e24ec3c340b78542000406b8487005a04f405b8025160e0cf41488558816f290402d80b703622a02243c91512221e1a237c3cd0655118602684e309122c1c21bc423053e0be421b443980b62df46028086886f108c3888cab053d104e2448b5f096212d42728436809b125402643f996ba0082180c35f08020c0401043ab87560c9a1eac6c1053d0ece1ad815504130a7c65584ae829b07dc0a6409587ae02fc2a58ced076602520aac25d059d0136026815504110ece3518636841300045a38b39141e008c31e8613181a082467389f4841300045a38a0f004618f4307861b0542082454d8ad30c7e283c5a38db915dd082611c825114b902865588439141901360aa82a107f217e4050800101ae013407b8a0d04122b42026cb07029e00042448439009a0a261ea829e809b0a8420982e90912325400080d7160e10ac256828903821bbc024804d070a0eca026c04d04b910e6558813f139510de15485a288270ba42448c95160e012c25880cd04ba074c5e0870f009e136a050cb070002035c24482a109ca0284254867a81432d7c02581c1051603341ae80a10b46087a1fcc2a10b7617e41fc8001052203dc5068ad114b604f4013802d008e03f402d8d1700710fe60bf82a10bf2053c10783f915620aec41843f980020a844ee89cb142604fc0138285033a342c311423588020084180806081b730b42e180db046a006c05243d58a1212ba1d9c7ed0fba08943ed439982ca05bc538434982ca2b32132cb07076209920aac15506920e64000836887330584000804b015e008c1d9816f02c6035c5668ad1041e18f41cc8ad68767008c0008a71152a03dc0b2863d01ae184c1078c0d19da2a7a1a4c1550002272c0b189dc82ab0d24016800105220a842fc8ad31672008c023816517da035c307860d0472189c52e805b02a90e663098c0d19d90d2600082a1148a283a185c1af00e10b065bb82c11a3108c624b823117890b4e172834d0d9a0f9c2cb8547149d0b1e0bd85bc854f122427284d6845f160c20484968347068c1534145828a0a0c0ce41a1808e0d24163415d89ca140a0abc3c51b41052e1868ba682270d344a040b9891a0682055c4831a8d02a62748cac812b0c2419d406f85d20a6414d830f082e192a00ec2e901521aea000c001003a044c06382a1009605840378cf3182a025422a867b080a052c370815d0d2a2eb46298c6913cd025600e8113018e01bc60a8cf30542012c0b0800105a6025433d8405015627d45ad8a2715c635d40168a5517d902ae1778695175a2db46298ae480df007408980c700960a8403784550cf602ac4a4842b038202e2055c001054200740378455022619ec063804b02c213ac0558c9908dd02ae150801d0226000403784550cf61014063804b02c21b8434a8bad18a6055c2374001803a044c000806b86a62c1a000c01d0226031c05582d305420ba40008cf300d6) (ReplayFast.packedGroup 6 0x4de47688eb0b9a235a072c01101ca10b460a82fb1b8a34c418080cc81cb00440be82e1082502ee13b83268117151c694406b85ee0ada026c8ed11d2174446b4037806e087c11388bf0442232a01bc2790436087a008c011009a00dc035897f12fa1e1a035c06b011605fc630408b8022035c01b804d161e27ec543802507322afc09e80fd0116292c10281b10a9e1bfa045c01101ae013401b8a8712fa0e64583806b09c62c3c4bf848911ba0d741ad8b11174209f42578579036208f2035c037002201345878b1300d62afc02680370022083c58c8a8713f605040b180bf1a6a197c676406b8022013401b8b0f0022035c0268037150e2afc0b489fb16260504583814f00d6292c3a580bb01c901ae008804d006e2c1c06b8a8702d203f44fd8b13028200941ac8b11018209f41e3806a806f12241708c13006e1c541a7808b09c611143d987ad026e0bf2045c03718260d442448d15011605fc065859d0b7a036c10a810d81b607241338b9304b5036e12c825703e22e4a045c01101ae00dc050814f18260d3c1a884891a2a34c44528a7b0e96057414f8815051610cc18781c1171d00de60982e1091200dc27184450f661eb406d817f041e2d9c086880f075610840ab835505620c4404584730659036e01b8c1301b600cc24540db98260d641ad80db026f075434c4037806e083c00880a1029e00cc5e0815507da023c1e5875881cb081411440778aaa164414f403782a600cc5e080110142053c01b80e5019a0e140c940378066304c170803707d615c4154813700ed064e40a828b0fbd054e6098359002202840a7803317820e7427283f100ef205414583cb10dd01ae0d880f90d0e043a008c011129201340088077010a054c035878712e610ec4b3406b802201ac03b8085009a24e43c34153802201dc38a8085009a261c3c3407780221c54042848905c2304c1a7807709c6043464a841502b901de008894900ee00442448d150e2a054c4e789af138e10ec4e2415380ee304c24480111a2a34c40198085029e0d3c1a88715156229ec14f815d07de0c3c1bd8d0d0516162c25787ab075e054c37881ab030627e451e8d3b14ed01de0088949002201dc0a784891a2a1c540dd87150912345409f8c130e9607d40b7819309ca02544dd89e1144a081413f828b10b907d64e8862b136506ee4f98a1f137a10ec4f14077802225246098489002234543a58d31006602140a7834f06a21c5453d829f02ba0fbc219830f06f63434145804b0b160704257816108961eac1d781530de2060c03b81410fce06ac4fc8b8f045a2c140cc4077827a01dc4e88a6905022b8203bc3d104010046026801100ee06ec544820f15260f644a5817f010a12245fa86951812189c36485bb0bce28d42698a8a837701dc107817f010a304c0dd8157021906ee0088077010a06ec0aa89cd017e07d44e741bb80ee004410781bb15562aa41f28ab881c3166c25a40778022013403b823509c62a2453c8085160e29bc0708c2d02ae28d43a5863881c329bc1748a8914f2122454580e1087628d2070ca791296038211ac04d002201dc54489c914f21224583814f04122ac43248a9309ca0a8c0c9821d8aee01ea03bc08501b600440428077185a304c3a580e5051608744eb89cd138e26bc4e2858104fe08140b288cb113a12ac464421d810a01dc0728c13185a1d2c698814f06aa0ec41708011043a29ec209421d851608745588a7d147229cc102827d10b9039617084e501c908760b08ab107b6080640a8bd680ef004403b89c7002202144e289cd139e23f46098c9b0d2a302421d80c111c226bc182825d053d036e609803301b6122a0ddc3db08c1025616a82ef0a7a1a6a008c085009a1224008817f012a0b941d882cf06aa055c10081bb121a1e020ddc201010a00440bf809502ae083c02681bb16462bf456083e5043906ee1ed81bb165a2b1409e821d850a058c5eb41bb83761b72100c0850022055404a415789120b94167835509c63254243415589120b941678355076205fc5af8d3114f61fca04ac011009a055404a89fd13fe326c34a85bb0c4e134c4da40958022055404a8a150b7618ac4dc40958022083c609810d029e055469685bb07da023c04a8c9b0d2a189c1a1813f0eb1025650f809514490556008820f02fe01340aa815716362c8c1008c611639080617581bb8d2e2e7c6464157802205fc63081550022083c0bf804d0b760fb41ed814f027a20cc0b18ac30c5628fa0aac011041e304c086814f07da0f2c0aa8afd1571055609e83db0263023c3ac410d85c21224271844512e100d60ab8c9a80232c1c0088c2d0e960d541d8804d006a02141048489021a27f448689eb13b626d410280bb0262138c5d084af06ca163c503827f05162322098c14f140204fc114410d821a0044616804d006a082409e821d149a0a04560410d802202145838035009a12244b9826304020aea008c2e9006a0134244801113fa27fc48689eb13b604c4070c08502aa06ea008c035009a0384008810d002204f4104821c84531f74024882c8023082457489d1156e0044521420189c610da008c13d002103860268035041204f4100827d01c2087613e83db17ad08061748085009a122457489d112e6055414f8305017e25ba0ddc0c10f160a7a098c43b136904365268ac10876)) (q (ReplayFast.packedGroup 6 0x30ca004cc9d0d362eec6798001158a045455b40038006002468f424194760a7a03cc20500f1087e14f8665072101e612e821f00f2097410f807500de0f240a782d504c606040258837115a0e0c139824084c701d4037821f04ba0f2416a82f10d361aac34a8b7905c634c41318085019609dc120843d196e165c202829f050219e40c9841d099612fa140c723071a0cf43ba4277843e09960a7822684c701d4037821f07920b5455882f280f3058444d807884bb087c0378075040a053c1f083eb0e421c8c4418aab0482120468f42419562278c09f89c4843f02dc03a806f07920b54178869d17a21a6c5dd821f02ce0b54178869b17761a745e8821f196e101414f83050d2a2eb4679803305c622946988dbd04820974047815b05aa0bc434b86a30d361aac5dd869504c627cc4fb8189097e0ce40cc426385aa34441108b090e32084210fccf31b7a056c10f424185e21a545d68723115a0124404824119e602f410f425d8dc619e414f8405083e12642c58d7884832bec6318d76843f27646888abc80df01bc03a82411536283c6258b15040a087a12bc6791a09090650782411b7a2d1c0a383cd010e183c309861b181a095c6c38b3884af008c1848c2f0cfe297411c89f4848304cc58a421b828e086a04cc1b1152901be03780b70132023c10f8cf301ae05cc13e876d0f3a01245cd87370f0608dc11187cd04821e3204cc29f016e01bc04c8d31114a087c3718cf3083e035c2c5817304fa023c3b6879d00920a2c1c785ed0715087e0a780a1044d02de03a83eb079a087a04cc2bb196501be102807500de10a414f8305013202dc67980d7079a02f433f86350c6e08f630d8b9f176d02de1f580b6846b0cfc1e1858506dd08861e68334816f088404783c30f7d026614f832313f60c6405b8cf301ae023c05e8099136e031c39940b7879a0fac473406f80ea02dc11e8235016e04f4047806f010e183c3098b79181a095c14f830518960f3458c897d12fe19fc40d80d71496165c6cd8abf083a2c5c12dc2e90cf1096605e8ca684af11d43ae406f989625f44bf806f162e11c455f4235816e0fac110808f078608d411ec133150d08d60b8876b009202fc39a40b79426272c05b87e5079a27ec18c82d9011e0e7c4db823506a6031c636838f0b2e17b406b81c104fa1e4a11ac3230f6d02de1e6817107d6023c05b876b00921cd2110cb0f0266282210fc08f0f7d07c6186864b01e73004348407583e203cc03a821f16b101d607981f1044201d2116cc91022908a614d8299118e0fdc462422187c2088417a869d17a208a4679867f13a108a617a869b17760fac11488ad02ce34444f04229809205e440489d10182045450a4221829e0884113c08f0eb908860a3813f139d01d607981f1143e00041f08c33027a2fa434a86970d3a2eb45bc86a317a22b845b68d77080a147c14f830506760cd467f86f50df61a7c361841109ee0fd418e875f00ea35ba10fcd111441087615c844505c223640f4420f8572229414d82991946105c3dc805c806317fc01841f181e607c410280850002261c4ff8c3317d204f434d8a8b177633cc00e89d1164e35d456141f181e600040f88205164907c60f8820585c60ae401982b5088636f415941f1800227fc0f88167158507c658d83db07d622b46198049027a202454580c119ca2742079c0f3040a2d041078b43141607c454b8cf313a2023c0b980bd0be5083e4cc899714161b9c00e8a9702e204f40128999132e1b9c5888acf052200b4223804701fa183c30686010c7e2de402b813519021014101829f0866016c6328a58840b2cd41f5808f07ae1efa079c0f3167e08145a089d102e6083a10dcbfd0331083e13e8ba3141508165a08cf311362b3c54b8161027e102c5058aef0c8a185404340f3840a2cd45a0820f13a235b436f80f31aea2b3a107cb41167e083c54b81710816314c36a8b83083a2b3a102c20516862d0459f821b043a2a5c5c6813f0816053c444421d85d20aa42d38b8b0dad086e2bc8b3f041e2a5c0b8840b093a1b643208b3f152e102c0b88a0b15de2b3a102c20516822cd44e88585018220440b98049116108161028b41041f2cfc0bc8a0b028e2b3c0b381fd906e07f43b6420596822cfc54b840b027e282c0128647159d080654881b115e107de05e880083eb1c0c2df8571059d025e17180330b5a0b541e78693012e0e843478183086a1bc41d182b683db06240f6409785c600cc1e782dd0b5a1a6c34983a10d561a3c21a8671056e0b1404b41f188e22b3a0f6c483083a1b9426041c993a23494524404d809a07242ed85d311e9072602688e30b9e237a0ddc3cb07d20132070c21d059d0046070842500210066023801883570d3c3f541939562146202ec54700b905a62e881ec82bb0d54181409b859a026a0abc0e112c105564e8896f01ad054e0fb815081c3038415d8bdf002103863e980111b8a038400882fb05c212246988599002203842448617002234c417d842d0b16304a072c7af11d10386070801101ca05ec17d848902a612c425a80890b3616340aa8d310a2d05561aa86ae82a703840088dc51a620992070c0e1002203940bd848902a612d42c681551825038600880e502f60bec2448c131a620d6c1ae88971796130c070415586be0be45d34153885e00420a0c5570649) (q (ReplayFast.packedGroup 6 0x840008015010a063c3f2842312920a7c1868977129629e4605871b15261d3c1ef827f011e0fbc2ee4021800200540088021116a2c82010c021174e0c1460a80af0295008600a800100422a242388ac0804300044bb8549018602bc2248a78802b005401083e100de040c00a802107c20b8c698808513a6006c513814f19322fa434a869b16f22eec67489f5113627940b0841d1a6a28b451782d30b2e2884047862b0eb2095c4df4021802a040c01889e514320f4c5f4869b0d3a2eec5e8802113ea0594181402184720082018c015020627940238a1913a603f40b183d30062289c0a78c990eca28b403e8a2119360fac16a869b0e3a20cc6b08bbb1a3e01240c1847d024e1f8c37886af10be02d405189be80fb005408189e513a600c45138c9902c628641e9803317d21a6c5dd819903060d0401040318206005415c86e7118e28b421a82d70a1d008615889be802b00cc1718103010a00443e9809f00fa026c00a8031056e1da4010830d064a17fc6df409b802234c4171809f00fa252415787d3006602e41a6874f01362bfc1e083e7053e2554145840510fa23045ec80c705ea0c7c109869b056e00dc303843513e62a8c22f409f80221f4c01982e31a6204842178ba7182a05f40828ba700660b8c69880b9013d048600887d3024227544f381931436058c1f08be917ae1a5413e8c0913ee16ec1b589c082431f4c0de83d305ea1a5434d869d18122de45dd8bd1024216ec0e5841d06d626ba0e5c36b13610486090841d1aea271a090c9c5024227620dec9cd1556277c098c0fd02c61d92090c16f0605040e0428d310066040c09081bd0d1a04c4679821113ea072c1f082f50d2e2e7c0438315028e2b8c1958a6a839704840de80851a6204c467986e300661a34410808f063e1b3411a8060826300cc09881bd8242040c0de8dbd19e627d46888ae3051a2d6a0dec1210206021400d8ab10283053c275822681cb0fa40724121820604846de8d11064104c634681148243083c08a410380660b8c69880850022040c3e9812104aa10bc5d3817d020b155427f811f056e0bdc0a08104824300443e9801500660b8c698812100620adc3b4802115fe0c341678325075e17fc02a4021806600841718d31053e078c5ed813107f500c6698803305c6315401081bd053e2bfc01882ce837b1f4c00a82e31a622f6c3758b970263031c0ee41218fa6053c55883eb07c204c208fcb890dd2113c090811f039614dc0bd81bc83c70a7c61d802082a732946394103802200cc1718d31010a02e43e9832704aa2e9c60a817d013f0a8c2ab84bb05661bc41a0809f042a365c08186e902a6078c15b825f063e32aa151cba7085e0b8c05c80331a620a8a196cca50db90c9e3e98114864322d45aa401b8036162218ac39516b10bf617282fc8457276411589b0860f354c077430384fa331a164c3d305910c0619e8345059e0b7c4da42ff93c61bb44ed42fd8b6e139c26b42758a8609d217dc40508ba0f5211ec4eb0012171c29481f507de0a2c02641cd80c20f9c5b14061851620543ce401b8e9e00cc15c829b0532231c6518417061a315402e8321004215a42ba801b00c1052e1f082f50d2a08f434b4097812e002203ecd3105c600cc3718ba702962bfc5fc82cf1b2e00c640681cd03b201f401842f381fa2dbc04342eb8002280a118c47f07c2330c1a586950d3a2eb45e8823085930f2450a42b595822a246838b1c855f0704187853480370a640638d390252036463283a9003629b2153c1b10ec5045e6818319022d077637881dd1abd0a8e47f81051712148a0aec31f055e0572045c38f0592022c2c5424d8ce622520ddc0470902000c1514097812e2faa002c005001a319a09bc2a705e9039607287090a4e04da072c0090b8e0fac0dd80e505161694126804a856712ec1cb42b197ce0daa157c01b056d0a262ba828881c301ec2ba80e0855b31346a242a78bfa125a0a4c57d029108766a28c4d185d07a615c829b082e0a640f4821d07620172151caf918ce321434a42898aee0b3a140c5c704ef139c0044157830610d40ab4273878a0cfc12042638042144408341ed8b5a07b211ac4f1002213ba110c40b0eb500d664d8695175a30241e2833f06e600d4057830500960a7c0b0866283f72eb460485850ea208d20d7c049115902de13e80bd0e59019e0d7806680eb05e4670406f99e6128c4fa400983f6002403a806f05aa02dc0008a0304422a3c09e83c905e50886000898f133e33cc4fa83c9158e0074597867f0cbe35d20fdc205016e00240378075079207ea108cd15091e0b841a98cf30dc625d432581aa83f72fa434e8bd1011e19fc4fa8cf3029e1d745588c99144d068633f8ae880f313ec283400980de01d416a8079016e00241e88c9d00021a5434b869d0d462f440fd81a1080a34fa0d0c90712160d8414f8305011e19fc3df871913d61f1c19d8335070233cc28d83150f9a27244ed840703422bca0fdc3d105aa07ec2028429196e098a0fdcc9d0d3a2f4434b86a30d2a0f4414f8305011e07ec6198221027204f438c847b193a1a6c35586950002021416a826304221fd45484263800209764bb8a6e83f70a7c1828001010a33cc12e867f000225cc619801d027207ec578425d8cfe2ada004c2d50cf610141e88cb70002276c00481159562) (ReplayFast.packedGroup 6 0x27da036c00300da286c4ef8085802a31cc34d86ab0d2a2eb416b816716da062425f84591ac101b61e982f50d2a005400183d318122eb4382806d13ce276423f807d138a08e40e5407d86fe0052036cbad18120f4c00a8b6d080a0a7c1828d45002a2eb45b68405053e125403682a1000600544a289c106020b5c599402b9a620b8c001802b057201f40428a1f193a1a545d68093142e278c0018923002a2db46bb84050af20a7c2198679054a0e32049c0150006327434a83c905aa2484492803b006a15ec2c189e3002f0cfc5bc8bad05aa00540b38b6d15f6101400b8295052609cc3af8c810d0202d40c38674810b000c491801517d21a546048bad16f2024c50b8919010a0a7a049c00307c200544f1870513e62db4202829f060a35144de823901ba0d6428580f680fb000c00a8495145213ac63986950d3a30245d68b7917a201f404b8a1e80fb000c51483e100fa19fc4f98cf3101603da03ec00307c2005424a807d010b10145b689e280fb285c14f83051a8a26f44a2806d8aaa13fc249402b9a6200cc1508003002a1254651802b0dce3314491822905360a6435d82ff080a017450b8b6d07620ef46db8a1e8057000c00a829b080a002c51489e305ae024a005c01b041d00161ab824c800734440018005000226244c5802b0016007400180050cf610140008015156203dc012807c805702140a3800500020254015832d158100ae0008005028e005424a802b00da01041168ae880db339411c80af149a016c04380310c1e0c140364095810a00140a380030002005419682b4810b00140018001116a2c7203ec647158901d6170834d1042293c18f86cd06e9011e3e781988063008c6088086800b34440198bc1001600146988031042233cc1708003002a0f845f486950d361a4c34e8bad17762f440ad8015157a12045b68405053e246433c808f0e2e0722018c03100060f845f4869d17a219fc45a8b008063000c00a803102ce22d456d4031800a33940578003002a2fa40188695058a12046048a5115b500860108772806300140478ce5015e05e40018015092a0f845f486950d361a743b68075175a2eec5e884f10bc60fac2f7849b060e1dcc1c9802182d21dba005c021001600146798031008e051c0a94047802a000c33d8405000208c45764031802a1254010804100060004595822d15e100ae0a3832c80430b8c0058003002a12540028cf3047a023c6798003002a125427581cc801730cc0018005116a04240008015028e2d5c16b8c730d2a1a6c5d68b790d5601bc56d4005822a000e00182e90002005424a86e7001610a414f8305004233cc042804108320bbc4b98695000a186c292402180560fac00080030dce00c417a869d17a2002c00a88b51582059c03a81a08017000c37382e900161f9404280010056115400a8be907c230cc34a813d02762eb4545894b14de0b5465b8d77080a147c14f80210cf2192c04784410f79002e0158001002a30cc09e8a8b151229bc16a81ba8007000c22a801b00f9000e01582050d9e0254177869d17a21a5c5cf869b0d561a545bc8bad18121a4c214829f060a000400a8757021200ac3678455008e01bc5608ac3067e000c005404780022c9c5908047117208e452940958056081422a8094805700ac04d801b9b7a229400d409b8056026c0f482b9041a0a6204dc02b002a125415c829b084e105c14c82df0f720c4424982f9059d011e00a8b2106c62bc2015c0470056115403ec07d012b000400a8be918661a5434d813d175a2de43558a9114de0b5c037407d88aa000400a8495021210a4679829f00820c1417786950d361a745d6861b16f21aac5e8807d00de2adc002852480df2db46bb851f090a01bc25f407d80020c5c578406f81fe0082023c001008e30cc09e88b51511011e000802b08aa0424214829f060a011c45a8ac0808f000400a8167008e348c59082ef0ac216c434b8007001e2ec2023c01502ce00041c983db0dba1a5434b8c09175a2de40f286a30e0a35146bb8b6d186615ec2c18143066a0cec2a686f50df611a434f86c3082213dc080831d1902070c105402b80560214000804704ba25dc0428001002a252c5f489190d2a01b614f8bad1ab5011e1a682e508520074679829f179a023c4b9856f070602da01dc2d1002900ae0118001002a22d44c0898317d20f8461986950d2e04f40a1861b16f22e7c3518a89007610a4007800d00560a7c56083050ebe180c19d806d0a4a199c67c4031802a125428e8277079500860d3843e802b005401082eb000200540188bdf057600440108015140a34bc0188c1513b6243412a89fd18e61a6c35580ab0b561a5460480af085e09cc4ff8ba7060a05f41e9824106ee0d142bc89b501520fc40cf4031804200544e48015004200c4500813f0022281409889da8063008400a890d002228140428423053e00c44fe894915fe27ac38d89db081a281a018c021002a00445028d2f15f21a545bc841d13b500860108031008e33cc4fa8001002a263c0428ac7003a0a345974047802a00840008977151d00c60008015004222d458f40218002005400880210062063c4a48a9100462bc4100813d02de0bcc56440318042000400a80310cf6063c4a48ab1029e082465c800104121d3c023847114f20254545404780022adc04a8ac28063)))) (q (q (ReplayFast.packedGroup 6 0x2de461c40a98e6207e43fc401785660f5c06b827d011e08b4060801702fa2f7c5d382bb060a02a42bc85f6845b0fc42ee401787ae035c060827d01f218dc5cf86350c3608b4211829f060a2edc00b806c85670b8c01980d70182023c13e83d701f218dc351820f045a10bc5d3830509fe047c60e422d81ae08b4050814f036f1d34024872682f70d1414882db09e901ae5d3842f02f600cc17187d30de20acc2b5806b036d01a630d8b790d4a01a216bc13d004a2e7c3208c5882330f04606811885ab008c5d3830500d200c431081390ca6312447f42d389022d3c63840df86b2037a168c17303390a561ee8294833f067c2698130859305e406b42c583d20732161cd850e960b3a04cc0b50612016c04c42bf82ce03fa15ac13301350ac61a982ce855303ac39241b387ae0c2405f860f0c26302430d8c0d03650a8606083d706120a82152c3cd07ae067a151c0490ec10a8613e8d20852b0a142be85f683570d4c167848f048206ac6004293819633cc628838e82d7102c0b58aee84330864056428d8caa1a9a13fc3e307ae068213bc76b0ee20fc42f4876c84e7031406b425f80ea107405b425d8572027a12cc251027d095e1eb8cd4849b00441404241861e192a11ec2a90b3d08c619187a48383031c06b8259038214c429b8d3c8133051c018400180020262116c001073108ae000834881430004050422980020da2113c0011a65084e0008d268423000449e420d8002243a105c001169908260008b48840b000448a4201800224fa0fdc001134107d6000899481af000406b41f1800226920f2c0011299078e000895083bb00044d341db800226620e6c001168d072e0008a0e8393000454d41c380022c520dec00115a506ee0008b40835f000459c41a78002264a0d1c001166d06860008b3c833f000459a41938002282a0c7c0011685061e0008a1082bf000459d415b80022d420abc00114b50556000896a82a70004520414b800229720a1c00114bd04fe0008a36826f000452c41318002295a093c00114c1048600089b6822b0004506410580022cfa081c00116950406000899c81ff00044ee40e580022b32061c001157d02de0008ace816b000456840ab80022b5a051c001162d027e00089fa81370004543409780022c3a04ac00112fd024e0008b18810b0004504407d8002284a03bc001122501d60008a9680df000454f406d8002272a026c00114e101060008a948077000454e40358002254a015c1890435005e06083fe802b0ba406e86f9076d001609f813080070eec1dc83550009000601583e1000600044ed80010006005c4fe803505d2005401d8d2b05e21a545d689ff121a242465b8d77080a15e414f84330cf218ac1c68353136900ee0018001002e27f401a890d1212005448c829f05ea101431889da802f0f4c00180011216241c01d8217008227fc64d869513b62eb400a8d770b06005a020c0030002276c026803b8002000c00a849513d6010401d404d806a0004001801505ea1a54604804d139208e41b589b4809b03f4240816718122eb45bc8b6d1aae057c202818304060a7c2f083051a8a26d201ac3e10002000c5028d2f05e21a5434d8bad16f22eec35589db002a059c0c48cb7083a12fc0cc845900dd00ae015806d1a6200cc00180151782013401a83e100ea33cc10882f50d2a2eb403b840516da08ac4f040778dc600cc5e08d3105c607c414f4075802a00d40268033178234c4171800305ea1a5434d8bad1776181c03a89c502e2102c09f807d0332117c23e8183086a0b3c0ed86f080eb000c00a8b6d068e35dc20289cf0af20a7c2198679071a18ac1a989ae806b000c16482f50d2a2eb4604801507d601d44f089df006a15e403b8109012901de22a8495029e08a44e28171081604fc4408833052e01241b3407587d6000c16482f50d3a2f4434a8bad009a00540b38b6d068e1014204829f060a01d403b80850cfe27ba042c2c3017e055203bc29f05c600cc6728239035e01dc35784c9098a1bc403dccb1056d01d65d680151aee059c5bc84810346000c4e689cf11f607ec00bc57b002d013622a82e3002a125427580090b8e07d403a823d0a522fa41f7889b009a1a6c0b08279177617c40424075802a125400485c700060b24072406d805634c40198003002a12545e0806d00f631d448c847d053e101403a83c105ea04dc34a8579175a36b424c8b6d019605cc4ec40759a6200cc5e08919053e0d341718a4f071614b4065807480f701b41f082f50d2a2eb434d8bbb0c0e024c604800300f6277c04ac003002a1c1404a81cb0472276204ac003138901ee036801507c20bd434a8bad0d362eec3038093011e1a745e886970d4612e4001816716da35dc2028409053e0c1403d89cd0cfe0bec68e89ef033228740bc81870b6e1c2c3b9407b802a01b401983e105ea1a545d68b6d080a0a7c182816718121a6c5dd86070126023c34e8bd10d2e1a8c1d88d4300061c146a28095012e02fc03d89b306e2178415f818305f6358204bc08f0542000c6728179047202bc5428371019e0c043b684c90de1025622a814f138e26bc05f80c505f61c9a049c455002a05c4205813f00fa117c0cc847d02ad01b6036874f08fa2fa434a8bad00fa02161f08be90d3a2f440018093010a2714679867f13b1024e4ea8cf30cfe) (q (ReplayFast.packedGroup 6 0x1414c829f003a035c00380cb0096009c0c9834d071e165c125807d173a0a144004047803a035c00380cb009634142cb824f0496023c263807c804f0e4c04880d5000a072c14f8405000e007406b80ff0902032c679806d02e2084c013862d16d60ef432286530c66087c0888991078203d2002c007003a035c2ce80051a0a33cc065817f09420e3c06d810d06a20852002c01d01ae001c0088187040a21fc04e80ff008e0454002806d15fe0b1a023c01d01ae02740238007040a21fc05381130325029e00380a719e601b2053c00701fe00440c3820510fe02e403e84e90ac5011e00380ff0022061c2ce82cb05ce256c163819300da001405c8046813b027404f80a705ce064c14b808f0461029e003820510fe14cc290409d8a66081443f800705c6148200ec09d00da081443f8007042e1b8c06982e90356085c003887f040a027403680d305d21b8c079829f083e162c16780a7003a00cc07b819301fe11bc09040f7863e0adc366808f098a0182079c6bb05d21b8c1868241052e03cc00e40d3800e0274036820504aa09f404e806d000e1b8c102887f039605cc0698c5b053e101420f858b01ee196c5d6849d0af215fc1c4807d07ce008207bc1871ad203fa069c187039605cc13e8305017a03fc069865b1ad1034e0c4847f16f21f5403440959a620252059c0110542072204ec007013a085c0848181039605d404782af054d027604e8109042e023c0e0409d8022061c09080b302de09f407f81b1013903461b0800280f304dc1b080788183080c10c403f836202f4013816f027a0304038810f1722003c01f40c18c8619145c886150d6e003401c40b985ba07b2053c4311841026620e820a812f01fc1318bf0810b0c2410e4081833a0b5c32e404780fa13a408a4007800e01ec0e5400781fe021400380470326048403bc05b0ffd011e2408085092a001c0c9833f008e198406b823900da009c03b8081013e0a4416c84f505a6061c2be828100f9020604280070902064c023866101ae08e40368027041e01de036811501422bda003c003010a00440e58309000e01f405f8294800f00440e58085057e023c1eb80bf000e033c06e80f119ba0482003c011039616dc2e384b901fe0a8406b83d706120e4c003821d0102048402b82ec800f02fc03b820d000e009c036817904721d043b9812101a603442d78d450e1a1ac4359865317a21d7c07c818505060712040c3d706120b9c10e82ab0242188411c83590ca6142c036407b8022000a03cc07311c21aa45b586ad0c3a2e7c5db821280e702fc058813080a714341ab805301020ed2029c35714fd011e0b0816d04e6012a010c4eb0011005e12f818e8007005c0fa815f034e02140478047035e01cc0728167031211c410d8041034633940bc820f17de10a415180210eda11e40da8be10bfe014402982750782000c152407382be06bc23f80850046035c13e8173017a03940c48d6908e2086c32d804103463174034406b827a1c9a023c0850046057c02380d702fe11242dd80af0262016c072806b02c601045d38305185e00c45c881470c26068c223820f012d01ae0af80e5031200ac16a81a30082089c107813d0c9e025c5cf85b4808f008c05e80e504560624241802b0346108c107829f012e0c1422380690c1d005e035801707ae011c062808f017e1cdc25e87350e6e0fc41f585f50bd2178c2f783930e5a1cec39e81690e71011e1eb8047030e01e40a14047802e01ac039807b02ce011a03dc3d701fe054c03cc309055a0942023c01700d602fc04783d7004205e402340218ed61db413b83f107d613ac2fa85e30bde0e4c22a80210ecd01ce1eb808f0396008c05f80730c1e184c30d8c0d04a20aac3288cdf0296015c13c80cf018a0aa405383ea80e7008c0fc404787ae011c0e580ff00da048423f8005083a0d1408a8b830caa0a740d6825c808f011c1eb807908fe026409f804d01360d1403d8189052200b416d860f00e61f6204cc3d7004a11c40a980c300f60a3a03cc1c90296070c0bd81bc808f0f5c03c804703ca078c09f804d068a01ec0c4860f0c6a196c35081eb072a309432880f1033203dc13d80d102760ae45ca82990492328c37a83050b060c4c0f78336808f04f4238815300f618d432d804701e101ee6048bad1a8a307c6294079839206f409e80c080d70f5c00b808f00f60b9c05c817f00960314057810b013204ac2178bdf174e0aec182807909fe00cc035811f019e0adc078831316e618da095c0a1029e1d340b1806d087204fa04cc0ff0132054a085c017011e0f5c03d817f0096031417380b90846305c1078611053e0fc403c876b0f76042c0958609025e1de40c887bf08f21d62097c2e70bfe01440ca8002825701b404d8259004636d203dc01707ae023c1f5817f025606cc2178bdf174e0b0415d80790f7213fc019806b023e01ea095c17f07d60f5c047876b0096031424a821708aa108c10786110f760a7c3dc84ff064616fc3da87c5045a042420786bf0d8a1b1c2348bab0cae05dc1038779032204ac3df8759025e1ef2103c26f00a2062c3c487490f2e098463d820707360a1429d422d821601b415a80748217058c08580ff0872054a0d9c0a1029e1d6200bc01701ae0a840e58023036607e622383950386083c0e640c18636021c067860f0de2) (ReplayFast.packedGroup 6 0xc00585970196030c09980d9016d005e002804b0022006400f802501fa11c4014860f0c7e2de40b58135021e082420281b10536035c15c80030146165c065813301b2005a014c0870009007e002804d0076006e0c480230332196c32e8b79173e19342424019800a04f4558804d0076008c06880410036026c099844700ea18541f38bbb00fe35d406b4011800a012c00c802f0072004400f813d009a00ec056865b0cba2de45cf861f0909007e0028bfd1a690046174803900960064002801f046a2ac40a7875d10e22dc4008826b1a9d007e01c802f00960064047801f051606043b3401f811e007c14f8299173a1e743b687b10092091439b80650f05007e002808f08aa12e401487670f3a0124396801f06c200d414d879908ee119c23c879f0f361d4c28d86d307e604f40cb401f811e0ba41f8809100e6007c0368015017500a604780290086074401f83f11b75010e0e787e10e0d00fe047825b1b7500d6202841700aa170401a80a7008100a617480050112010c14d8405082e05342368055007e00d42e28029014e015a021c08905d211dc23c803f0b8a00a402b804304b6073c2294043811e010a02bc08f07e2010e1f187c30f8217243e2403f800a023c44d874d07e2024409e836d008100e6017804b003200fc1748039046a2fbc2148c5b011e11e4021817919ca1d9c12381248087035c14585b30afe1e8201fc04b003213b401cc03902f2229c3b683a716c100e60478060805f012c00c8005015600bc01c84ed02b6062401f804902f2035c14581f6807300140f881dd05d2010c0a3810318b6028404783f104fe02440d087c30ed605e40a4402f80de04f4238815b005e024c0168b31007100be037813d03e200ba00cc005050a205405581f101723394037813d08e2056c00c8093005f07a411a826480330014238815b01fa04f40118291005a00e430786130c7e2de400c8c0d1aae320402b805b0306080c09385e1021e018c06480a5019e00ba05cc0050046032c06281a100d6049a025c161017205cc0b8816701ae0134679804b01ca00140628023018f01ac0a940b982c2267c0de82290096059400289f5004633cc06281af0006052c1288b910c26111c1ca82c50385027e1298c7f0512027a059c11b08ca053a056c18902ce066a02ac13d00a902a617481aa806f151c01b401183ae004200ecd310039011e1748046814f0ba412040a185d21062045c2e70769021617383be806700cc17182b6810307640718673176901fe0658597025101f61fe8572800f123c003405582e2020200fc01f00aa1f442ec87a280ab172c2e987a0802309a4136801108b5014e3e487cb08ae1f1a008c48f002100be1e580f0803f1f143e185cd0f2d0056173835901ba2f3c0d48015008e007c69e8d39048633c200fc0dd05ce16a402a401586b203741738015003e1b9c03f8cd1015a031407086ef03b2063406f867307e20a64273807a803f0d6400a80dd05ce007c02a86f1005e0aec3398298803f0d641738c2d059e123c1d880dd179e06a40c6807d02c2012c06280d701c205cc02980ad0452007c091407d83060d6417382cf08fa001400a8313010a068c03e80b4810b060c10d800480fb02fc184802304ae01a4350407b89b2118c14f406d855203ac3a480ed0e89011602d804500460a4401681e680d70f5c042405f828e0e5452a82d080a7037402f403f914e062c449403785ee01fc33981d5005e0af200ec08905be13140ae8c008023114426c400180020044001807b00d600dc1be8387070600740be842f04aa34641008155179a11bc0ed401d80f600440018037061e0c34182806d00a600fc00e40378022000c03d8217053e0a645d3841b0856108c60382bb05c634c445282c30b160b3c5ec84a7006e0a2c2ea85a11ab21b445c286f080d70044001804b00d60a7c14c841b0856108c25682bb00662294045406b8022000c047807b182a0c3c1868305003a02f4036807d00d6014a000c0110006031c60a800100f7035c0bf889b00f5027e137821504e2015204ec02d007b09f4598803c812314bc11e400184fa023c10b80bd0e5a0a2c0dc872900020a1c133872b044a1cec2f587368003001404780bd042e09f439685b90e4e04f40dc872900022ac42ea828b0046154439c8091013a02a2000c0030166000204ec005061a006c5f8809b0e66200c198807507ce1cd2048c3090efe0ccc197804105721cd439983e7065101f60478217199216e4575827d042e1cb43be823704461e842b6878480db001401f813e80a7001401a85c11816206c3a78074808f090424782b0804f0b9c029400788820bf2002c007003a035c002807d0b2e011a002c007000a009c047830f061a007406b80cb0096081443f85c7050a0f8c03684ed05d2300441082b103261344090406d800e007406b87370f3a1efc058823f06f20fbc09080dd1a6d011e0038005004e023c182801d01ae03fc679806d0196072c03e80d9032600241e6804705362284048811501420882048c193000e006c140809f030e0c6420e828d0669011e0028007003a035c065807d01b200240c98027011e0c3c18680ff19e6081443f8297008e105c00d868b0502162c04f832301d2061c18c85f503121e54399877701ce01443a34047829e02843aa4027808e048405880470242))) (q (ReplayFast.packedGroup 5 0x4fc0358040800f001c27386e70b6e006c17e84d9059a04b4083804f00a202140418096803711ac232829a8033139c37385b70d061374028807b0531005e0078011009600340048015000a2ac40a7801707ce01fc0c0808f0e99005e002814f156201cc04781b6801300142e38009049a0224558814f17fe035c00b80c50032023c1f582a50eb100661a9862f0b2e0e3418280470782025408b81da802f00145588bff01ae053c00b80cb011e1c9c058813f1a0e055a00bc0050046021c3078bad0c36189c0cf8b6d080a0a7c1828c2f00f10036002804b0022003c011848105d2171c0068009049a022400b8019028e041400d829f086200746798239034601dc0ab401d81ae09f433084d1034602a40ab401b800a0c1440d81570472011c06b8661034500660028bff01ae05e4679823900e6021c3078615175a186c5dd819d04f22db46bb84050af20a7c04f83050615005e00281e1039e077c0808095011a05440a3802d0e9a00f4164400d800a005400b8455028e00340f081cf03be08040468151016206da006c00508aa051c00c83b10b6e0054174800d0a220d54167808f003e007414c893300ba006a00ec50105760a5c18f801d00661db4059875c803f0d54002829f12320bdc00dc08700e6022c04281190c2500360028455028e00641d881090046120444a8305123201cc04381f30062183c36c865d001a069402d80590c3601a40a2803d042204c43018071045e056200cc1d5038e074c044808d02a21d7200bc013002a055c0808233000a008c03581a30dc61aec3668821063e0aea009c0151b7a316c273808f09ba01cc00980cd0e6d004e0bc876c801f00440028017001e008c0098147016a36f462d800301860c143718133088e02dc30783e70c36009c6178037076e054a009c00f000a008c00b80110096004c05a8dbd003e030c04e80d68027003c11d8155002e00442e3804b08aa0084275808f00061d743b686e30e9e0f9c08d81ff0092317c03e8052801f005c00880050096003c00d801309d6082400c80d702f207f200cc00504fa017a009c005004636f462d800301460c1467980870266035c3078613031e09f405e861b181a0b9c3a783e701de30bc04080cf0286038469c400f800a008c09c8147001e08242148dbd18b6000c051830519e604cc22380d7031e183c30980bd069a186c5bc8c0d00e2311c61781bf190203040a1400f800a04e40078bed0c1e185430d8b79177612146ba801301f6035c0bc8ce5023a02bc033400f801e16c45c186591aea035c6798002802f00140088019010e005c02580110032001430a8bbb033a09f406b8141003f) (q (ReplayFast.packedGroup 3 0x140118dbd18b6070c18284470266183c0dd861b16f230bc0a5801501ba082c001895d1a7100260028007037a012c0e680090056082a004c08f000a012c0038009029e0ba40e6814703f6267c0db874d017e02c40c081af02960d4c1588047091e0a4c14f4009800a07340a3800917fe035a004ccf3047206bc21c814a800f001402580110012008c00380b5028e2ffc06b800d19e608e406380e4801b001405a814717fe035c026814f081600140a3808f036e1d6c05f80b10eaa03940a982970c5d001e0258011001e093400980068013012c008800f001a002400b8007802a0014011808f003201cc00381b7027a) (ReplayFast.packedGroup 1 0x10096001c0de80090006072407e80050046002c0e18c4b088e01140dd860f02962de400a80988007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22373 : (runProg 6 (evenMask 217) (s22373,get4 s22373 0) p22373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h36 h38 h44 h56 h70 h71 h72 h74 h80 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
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
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u7 := (R u71 Z300 71)
  have u68 := (R u72 (R u71 (R u70 Z380 70) 71) 72)
  have u88 := (R u72 (R u71 (R u70 Z382 70) 71) 72)
  have u104 := (R u72 (R u71 (R u70 Z383 70) 71) 72)
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s22373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5144 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1446,(R Z6852 u68 68),Z1446,Z1446⟩,(R u121 Z2532 121),Z3317⟩,⟨⟨(R u91 Z557 91),Z5397,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u16 Z1622 16),Z7518,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u37 Z2710 37),Z3613⟩,⟨⟨(R u1 Z849 1),(R (R Z5980 u68 68) u85 85),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u121 Z2109 121),Z7719,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2933 121),Z3873⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z6577,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,Z2367,Z3174,(R Z4983 u12 12)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z5236,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1505,(R Z6875 u68 68),Z1505,Z1505⟩,Z2578,Z3418⟩,⟨⟨Z654,Z5452,Z654,Z654⟩,⟨Z1765,Z7552,Z1765,Z1765⟩,Z2781,Z3726⟩,⟨⟨(R Z933 u66 66),(R Z6013 u68 68),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z2214,Z7785,Z2214,Z2214⟩,(R u57 Z2952 57),(R Z4657 u56 56)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6620 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2406,Z3206,(R Z5010 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z5329,(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1530,(R (R Z7324 u85 85) u104 104),Z1530,Z1530⟩,Z2621,Z3491⟩,⟨⟨(R u16 Z687 16),Z5607,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u37 Z1880 37),(R Z7599 u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2830 u56 56),Z3776⟩,⟨⟨Z1005,Z6282,Z1005,Z1005⟩,⟨(R u37 Z2281 37),(R Z7809 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4922 u12 12)⟩,⟨⟨(R Z1358 u74 74),(R Z6777 u68 68),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2435,Z3259,(R Z5039 u12 12)⟩⟩,⟨⟨⟨(R Z455 u74 74),Z5357,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1565 27),(R Z7376 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2673 u36 36) u56 56),Z3550⟩,⟨⟨(R u71 Z768 71),(R Z5748 u56 56),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u101 Z1996 101),(R Z7623 u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2858,Z3823⟩,⟨⟨Z1095,Z6388,Z1095,Z1095⟩,Z2329,(R u57 Z3112 57),(R Z4952 u12 12)⟩,⟨⟨(R u91 Z1392 91),(R (R Z6813 u68 68) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u44 (R u16 Z2453 16) 44),Z3294,Z5079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5174 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1469,(R (R Z6857 u68 68) u104 104),Z1469,Z1469⟩,Z2552,Z3327⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z5404 u56 56),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R Z1654 u88 88),Z7533,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u101 Z2729 101),Z3647⟩,⟨⟨Z883,(R Z5994 u68 68),Z883,Z883⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7728,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2938 121),Z3881⟩,⟨⟨(R u24 Z1152 24),Z6586,(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R Z2376 u102 102),Z3181,(R Z4995 u12 12)⟩⟩,⟨⟨⟨Z88,Z5313,Z88,Z88⟩,⟨Z1510,(R Z6879 u68 68),Z1510,Z1510⟩,(R u98 Z2583 98),Z3445⟩,⟨⟨(R Z668 u69 69),Z5462,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1788 u36 36),Z7556,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2792,Z3742⟩,⟨⟨(R u27 Z945 27),(R Z6018 u68 68),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z2221 u108 108),Z7791,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2974 121),(R Z4908 u12 12)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z6660,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2415,Z3210,(R (R (R Z5017 u12 12) u36 36) u56 56)⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z5338,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨Z1540,Z7349,Z1540,Z1540⟩,Z2630,Z3512⟩,⟨⟨Z707,(R Z5659 u56 56),Z707,Z707⟩,⟨(R u101 Z1895 101),(R Z7603 u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2836,Z3786⟩,⟨⟨Z1013,Z6366,Z1013,Z1013⟩,⟨(R u37 Z2290 37),(R Z7813 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3052,(R Z4930 u12 12)⟩,⟨⟨(R u91 Z1379 91),(R Z6797 u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 Z2440 44),Z3265,(R (R Z5047 u12 12) u56 56)⟩⟩,⟨⟨⟨(R (R u10 Z481 10) u12 12),Z5362,(R (R u10 Z481 10) u12 12),(R (R u10 Z481 10) u12 12)⟩,⟨(R u91 Z1584 91),Z7388,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2680,Z3568⟩,⟨⟨(R u16 Z781 16),(R Z5847 u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z7699,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2896,Z3833⟩,⟨⟨Z1100,(R (R Z6418 u85 85) u104 104),Z1100,Z1100⟩,Z2342,(R u121 Z3136 121),(R Z4957 u12 12)⟩,⟨⟨(R u27 Z1398 27),(R (R Z6817 u68 68) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2482 u104 104) u108 108),Z3304,(R Z5084 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5188 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1497 u85 85),(R (R Z6861 u68 68) u104 104),(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R Z2565 u34 34),Z3353⟩,⟨⟨Z618,Z5417,Z618,Z618⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7537,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u101 Z2740 101),Z3670⟩,⟨⟨Z906,(R (R Z5998 u68 68) u104 104),Z906,Z906⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z7771 u104 104),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2942 121),(R Z4057 u12 12)⟩,⟨⟨(R u24 Z1202 24),Z6598,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R Z2381 u102 102),Z3196,(R Z5000 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5317 u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1515,(R Z6883 u68 68),Z1515,Z1515⟩,(R u98 Z2587 98),Z3463⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z5504 u56 56),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R Z1812 u97 97),Z7561,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R Z2802 u102 102),Z3747⟩,⟨⟨(R u91 Z973 91),(R Z6028 u68 68),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 Z2229 44),Z7795,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2979 121),(R Z4912 u12 12)⟩,⟨⟨(R u10 Z1324 10),(R (R Z6766 u68 68) u85 85),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2424,Z3234,(R (R Z5025 u12 12) u56 56)⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z5345,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨Z1546,Z7367,Z1546,Z1546⟩,Z2644,Z3522⟩,⟨⟨(R u16 Z725 16),Z5725,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1958,(R (R Z7608 u85 85) u104 104),Z1958,Z1958⟩,Z2841,Z3799⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z6371 u104 104),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u101 Z2310 101),(R Z7817 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3096,(R Z4940 u12 12)⟩,⟨⟨(R u91 Z1383 91),(R Z6802 u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u16 Z2444 16),Z3271,(R Z5056 u12 12)⟩⟩,⟨⟨⟨(R (R u10 Z485 10) u12 12),(R Z5369 u56 56),(R (R u10 Z485 10) u12 12),(R (R u10 Z485 10) u12 12)⟩,⟨(R u91 Z1591 91),(R (R Z7493 u85 85) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2686,Z3579⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z5851,(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7703,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R (R Z2911 u88 88) u104 104),Z3841⟩,⟨⟨(R u24 Z1108 24),Z6498,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R Z2351 u38 38),(R u121 Z3143 121),(R Z4964 u12 12)⟩,⟨⟨(R u91 Z1421 91),(R Z6834 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3308,Z5120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5211,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1501,(R Z6871 u68 68),Z1501,Z1501⟩,Z2571,Z3412⟩,⟨⟨Z640,(R Z5433 u36 36),Z640,Z640⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R Z7542 u104 104),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,(R (R Z2776 u38 38) u56 56),Z3692⟩,⟨⟨Z913,(R Z6006 u68 68),Z913,Z913⟩,⟨(R u44 Z2175 44),(R Z7775 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2947 57),(R (R Z4107 u12 12) u56 56)⟩,⟨⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z6612 u104 104),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,Z2394,Z3201,(R Z5006 u12 12)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z5324,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1521,Z7314,Z1521,Z1521⟩,Z2600,Z3472⟩,⟨⟨(R u10 Z678 10),Z5600,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u98 Z1847 98),(R (R Z7580 u85 85) u104 104),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2806,Z3753⟩,⟨⟨Z989,Z6260,Z989,Z989⟩,⟨(R u44 (R (R Z2248 u12 12) u36 36) 44),(R Z7805 u104 104),(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u44 (R (R Z2248 u12 12) u36 36) 44)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4918 u12 12)⟩,⟨⟨(R Z1354 u74 74),(R Z6773 u68 68),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2431,Z3246,(R Z5033 u12 12)⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),Z5350,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1551,(R Z7372 u104 104),Z1551,Z1551⟩,Z2651,Z3545⟩,⟨⟨(R u71 Z761 71),Z5736,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u37 Z1969 37),(R Z7618 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2854,Z3813⟩,⟨⟨Z1063,Z6384,Z1063,Z1063⟩,⟨(R u101 Z2317 101),Z7843,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3105,(R Z4945 u12 12)⟩,⟨⟨(R u91 Z1388 91),(R (R Z6807 u68 68) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2449,Z3280,(R Z5069 u56 56)⟩⟩,⟨⟨⟨(R u91 Z546 91),(R Z5375 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1606,Z7513,Z1606,Z1606⟩,Z2692,Z3598⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z5974 u68 68),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u121 Z2096 121),(R Z7708 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2929 57),Z3861⟩,⟨⟨(R u70 Z1138 70),(R Z6503 u104 104),(R u70 Z1138 70),(R u70 Z1138 70)⟩,Z2356,Z3158,(R Z4972 u12 12)⟩,⟨⟨(R u91 Z1426 91),(R Z6838 u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2519 121),Z3312,Z5139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5146,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1447,(R Z6853 u68 68),Z1447,Z1447⟩,(R Z2537 u97 97),Z3319⟩,⟨⟨(R u91 Z558 91),(R Z5399 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z7519,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,(R u37 Z2716 37),Z3620⟩,⟨⟨(R u65 Z859 65),(R Z5986 u68 68),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z2112 u97 97),Z7721,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2934 121),Z3874⟩,⟨⟨Z1148,Z6579,Z1148,Z1148⟩,Z2368,Z3175,(R (R Z4987 u12 12) u56 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5247,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1506,(R Z6876 u68 68),Z1506,Z1506⟩,(R u98 Z2579 98),Z3420⟩,⟨⟨Z660,Z5457,Z660,Z660⟩,⟨Z1782,Z7553,Z1782,Z1782⟩,Z2783,Z3727⟩,⟨⟨(R Z934 u66 66),(R Z6014 u68 68),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z2217 u108 108),Z7786,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2953 57),(R Z4659 u56 56)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z6622 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2407,Z3207,(R Z5011 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z5334,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨Z1535,Z7344,Z1535,Z1535⟩,Z2623,Z3493⟩,⟨⟨(R u10 Z690 10),(R (R Z5613 u36 36) u56 56),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u37 Z1881 37),(R Z7600 u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2831 u56 56),Z3780⟩,⟨⟨(R u24 Z1006 24),(R Z6350 u85 85),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z2284 37),(R Z7810 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4924 u12 12)⟩,⟨⟨(R u27 Z1372 27),(R Z6778 u68 68),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u44 Z2436 44),Z3260,(R Z5040 u12 12)⟩⟩,⟨⟨⟨(R u10 Z465 10),(R Z5359 u56 56),(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u27 Z1566 27),Z7385,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2676,Z3551⟩,⟨⟨(R u71 Z770 71),(R Z5749 u56 56),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z7627 u85 85),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2886,Z3824⟩,⟨⟨(R u24 Z1096 24),(R Z6406 u85 85),(R u24 Z1096 24),(R u24 Z1096 24)⟩,Z2332,(R u57 Z3118 57),(R Z4953 u12 12)⟩,⟨⟨(R u91 Z1393 91),(R (R Z6814 u68 68) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u44 (R u16 Z2454 16) 44),Z3298,Z5081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5178,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1470,(R (R Z6858 u68 68) u104 104),Z1470,Z1470⟩,Z2554,Z3341⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R Z5413 u56 56),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R (R Z1656 u80 80) u88 88),Z7534,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u101 Z2732 101),Z3651⟩,⟨⟨Z896,(R Z5995 u68 68),Z896,Z896⟩,⟨(R u10 Z2136 10),Z7729,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z2939 121),Z3882⟩,⟨⟨(R u71 Z1193 71),Z6588,(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R Z2377 u102 102),Z3187,(R Z4997 u12 12)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5314,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1511,(R Z6880 u68 68),Z1511,Z1511⟩,(R u98 Z2584 98),Z3446⟩,⟨⟨(R Z669 u69 69),(R (R Z5469 u36 36) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1789 u36 36),Z7557,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2794,Z3743⟩,⟨⟨(R u27 Z954 27),(R Z6020 u68 68),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2222,Z7792,Z2222,Z2222⟩,(R u121 Z2975 121),(R Z4909 u12 12)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z6676,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2416,Z3211,(R (R Z5018 u12 12) u36 36)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),Z5339,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102)⟩,⟨Z1541,(R Z7362 u104 104),Z1541,Z1541⟩,Z2632,Z3517⟩,⟨⟨(R u70 Z717 70),Z5661,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u101 Z1896 101),(R Z7604 u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2837,Z3789⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z6368,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u37 Z2291 37),(R Z7814 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u44 Z3069 44),(R Z4931 u12 12)⟩,⟨⟨(R u91 Z1380 91),(R (R Z6798 u68 68) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 Z2441 44),Z3267,(R (R Z5051 u12 12) u56 56)⟩⟩,⟨⟨⟨(R (R u10 Z482 10) u12 12),(R Z5363 u36 36),(R (R u10 Z482 10) u12 12),(R (R u10 Z482 10) u12 12)⟩,⟨(R u91 Z1585 91),Z7392,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2683,Z3572⟩,⟨⟨(R u16 Z787 16),(R Z5848 u56 56),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7700,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R (R Z2908 u88 88) u104 104),Z3835⟩,⟨⟨Z1102,(R (R Z6420 u85 85) u104 104),Z1102,Z1102⟩,Z2345,(R u121 Z3137 121),(R Z4959 u12 12)⟩,⟨⟨(R u27 Z1399 27),(R Z6830 u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3305,Z5085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5195,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1498 u85 85),(R (R Z6862 u68 68) u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2567 u34 34),Z3355⟩,⟨⟨Z621,(R Z5427 u56 56),Z621,Z621⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7538,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2748 u85 85),Z3689⟩,⟨⟨Z908,(R (R Z5999 u68 68) u104 104),Z908,Z908⟩,⟨Z2170,(R Z7772 u104 104),Z2170,Z2170⟩,(R u121 Z2943 121),(R Z4059 u12 12)⟩,⟨⟨(R u24 Z1206 24),(R Z6606 u104 104),(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2382,Z3198,(R Z5003 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5320,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1516,(R Z7307 u85 85),Z1516,Z1516⟩,Z2589,Z3469⟩,⟨⟨(R u16 Z674 16),(R (R Z5547 u36 36) u56 56),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R Z1813 u97 97),Z7562,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R Z2803 u102 102),Z3749⟩,⟨⟨(R u91 Z977 91),Z6238,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2235 44),Z7796,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2980 121),(R Z4913 u12 12)⟩,⟨⟨Z1329,(R Z6768 u68 68),Z1329,Z1329⟩,Z2428,Z3236,(R Z5026 u12 12)⟩⟩,⟨⟨⟨(R u72 (R u71 Z336 71) 72),Z5346,(R u72 (R u71 Z336 71) 72),(R u72 (R u71 Z336 71) 72)⟩,⟨Z1548,Z7368,Z1548,Z1548⟩,Z2646,Z3524⟩,⟨⟨(R u16 Z727 16),Z5730,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u37 Z1959 37),(R (R Z7609 u85 85) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2845,Z3806⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z6372 u104 104),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u101 Z2311 101),Z7836,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3099 u108 108),(R Z4941 u12 12)⟩,⟨⟨(R u91 Z1384 91),(R Z6803 u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u44 Z2446 44),Z3274,Z5062⟩⟩,⟨⟨⟨Z512,Z5370,Z512,Z512⟩,⟨(R u91 Z1592 91),(R Z7495 u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2687,Z3589⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z5852,(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z7704,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u57 Z2916 57),Z3854⟩,⟨⟨(R u24 Z1110 24),Z6500,(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R Z2353 u38 38),(R u121 Z3144 121),(R Z4965 u12 12)⟩,⟨⟨(R u91 Z1422 91),(R Z6835 u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2490 57),Z3309,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5215,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1502,(R Z6872 u68 68),Z1502,Z1502⟩,(R u98 Z2573 98),Z3413⟩,⟨⟨Z642,Z5441,Z642,Z642⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R Z7543 u104 104),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,(R (R Z2777 u38 38) u56 56),Z3694⟩,⟨⟨Z922,(R Z6007 u68 68),Z922,Z922⟩,⟨(R u44 Z2179 44),Z7782,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 Z2948 57),Z4271⟩,⟨⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z6614 u104 104),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,Z2401,Z3202,(R Z5007 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z5325,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1524,Z7316,Z1524,Z1524⟩,Z2613,Z3473⟩,⟨⟨Z681,Z5601,Z681,Z681⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z7582 u85 85),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,Z2824,Z3756⟩,⟨⟨(R u24 Z995 24),(R Z6262 u104 104),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),(R Z7806 u104 104),(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4919 u12 12)⟩,⟨⟨Z1355,(R Z6774 u68 68),Z1355,Z1355⟩,Z2432,Z3251,(R Z5036 u12 12)⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z5351,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1552,(R Z7373 u104 104),Z1552,Z1552⟩,Z2656,Z3546⟩,⟨⟨(R u71 Z764 71),Z5737,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u37 Z1970 37),(R Z7619 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2855,Z3814⟩,⟨⟨Z1065,Z6385,Z1065,Z1065⟩,⟨(R u101 Z2320 101),Z7849,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3106 57),(R Z4946 u12 12)⟩,⟨⟨(R u91 Z1389 91),(R (R Z6809 u68 68) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u16 Z2450 16),Z3283,Z5075⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R Z5378 u36 36) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z7514 u104 104),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,Z2695,Z3602⟩,⟨⟨Z830,(R Z5975 u68 68),Z830,Z830⟩,⟨(R u121 Z2100 121),(R Z7709 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2930 121),Z3862⟩,⟨⟨Z1139,(R Z6504 u104 104),Z1139,Z1139⟩,Z2361,Z3166,(R Z4979 u12 12)⟩,⟨⟨(R u91 Z1427 91),(R (R Z6848 u68 68) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2523 121),Z3313,Z5140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5153 u36 36) u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1455,(R Z6854 u68 68),Z1455,Z1455⟩,Z2541,Z3321⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),Z5400,(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z7521,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,(R u37 Z2720 37),Z3642⟩,⟨⟨(R u65 Z866 65),(R Z5988 u68 68),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z2117,Z7723,Z2117,Z2117⟩,(R u121 Z2935 121),Z3875⟩,⟨⟨(R u24 Z1149 24),Z6580,(R u24 Z1149 24),(R u24 Z1149 24)⟩,Z2371,Z3178,(R Z4991 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5264 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1507,(R Z6877 u68 68),Z1507,Z1507⟩,Z2580,Z3441⟩,⟨⟨(R Z665 u69 69),Z5458,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1786 u36 36),Z7554,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2784,Z3729⟩,⟨⟨(R Z935 u66 66),(R Z6015 u68 68),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R Z2219 u108 108),Z7788,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2955 57),(R Z4904 u12 12)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z6626 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2409,Z3208,(R (R Z5013 u12 12) u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5335,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1537,(R Z7345 u104 104),Z1537,Z1537⟩,Z2626,Z3495⟩,⟨⟨(R u70 Z705 70),(R Z5649 u56 56),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u37 Z1885 37),(R Z7601 u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2833,Z3783⟩,⟨⟨(R u24 Z1007 24),Z6358,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u37 Z2285 37),(R Z7811 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4926 u12 12)⟩,⟨⟨(R u27 Z1377 27),(R (R Z6793 u68 68) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2437,Z3262,(R Z5041 u12 12)⟩⟩,⟨⟨⟨(R u10 Z478 10),Z5360,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1571 27),Z7386,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2677,Z3563⟩,⟨⟨(R Z773 u80 80),(R (R Z5784 u36 36) u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 Z1998 101),(R Z7628 u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2887,Z3825⟩,⟨⟨(R u24 Z1097 24),(R Z6414 u85 85),(R u24 Z1097 24),(R u24 Z1097 24)⟩,Z2335,(R u57 Z3123 57),(R Z4954 u12 12)⟩,⟨⟨Z1394,(R (R Z6815 u68 68) u85 85),Z1394,Z1394⟩,(R u16 Z2455 16),Z3299,Z5082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5180,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1495 u85 85),(R (R Z6859 u68 68) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2559,Z3351⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z5415,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R (R Z1657 u80 80) u88 88),Z7535,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u101 Z2734 101),Z3661⟩,⟨⟨Z898,(R Z5996 u68 68),Z898,Z898⟩,⟨(R u98 Z2148 98),Z7732,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2940 121),Z3883⟩,⟨⟨(R u71 Z1194 71),Z6590,(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R Z2379 u102 102),Z3193,(R (R Z4998 u12 12) u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5315,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1512,(R Z6881 u68 68),Z1512,Z1512⟩,Z2585,Z3447⟩,⟨⟨(R Z670 u69 69),(R Z5490 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1799,Z7558,Z1799,Z1799⟩,Z2797,Z3745⟩,⟨⟨(R u91 Z967 91),(R Z6021 u68 68),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 Z2224 44),Z7793,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2977 121),(R Z4910 u12 12)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z6692,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2420,Z3219,(R Z5021 u12 12)⟩⟩,⟨⟨⟨(R u72 (R u71 Z331 71) 72),Z5340,(R u72 (R u71 Z331 71) 72),(R u72 (R u71 Z331 71) 72)⟩,⟨Z1542,Z7364,Z1542,Z1542⟩,Z2639,Z3519⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z5710 u36 36),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u101 Z1901 101),(R (R Z7606 u85 85) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2839,Z3792⟩,⟨⟨(R Z1037 u88 88),(R Z6369 u104 104),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z2304 101),(R Z7815 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3074,(R Z4937 u12 12)⟩,⟨⟨(R u91 Z1381 91),(R Z6800 u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u44 (R u16 Z2442 16) 44),Z3268,(R (R Z5052 u12 12) u56 56)⟩⟩,⟨⟨⟨(R (R u10 Z483 10) u12 12),Z5364,(R (R u10 Z483 10) u12 12),(R (R u10 Z483 10) u12 12)⟩,⟨(R u91 Z1586 91),(R Z7490 u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2684,Z3574⟩,⟨⟨(R u16 Z793 16),(R Z5849 u56 56),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7701,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R (R Z2909 u88 88) u104 104),Z3837⟩,⟨⟨Z1104,(R Z6428 u85 85),Z1104,Z1104⟩,Z2348,(R u121 Z3138 121),(R (R Z4962 u12 12) u56 56)⟩,⟨⟨(R u27 Z1401 27),(R (R Z6831 u68 68) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2485 u80 80) u104 104),Z3306,Z5086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5201,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1499 u85 85),(R Z6869 u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2568,Z3357⟩,⟨⟨Z634,Z5431,Z634,Z634⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7540 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2753,Z3690⟩,⟨⟨Z909,(R (R Z6000 u68 68) u104 104),Z909,Z909⟩,⟨(R u44 Z2171 44),(R Z7773 u104 104),(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u121 Z2944 121),(R Z4063 u12 12)⟩,⟨⟨(R u24 Z1212 24),(R Z6608 u104 104),(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2387,Z3199,(R Z5004 u12 12)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5321,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1518,Z7311,Z1518,Z1518⟩,Z2594,Z3470⟩,⟨⟨(R u16 Z675 16),Z5587,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R Z1814 u97 97),Z7563,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z2804 u102 102),Z3750⟩,⟨⟨(R u91 Z979 91),Z6240,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),(R Z7803 u104 104),(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,(R u121 Z2981 121),(R Z4914 u12 12)⟩,⟨⟨Z1344,(R Z6770 u68 68),Z1344,Z1344⟩,Z2429,Z3240,(R Z5029 u12 12)⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),(R Z5348 u56 56),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1549,Z7369,Z1549,Z1549⟩,Z2647,Z3525⟩,⟨⟨(R u16 Z728 16),Z5732,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u37 Z1960 37),(R (R Z7610 u85 85) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2850,Z3810⟩,⟨⟨Z1047,Z6378,Z1047,Z1047⟩,⟨(R u101 Z2313 101),Z7837,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3102 u108 108),(R (R Z4942 u12 12) u36 36)⟩,⟨⟨(R u91 Z1385 91),(R Z6804 u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u44 Z2447 44),Z3276,Z5065⟩⟩,⟨⟨⟨(R u27 Z531 27),Z5371,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1597 91),(R Z7497 u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2689,Z3593⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5870 u56 56),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z7706 u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z2923 57),Z3858⟩,⟨⟨Z1113,(R Z6501 u104 104),Z1113,Z1113⟩,(R Z2354 u38 38),(R u121 Z3149 121),(R Z4967 u12 12)⟩,⟨⟨(R u91 Z1423 91),(R Z6836 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2497 57),Z3310,Z5133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5218 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1503,(R Z6873 u68 68),Z1503,Z1503⟩,Z2574,Z3415⟩,⟨⟨Z643,Z5443,Z643,Z643⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z7544 u104 104),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,(R (R Z2779 u38 38) u56 56),Z3696⟩,⟨⟨(R Z930 u66 66),(R Z6008 u68 68),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z2196,Z7783,Z2196,Z2196⟩,(R u57 Z2950 57),Z4287⟩,⟨⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z6616 u104 104),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,Z2403,Z3204,(R (R Z5008 u12 12) u56 56)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5326,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1526,Z7319,Z1526,Z1526⟩,Z2616,Z3475⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z5602,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u37 Z1878 37),(R Z7584 u85 85),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R Z2827 u56 56),Z3757⟩,⟨⟨(R u24 Z1001 24),(R Z6263 u104 104),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2276,(R Z7807 u104 104),Z2276,Z2276⟩,(R u57 (R u27 Z3014 27) 57),(R Z4920 u12 12)⟩,⟨⟨(R Z1356 u74 74),(R Z6775 u68 68),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2433,Z3257,(R Z5037 u12 12)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5352,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1559 27),(R Z7374 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2662,Z3547⟩,⟨⟨(R u71 Z765 71),Z5745,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u37 Z1972 37),(R Z7620 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2856,Z3816⟩,⟨⟨Z1066,Z6386,Z1066,Z1066⟩,(R u101 Z2322 101),(R u57 Z3110 57),(R (R Z4948 u12 12) u56 56)⟩,⟨⟨(R u91 Z1390 91),(R (R (R Z6810 u68 68) u85 85) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u16 Z2451 16),(R Z3288 u56 56),Z5076⟩⟩,⟨⟨⟨(R u91 Z550 91),Z5383,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z7516,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,Z2700,Z3603⟩,⟨⟨(R u1 Z836 1),(R Z5976 u68 68),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u121 Z2102 121),(R Z7710 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2931 121),Z3866⟩,⟨⟨(R u70 Z1140 70),(R Z6570 u104 104),(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2362,Z3172,(R Z4980 u12 12)⟩,⟨⟨(R u91 Z1428 91),(R Z6850 u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2525 121),Z3314,Z5142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5172,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1467,(R Z6855 u68 68),Z1467,Z1467⟩,Z2548,Z3326⟩,⟨⟨(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),Z5401,(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7531 u104 104),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2722,Z3645⟩,⟨⟨(R Z878 u85 85),(R Z5993 u68 68),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u10 Z2124 10),Z7727,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2937 121),Z3880⟩,⟨⟨(R u24 Z1150 24),Z6584,(R u24 Z1150 24),(R u24 Z1150 24)⟩,Z2374,Z3180,(R (R Z4992 u12 12) u36 36)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z5292,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1509,(R Z6878 u68 68),Z1509,Z1509⟩,(R u98 Z2581 98),Z3443⟩,⟨⟨(R Z666 u69 69),(R Z5460 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1787 u36 36),Z7555,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2786,Z3732⟩,⟨⟨(R u27 Z941 27),(R Z6016 u68 68),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z2220 u108 108),Z7789,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2973 121),(R Z4905 u12 12)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z6628 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2411,Z3209,(R (R Z5014 u12 12) u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z5337,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1538,Z7347,Z1538,Z1538⟩,Z2627,Z3496⟩,⟨⟨(R u70 Z706 70),Z5657,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7602 u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2834,Z3784⟩,⟨⟨(R u24 Z1008 24),Z6360,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z2287 37),(R Z7812 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4929 u12 12)⟩,⟨⟨(R u91 Z1378 91),(R Z6795 u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u16 Z2439 16),Z3264,(R (R Z5043 u12 12) u56 56)⟩⟩,⟨⟨⟨(R (R u10 Z480 10) u12 12),Z5361,(R (R u10 Z480 10) u12 12),(R (R u10 Z480 10) u12 12)⟩,⟨(R u91 Z1580 91),Z7387,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2679,Z3564⟩,⟨⟨(R u16 Z780 16),(R Z5819 u56 56),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z7697 u104 104),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2890,Z3830⟩,⟨⟨(R u24 Z1099 24),(R Z6416 u85 85),(R u24 Z1099 24),(R u24 Z1099 24)⟩,Z2341,(R u121 Z3132 121),(R Z4955 u12 12)⟩,⟨⟨(R u27 Z1396 27),(R (R Z6816 u68 68) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2464,Z3301,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5184,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1496,(R (R Z6860 u68 68) u104 104),Z1496,Z1496⟩,(R Z2564 u34 34),Z3352⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),Z5416,(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108)⟩,⟨(R (R Z1658 u80 80) u88 88),Z7536,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u101 Z2738 101),Z3663⟩,⟨⟨Z904,(R (R Z5997 u68 68) u104 104),Z904,Z904⟩,⟨(R u98 Z2160 98),(R Z7770 u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2941 121),Z3888⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z6592,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R Z2380 u102 102),Z3195,(R Z4999 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5316,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1513,(R Z6882 u68 68),Z1513,Z1513⟩,(R u98 Z2586 98),Z3449⟩,⟨⟨Z671,Z5492,Z671,Z671⟩,⟨Z1800,Z7560,Z1800,Z1800⟩,(R Z2800 u102 102),Z3746⟩,⟨⟨(R u91 Z971 91),(R Z6023 u68 68),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2226 44),Z7794,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2978 121),(R (R Z4911 u12 12) u36 36)⟩,⟨⟨Z1307,(R Z6765 u68 68),Z1307,Z1307⟩,Z2421,Z3233,(R Z5022 u12 12)⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z5341,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨Z1544,Z7365,Z1544,Z1544⟩,Z2642,Z3521⟩,⟨⟨Z724,(R (R Z5713 u36 36) u56 56),Z724,Z724⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R Z7607 u85 85) u104 104),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,Z2840,Z3795⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z6370 u104 104),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u101 Z2307 101),(R Z7816 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3089,(R Z4939 u12 12)⟩,⟨⟨(R u91 Z1382 91),(R Z6801 u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2443,Z3270,(R (R Z5053 u12 12) u56 56)⟩⟩,⟨⟨⟨(R u10 Z484 10),Z5366,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1590 91),(R Z7492 u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2685,Z3575⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z5850,(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7702,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R (R Z2910 u88 88) u104 104),Z3839⟩,⟨⟨(R u24 Z1106 24),(R Z6438 u85 85),(R u24 Z1106 24),(R u24 Z1106 24)⟩,(R Z2350 u38 38),(R u121 Z3142 121),(R Z4963 u12 12)⟩,⟨⟨(R u27 Z1403 27),(R Z6833 u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3307,Z5087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5205,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1500,(R Z6870 u68 68),Z1500,Z1500⟩,(R u98 Z2570 98),Z3359⟩,⟨⟨Z639,Z5432,Z639,Z639⟩,⟨(R u98 Z1752 98),(R Z7541 u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R (R Z2774 u38 38) u56 56),Z3691⟩,⟨⟨Z910,(R Z6005 u68 68),Z910,Z910⟩,⟨(R u44 Z2172 44),(R Z7774 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2945 121),(R Z4095 u12 12)⟩,⟨⟨(R (R u24 Z1223 24) u56 56),(R Z6610 u104 104),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,Z2390,Z3200,(R Z5005 u12 12)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5323 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1519,(R Z7312 u104 104),Z1519,Z1519⟩,Z2597,Z3471⟩,⟨⟨(R u10 Z677 10),Z5596,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1817 u97 97),(R Z7579 u85 85),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2805 u102 102),Z3752⟩,⟨⟨(R u91 Z980 91),(R Z6242 u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R Z2246 u12 12) 44),(R Z7804 u104 104),(R u44 (R Z2246 u12 12) 44),(R u44 (R Z2246 u12 12) 44)⟩,(R u121 Z2982 121),(R (R Z4917 u12 12) u56 56)⟩,⟨⟨Z1351,(R (R Z6771 u68 68) u104 104),Z1351,Z1351⟩,Z2430,Z3245,(R (R Z5032 u12 12) u56 56)⟩⟩,⟨⟨⟨Z406,Z5349,Z406,Z406⟩,⟨Z1550,(R Z7371 u104 104),Z1550,Z1550⟩,Z2649,Z3534⟩,⟨⟨(R Z750 u7 7),(R Z5734 u56 56),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u37 Z1961 37),(R (R Z7611 u85 85) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2853,Z3811⟩,⟨⟨Z1057,Z6380,Z1057,Z1057⟩,⟨(R u101 Z2316 101),Z7838,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3103 u108 108),(R Z4943 u12 12)⟩,⟨⟨(R u91 Z1387 91),(R Z6805 u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 (R u16 Z2448 16) 44),Z3277,Z5066⟩⟩,⟨⟨⟨(R u91 Z541 91),Z5372,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1598 91),(R Z7500 u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2690,Z3596⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R Z5966 u68 68),(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u121 Z2093 121),(R Z7707 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2926 57),Z3859⟩,⟨⟨(R Z1120 u6 6),(R Z6502 u104 104),(R Z1120 u6 6),(R Z1120 u6 6)⟩,(R Z2355 u38 38),(R u121 Z3150 121),(R Z4971 u12 12)⟩,⟨⟨(R u91 Z1425 91),(R Z6837 u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2516 121),Z3311,(R Z5134 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5221,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1504,(R Z6874 u68 68),Z1504,Z1504⟩,(R u98 Z2577 98),Z3417⟩,⟨⟨Z645,(R Z5450 u56 56),Z645,Z645⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R Z7545 u104 104),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,Z2780,Z3716⟩,⟨⟨(R Z932 u66 66),(R Z6012 u68 68),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z2207,Z7784,Z2207,Z2207⟩,(R u57 Z2951 57),Z4621⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6618 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2404,Z3205,(R Z5009 u12 12)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5327,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1528,(R Z7323 u85 85),Z1528,Z1528⟩,Z2618,Z3489⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z5606,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u37 Z1879 37),(R (R Z7597 u85 85) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2829 u56 56),Z3775⟩,⟨⟨(R u24 Z1002 24),(R Z6264 u104 104),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z2278 37),(R Z7808 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4921 u12 12)⟩,⟨⟨(R Z1357 u74 74),(R Z6776 u68 68),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2434,Z3258,(R (R Z5038 u12 12) u56 56)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5356,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1560 27),(R Z7375 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2670 u36 36) u56 56),Z3548⟩,⟨⟨Z766,(R Z5747 u56 56),Z766,Z766⟩,⟨(R u101 Z1995 101),(R Z7621 u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2857,Z3817⟩,⟨⟨Z1067,Z6387,Z1067,Z1067⟩,Z2325,(R u57 Z3111 57),(R Z4949 u12 12)⟩,⟨⟨(R u91 Z1391 91),(R (R Z6812 u68 68) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u44 Z2452 44),Z3292,Z5077⟩⟩,⟨⟨⟨(R u91 Z554 91),Z5388,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u24 Z1621 24),Z7517,(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R u37 Z2703 37),Z3604⟩,⟨⟨(R u1 Z842 1),(R (R Z5978 u68 68) u85 85),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u121 Z2106 121),(R Z7711 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2932 121),Z3868⟩,⟨⟨(R u70 Z1141 70),(R Z6572 u104 104),(R u70 Z1141 70),(R u70 Z1141 70)⟩,Z2365,Z3173,(R (R Z4981 u12 12) u36 36)⟩,⟨⟨(R u91 Z1429 91),(R Z6851 u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2529 121),Z3315,Z5143⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22373 ok22373)
