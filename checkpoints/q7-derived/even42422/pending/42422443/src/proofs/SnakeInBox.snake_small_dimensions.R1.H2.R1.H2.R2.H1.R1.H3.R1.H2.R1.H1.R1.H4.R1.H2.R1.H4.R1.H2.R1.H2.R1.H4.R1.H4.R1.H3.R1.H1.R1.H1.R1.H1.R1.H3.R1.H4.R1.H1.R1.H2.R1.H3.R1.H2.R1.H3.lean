import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s18799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026915284315570216) (lf 57349) (lf 57349)) (lf 132504104607913) (lf 6913040483) (lf 3211529)) (node (node (lf 95118293082253) (lf 882803942651101196) (lf 95118293082253) (lf 95118293082253)) (lf 35738222026805) (lf 136905372803273) (lf 3391859)) (node (node (lf 101165338640520) (lf 140754066145384) (lf 101165338640520) (lf 101165338640520)) (lf 1728707) (lf 1153054011731804336) (lf 139651064365182)) (node (node (lf 3288670217) (lf 127555160834096) (lf 3288670217) (lf 3288670217)) (lf 14430134419) (lf 17114816699) (lf 125355869470820))) (node (node (node (lf 4630585349) (lf 900825489865179176) (lf 4630585349) (lf 4630585349)) (lf 11363716799950966136882) (lf 7852564549) (lf 3227941)) (node (node (lf 113261375897734) (lf 1071941381091909658) (lf 113261375897734) (lf 113261375897734)) (lf 103916399665325) (lf 16846266603) (lf 3441023)) (node (node (lf 4093878285) (lf 140752253419528) (lf 4093878285) (lf 4093878285)) (lf 127008023044231) (lf 1859795) (lf 1116999922857476160)) (node (node (lf 8560118009301034123400) (lf 129755526299716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 122609976631447) (lf 141304224719037) (lf 963864888458526744))) (node (node (node (lf 1122439) (lf 1135006073687605300) (lf 1122439) (lf 1122439)) (lf 1564839) (lf 61029808365639) (lf 3424567)) (node (node (lf 14295474323) (lf 120959433859140) (lf 14295474323) (lf 14295474323)) (lf 4362592315) (lf 8855504637150434525356) (lf 1116999920173121560)) (node (node (lf 12819095707) (lf 130851279847436) (lf 12819095707) (lf 12819095707)) (lf 876623) (lf 16980549861) (lf 1035953271707844708)) (node (node (lf 1433647) (lf 2097372) (lf 1433647) (lf 1433647)) (lf 1794139) (lf 1720444884832141374) (lf 8486258964412544385052))) (node (node (node (lf 84122371432581) (lf 8486457142587358347328) (lf 84122371432581) (lf 84122371432581)) (lf 12953526425) (lf 57731273498665) (lf 3293511)) (node (node (lf 10268893331) (lf 1818803) (lf 10268893331) (lf 10268893331)) (lf 4362575921) (lf 8855513644349823500462) (lf 1026927928699289640)) (node (node (lf 160535408967684) (lf 14899429402) (lf 160535408967684) (lf 160535408967684)) (lf 13758931085) (lf 1153058410315284712) (lf 954848892573876252)) (node (lf 167130062790702) (lf 1135028616763703500) (lf 141304224751857) (lf 7084387479601361141788)))) (node (node (node (node (lf 1204357) (lf 8412499016312405999656) (lf 1204357) (lf 1204357)) (lf 8855234388183685070992) (lf 15772475619) (lf 3326217)) (node (node (lf 918828892453732493) (lf 9396215820) (lf 918828892453732493) (lf 918828892453732493)) (lf 68723570860085) (lf 8855486620552901755048) (lf 3408249)) (node (node (lf 10404369013426501156891) (lf 96766150443016) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1459221259480481796) (lf 111830139851395718072385586) (lf 963877534721294388)) (node (node (lf 57727649128457) (lf 107764756545596) (lf 57727649128457) (lf 57727649128457)) (lf 5704933445) (lf 2072701) (lf 139649520631934))) (node (node (node (lf 9463472261) (lf 1026930677478359080) (lf 9463472261) (lf 9463472261)) (lf 516147) (lf 130307497681093) (lf 3195179)) (node (node (lf 97316510998665) (lf 11812134960) (lf 97316510998665) (lf 97316510998665)) (lf 106115557138589) (lf 1941613) (lf 107215269789760)) (node (node (lf 103914386186381) (lf 990876589812301836) (lf 103914386186381) (lf 103914386186381)) (lf 8486466154191170060422) (lf 2007157) (lf 126457260564582)) (node (node (lf 163834346553390) (lf 8781695121958818873412) (lf 163834346553390) (lf 163834346553390)) (lf 1108003719927611542) (lf 139104664527069) (lf 8412553050711841521688))) (node (node (node (lf 1237127) (lf 1135012670757371968) (lf 1237127) (lf 1237127)) (lf 2023591) (lf 128108608643271) (lf 3309885)) (node (node (lf 12147957893) (lf 1044942877702815812) (lf 12147957893) (lf 12147957893)) (lf 8523341871) (lf 1957999) (lf 109964250284060)) (node (node (lf 999903581552459926) (lf 1071977666989375500) (lf 999903581552459926) (lf 999903581552459926)) (lf 1679555) (lf 16443547829) (lf 1144039662764933220)) (node (node (lf 7449600047) (lf 2097374) (lf 7449600047) (lf 7449600047)) (lf 16846135515) (lf 141304358887615) (lf 783720903631814684))) (node (node (node (lf 110512261177481) (lf 1035953272043389028) (lf 110512261177481) (lf 110512261177481)) (lf 16711622809) (lf 132506789404901) (lf 3457381)) (node (node (lf 10671546515) (lf 15838576691) (lf 10671546515) (lf 10671546515)) (lf 106115557171377) (lf 132507192107241) (lf 1135014319756378152)) (node (node (lf 11745435815) (lf 17181130778) (lf 11745435815) (lf 11745435815)) (lf 7449731143) (lf 1153058410315186360) (lf 810740301567524904)) (node (lf 132503030849709) (lf 9298154428528259072156) (lf 1157564759124410608) (lf 1117002669220626460)))) (node (node (node (node (lf 1335431) (lf 7084360464600666636328) (lf 1335431) (lf 1335431)) (lf 434227) (lf 1876069) (lf 3260685)) (node (node (lf 11745353873) (lf 1071955127001006092) (lf 11745353873) (lf 11745353873)) (lf 68723839311901) (lf 1925227) (lf 3187075)) (node (node (lf 837756402579759250) (lf 108860778528776) (lf 837756402579759250) (lf 837756402579759250)) (lf 7822338331541218279556) (lf 2007251) (lf 1144021519816441908)) (node (node (lf 101716705222793) (lf 127555966140476) (lf 101716705222793) (lf 101716705222793)) (lf 14295916741) (lf 141304224768237) (lf 954868683783176256))) (node (node (node (lf 13221601413) (lf 1135017068535447592) (lf 13221601413) (lf 13221601413)) (lf 1515699) (lf 134706081079493) (lf 3178801)) (node (node (lf 1237139) (lf 12617932860) (lf 1237139) (lf 1237139)) (lf 103915996946589) (lf 139104396091627) (lf 16107724944)) (node (node (lf 14832345229) (lf 107761535320076) (lf 14832345229) (lf 14832345229)) (lf 128106595147913) (lf 8389566565) (lf 139651400097918)) (node (node (lf 130304007577741) (lf 129755660517446) (lf 130304007577741) (lf 130304007577741)) (lf 5839167513) (lf 9445872513900345131228) (lf 1080990364607496216))) (node (node (node (lf 13356032135) (lf 16107765932) (lf 13356032135) (lf 13356032135)) (lf 8120639541) (lf 131407143526599) (lf 3547567)) (node (node (lf 14295670941) (lf 13289021510) (lf 14295670941) (lf 14295670941)) (lf 17114341567) (lf 132507192090799) (lf 131954482839580)) (node (node (lf 532509) (lf 96767358402586) (lf 532509) (lf 532509)) (lf 1794255) (lf 974951) (lf 136355549569144)) (node (node (lf 16040468655) (lf 130857722298476) (lf 16040468655) (lf 16040468655)) (lf 14967070875) (lf 9445881521099734106334) (lf 109962706780188))) (node (node (node (lf 7379454317793297612932) (lf 136355549610104) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8254873627) (lf 132506789404841) (lf 3309929)) (node (node (lf 14429642887) (lf 15973376110) (lf 14429642887) (lf 14429642887)) (lf 1153027620231151800) (lf 132507192074417) (lf 107214867365946)) (node (node (lf 15503515811) (lf 140752253567002) (lf 15503515811) (lf 15503515811)) (lf 16040845519) (lf 8523833403) (lf 1026913083681701928)) (node (lf 132503030849681) (lf 140202699612319) (lf 1157564758855909568) (lf 1117024659453181980)))) (node (node (node (node (lf 1597603) (lf 7084387486198430908456) (lf 1597603) (lf 1597603)) (lf 1532083) (lf 7315726437) (lf 3162395)) (node (node (lf 95668115996806) (lf 12013748250) (lf 95668115996806) (lf 95668115996806)) (lf 11658900734477227950108) (lf 909419) (lf 3416479)) (node (node (lf 1286173) (lf 129751499767816) (lf 1286173) (lf 1286173)) (lf 1630279) (lf 2023603) (lf 109964250579008)) (node (node (lf 828759099802173576) (lf 108864805060676) (lf 828759099802173576) (lf 828759099802173576)) (lf 16443416773) (lf 139105067180221) (lf 1117018061578109028))) (node (node (node (lf 2617319431) (lf 109962841129006) (lf 2617319431) (lf 2617319431)) (lf 2023609) (lf 1099008066820260036) (lf 3375413)) (node (node (lf 10537345171) (lf 1112497972765573188) (lf 10537345171) (lf 10537345171)) (lf 9298023808194401697964) (lf 139104396091565) (lf 954870333587488792)) (node (node (lf 1302559) (lf 14765096972) (lf 1302559) (lf 1302559)) (lf 1044945627757707400) (lf 16980582645) (lf 1117009268907638868)) (node (node (lf 129754184654988) (lf 1818844) (lf 129754184654988) (lf 129754184654988)) (lf 991317) (lf 9335178535360133824700) (lf 6862945485923151052828))) (node (node (node (lf 9740061028098481635332) (lf 1117010366875762774) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12953526453) (lf 9076843046387410583718) (lf 3293509)) (node (node (lf 954862087250788484) (lf 1802291) (lf 954862087250788484) (lf 954862087250788484)) (lf 12819226783) (lf 131407411994799) (lf 107213927809064)) (node (node (lf 124256760676515) (lf 107762474844186) (lf 124256760676515) (lf 124256760676515)) (lf 1925339) (lf 2023639) (lf 756688309945958424)) (node (node (lf 1450033) (lf 1153051262549065832) (lf 1450033) (lf 1450033)) (lf 139103053766869) (lf 141304359002305) (lf 1116987276057837596))) (node (node (node (lf 147336437276676) (lf 1044933528968298504) (lf 147336437276676) (lf 147336437276676)) (lf 9224227824150620029082) (lf 132506789388457) (lf 3342701)) (node (node (lf 3825410057) (lf 16577708252) (lf 3825410057) (lf 3825410057)) (lf 565315) (lf 141303419347121) (lf 126456924831846)) (node (node (lf 8486285992611741450374) (lf 8781532981377116962864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6107586579) (lf 16980599003) (lf 1134999474738790440)) (node (lf 106114751766673) (lf 1144036915530088606) (lf 3252619) (lf 810742502201393192))))) (node (node (node (node (node (lf 155655) (lf 131952939434024) (lf 155655) (lf 155655)) (lf 132504104607889) (lf 15504023779) (lf 3227913)) (node (node (lf 774704907479523460) (lf 1112496869495832588) (lf 774704907479523460) (lf 774704907479523460)) (lf 35738222026781) (lf 132506789159081) (lf 3539315)) (node (node (lf 50031738707987) (lf 76974940848136) (lf 50031738707987) (lf 50031738707987)) (lf 1859779) (lf 1153054011597586608) (lf 1035935128356700206)) (node (node (lf 7046832169) (lf 129754184122416) (lf 7046832169) (lf 7046832169)) (lf 14698569875) (lf 16846250171) (lf 16107536528))) (node (node (node (lf 106501) (lf 7822284270745919422504) (lf 106501) (lf 106501)) (lf 12685090997) (lf 107598678076773038304280644) (lf 3309861)) (node (node (lf 9731940489) (lf 882803945067020336) (lf 9731940489) (lf 9731940489)) (lf 139100906021045) (lf 16040943843) (lf 107212585435160)) (node (node (lf 10537361549) (lf 1153049057083326472) (lf 10537361549) (lf 10537361549)) (lf 8486466157489772093634) (lf 1859763) (lf 1144021520621748288)) (node (node (lf 1044936280432255112) (lf 130855037943876) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 122609976533143) (lf 141304224653533) (lf 1116987275789402136))) (node (node (node (lf 10134560903) (lf 864793394579767354) (lf 10134560903) (lf 10134560903)) (lf 1564823) (lf 61029808136231) (lf 3522871)) (node (node (lf 10537345157) (lf 135804451586116) (lf 10537345157) (lf 10537345157)) (lf 4362592303) (lf 9298240007368015970476) (lf 1144021517937393688)) (node (node (lf 14966579355) (lf 17181016076) (lf 14966579355) (lf 14966579355)) (lf 876635) (lf 16980549845) (lf 131956697751652)) (node (node (lf 3288719399) (lf 15571075176) (lf 3288719399) (lf 3288719399)) (lf 6107586587) (lf 141304358985967) (lf 1080956280014962716))) (node (node (node (lf 110512261111941) (lf 1080980471687053376) (lf 110512261111941) (lf 110512261111941)) (lf 16711688377) (lf 66527500754985) (lf 3162443)) (node (node (lf 10671562903) (lf 2023646) (lf 10671562903) (lf 10671562903)) (lf 11806208975238779568176) (lf 9372026984762365821102) (lf 1035935127954047016)) (node (node (lf 1368103) (lf 127553684439066) (lf 1368103) (lf 1368103)) (lf 15906611405) (lf 9445854497302812360888) (lf 1026906486611935260)) (node (lf 167130062790696) (lf 995415378645057692) (lf 141304224751809) (lf 900822190524940316)))) (node (node (node (node (lf 1335429) (lf 8486285992607378423848) (lf 1335429) (lf 1335429)) (lf 8855301943827497320592) (lf 15504007331) (lf 3178765)) (node (node (lf 918828892453707908) (lf 16577036300) (lf 918828892453707908) (lf 918828892453707908)) (lf 68723570860061) (lf 9150634525732254580904) (lf 3424633)) (node (node (lf 10404369013426366930962) (lf 103363220307976) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 117111747322053) (lf 2023669) (lf 1035935128759353396)) (node (node (lf 97318121824393) (lf 108864268189756) (lf 97318121824393) (lf 97318121824393)) (lf 7852433477) (lf 1711436586065756268) (lf 864786795630952494))) (node (node (node (lf 1122437) (lf 1035937876733116456) (lf 1122437) (lf 1122437)) (lf 417831) (lf 134706081112293) (lf 3244331)) (node (node (lf 96766755176584) (lf 16577331248) (lf 96766755176584) (lf 96766755176584)) (lf 139101174472885) (lf 200118431989860) (lf 13423370384)) (node (node (lf 121506572230797) (lf 96766418878476) (lf 121506572230797) (lf 121506572230797)) (lf 8486466157489704943750) (lf 8389599349) (lf 16107765955)) (node (node (lf 19999309882) (lf 14765572166) (lf 19999309882) (lf 19999309882)) (lf 1108007568553853078) (lf 139104664527037) (lf 7896161310237346398232))) (node (node (node (lf 1368199) (lf 117661167353942) (lf 1368199) (lf 1368199)) (lf 2023575) (lf 131407277777095) (lf 3350935)) (node (node (lf 14295441541) (lf 1112516664463523908) (lf 14295441541) (lf 14295441541)) (lf 12953575611) (lf 69826438291503) (lf 954870333855924252)) (node (node (lf 253981) (lf 1071978766501003276) (lf 253981) (lf 253981)) (lf 1794253) (lf 16443416757) (lf 131956831969382)) (node (node (lf 11142328850567662002214) (lf 129757942218856) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 14832853147) (lf 141304358756543) (lf 810742501396086812))) (node (node (node (lf 6198790635083801870468) (lf 131956697792612) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1531963) (lf 128108608659657) (lf 3359079)) (node (node (lf 14429642899) (lf 15839158380) (lf 14429642899) (lf 14429642899)) (lf 141300197728433) (lf 141303419363565) (lf 1144021519011135528)) (node (node (lf 11342766215) (lf 1044956070164627482) (lf 11342766215) (lf 11342766215)) (lf 14966972615) (lf 2056315) (lf 837761899331797032)) (node (lf 132503030849705) (lf 1135028616360984732) (lf 9482770506747171700928) (lf 8486529180390187106332)))) (node (node (node (node (lf 1597575) (lf 9150395800859894513704) (lf 1597575) (lf 1597575)) (lf 483379) (lf 57731139264581) (lf 3293453)) (node (node (lf 13892837521) (lf 1112519959240359948) (lf 13892837521) (lf 13892837521)) (lf 68723570810909) (lf 7449976939) (lf 3219847)) (node (node (lf 981871590655615122) (lf 14765064200) (lf 981871590655615122) (lf 981871590655615122)) (lf 8412634141899923931268) (lf 2007219) (lf 1035935129162006586)) (node (node (lf 128105521225897) (lf 129754989428796) (lf 128105521225897) (lf 128105521225897)) (lf 134705007206597) (lf 141304224768221) (lf 963875883037933632))) (node (node (node (lf 1613957) (lf 9298275998224501112872) (lf 1613957) (lf 1613957)) (lf 1564857) (lf 1099008067021611234) (lf 3211569)) (node (node (lf 1269907) (lf 12617441340) (lf 1269907) (lf 1269907)) (lf 139100905971885) (lf 139104127639781) (lf 136352529252472)) (node (node (lf 14832607389) (lf 990899679556829196) (lf 14832607389) (lf 14832607389)) (lf 128106595131529) (lf 8389566549) (lf 963886881576763476)) (node (node (lf 130304812884109) (lf 130855172161606) (lf 130304812884109) (lf 130304812884109)) (lf 991319) (lf 9445872513900345131196) (lf 1144046256949018648))) (node (node (node (lf 1122313) (lf 136352865026168) (lf 1122313) (lf 1122313)) (lf 4362543145) (lf 131407143297191) (lf 3178821)) (node (node (lf 810733705035399300) (lf 16577511494) (lf 810733705035399300) (lf 810733705035399300)) (lf 12819325103) (lf 140203907735783) (lf 1116999920441557020)) (node (node (lf 532505) (lf 990888685379911706) (lf 532505) (lf 532505)) (lf 1925327) (lf 2040055) (lf 138554572824700)) (node (node (lf 16040452263) (lf 17181802604) (lf 16040452263) (lf 16040452263)) (lf 14698569883) (lf 9445881521099734106302) (lf 954857689472204828))) (node (node (node (lf 7379454317793767399558) (lf 9150548947436481200212) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 138001394393243) (lf 128108608430249) (lf 3178861)) (node (node (lf 7895918115861830975622) (lf 16577839214) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1153027620231151792) (lf 141303419363505) (lf 107215270019136)) (node (node (lf 11745419399) (lf 103365904662576) (lf 11745419399) (lf 11745419399)) (lf 1827023) (lf 8255135803) (lf 1035920282936459304)) (node (lf 106114751766697) (lf 140202699579551) (lf 1157563659344281792) (lf 6641584558137745408030)))) (node (node (node (node (lf 873787397950718084) (lf 900822191330246696) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466531) (lf 7047258181) (lf 3277089)) (node (node (lf 113260302041222) (lf 16577151002) (lf 113260302041222) (lf 113260302041222)) (lf 11658900736126696718364) (lf 876643) (lf 3359103)) (node (node (lf 1946378253) (lf 130851011411976) (lf 1946378253) (lf 1946378253)) (lf 12027664488512300269574) (lf 2056419) (lf 1026927930309902400)) (node (node (lf 1044936280432255142) (lf 14765555780) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 1098999269653364932) (lf 139105067049149) (lf 774704908015468568))) (node (node (node (lf 4764803079) (lf 837768498280611892) (lf 4764803079) (lf 4764803079)) (lf 1564851) (lf 1099008067021611204) (lf 3391797)) (node (node (lf 12147957907) (lf 13153894451) (lf 12147957907) (lf 12147957907)) (lf 9298023808194401697948) (lf 139104127590573) (lf 963877532842246168)) (node (node (lf 2080595991) (lf 14899314700) (lf 2080595991) (lf 2080595991)) (lf 1044945627757707400) (lf 16712114405) (lf 1026938375871692886)) (node (node (lf 1062952877965025420) (lf 15571058792) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 696345) (lf 9445872510601273245884) (lf 7084306414808068325404))) (node (node (node (lf 1188972293469052934) (lf 1035953270164340836) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 12416622745) (lf 9076870067985174806694) (lf 3342661)) (node (node (lf 954862087519223940) (lf 1802419) (lf 954862087519223940) (lf 954862087519223940)) (lf 17114325167) (lf 140203773452463) (lf 878297596123529256)) (node (node (lf 6778429481) (lf 990899680496353306) (lf 6778429481) (lf 6778429481)) (lf 1053962173398220994) (lf 13872496543863466164280) (lf 94568201715736)) (node (node (lf 35737416622121) (lf 1153052362060709992) (lf 35737416622121) (lf 35737416622121)) (lf 139103053766813) (lf 141304358969585) (lf 1135001674567352348))) (node (node (node (lf 17985282052) (lf 1112516660436992008) (lf 17985282052) (lf 17985282052)) (lf 1126003273486450842) (lf 136904835899593) (lf 3211631)) (node (node (lf 204809) (lf 135805257089128) (lf 204809) (lf 204809)) (lf 581699) (lf 141303419314353) (lf 16107724972)) (node (node (lf 1384489) (lf 108863462883376) (lf 1384489) (lf 1384489)) (lf 14430150867) (lf 16980598971) (lf 102266125287482)) (node (lf 132504104607917) (lf 1144036915530023070) (lf 3318163) (lf 837764099965665320))))) (node (node (node (node (node (lf 1161964988953313284) (lf 1116987276863143976) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 7084346957107568115856) (lf 15772459235) (lf 3260681)) (node (node (lf 918820095555379332) (lf 9395658764) (lf 918820095555379332) (lf 918820095555379332)) (lf 68723839311931) (lf 136904835670185) (lf 3252619)) (node (node (lf 10404224882845128286226) (lf 1152998479547695112) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1613893) (lf 958515) (lf 131954482987054)) (node (node (lf 3825541129) (lf 17181311024) (lf 3825541129) (lf 3825541129)) (lf 8043744303020015894674) (lf 16846119099) (lf 136350985748600))) (node (node (node (lf 4630618117) (lf 9150449844055423057960) (lf 4630618117) (lf 4630618117)) (lf 16443220149) (lf 130307766132963) (lf 3326245)) (node (node (lf 11879456909) (lf 11811577904) (lf 11879456909) (lf 11879456909)) (lf 103916399599773) (lf 16846282987) (lf 107213659177000)) (node (node (lf 12684861595) (lf 1153051256106614792) (lf 12684861595) (lf 12684861595)) (lf 7896134315035445444742) (lf 1728691) (lf 116561655914580)) (node (node (lf 19998916654) (lf 17181474884) (lf 19998916654) (lf 19998916654)) (lf 1108007568553951430) (lf 141304224653501) (lf 1080959578281459736))) (node (node (node (lf 11208302727) (lf 1135009372222488634) (lf 11208302727) (lf 11208302727)) (lf 2023615) (lf 108203214782563847118798886) (lf 3195197)) (node (node (lf 12147990681) (lf 122058945486916) (lf 12147990681) (lf 12147990681)) (lf 8523358271) (lf 9298226494919463764140) (lf 107213927710748)) (node (node (lf 14966579351) (lf 1044956069225103372) (lf 14966579351) (lf 14966579351)) (lf 1486246157188972610) (lf 16980549813) (lf 1117018065000661092)) (node (node (lf 7449485359) (lf 15839510636) (lf 7449485359) (lf 7449485359)) (lf 14967087323) (lf 141304358985951) (lf 9150341751067296202780))) (node (node (node (lf 92919001391241) (lf 8486466149786613104704) (lf 92919001391241) (lf 92919001391241)) (lf 12416524441) (lf 66527500738601) (lf 3293515)) (node (node (lf 10268893319) (lf 15570722920) (lf 10268893319) (lf 10268893319)) (lf 141300197744829) (lf 9372026984762097385646) (lf 131954482937896)) (node (node (lf 6912548903) (lf 129752707727386) (lf 6912548903) (lf 6912548903)) (lf 14832738445) (lf 1153058410315284664) (lf 1116978479159509020)) (node (lf 97318524526761) (lf 1135028616763703452) (lf 141304224686273) (lf 1080966175619760156)))) (node (node (node (node (lf 1597573) (lf 9150368779262130241576) (lf 1597573) (lf 1597573)) (lf 8855301943827497287824) (lf 15772442787) (lf 3195149)) (node (node (lf 10671497351) (lf 120958292688908) (lf 10671497351) (lf 10671497351)) (lf 35738221977629) (lf 9150666052579047833768) (lf 3449251)) (node (node (lf 87421711769747) (lf 107761266884616) (lf 87421711769747) (lf 87421711769747)) (lf 125907840344261) (lf 2056437) (lf 131954483036212)) (node (node (lf 128104984289447) (lf 14765490236) (lf 128104984289447) (lf 128104984289447)) (lf 121510330785989) (lf 14020088513050675347516) (lf 864793392700719162))) (node (node (node (lf 13221568645) (lf 131954818482216) (lf 13221568645) (lf 13221568645)) (lf 516135) (lf 130307766132933) (lf 3309867)) (node (node (lf 1204243) (lf 882808893070671932) (lf 1204243) (lf 1204243)) (lf 106115557073053) (lf 200119438647402) (lf 116561319952468)) (node (node (lf 121508719730843) (lf 990888684440387596) (lf 121508719730843) (lf 121508719730843)) (lf 128106595147973) (lf 8121131109) (lf 136352865214584)) (node (node (lf 103915728511117) (lf 14899789894) (lf 103915728511117) (lf 103915728511117)) (lf 712789) (lf 139104664395965) (lf 9150539907251877609496))) (node (node (node (lf 1630343) (lf 125357748748388) (lf 1630343) (lf 1630343)) (lf 9076653869361316282518) (lf 131407277777063) (lf 3375425)) (node (node (lf 14295670937) (lf 1071964475467087940) (lf 14295670937) (lf 14295670937)) (lf 12953575599) (lf 13503516619794991923246) (lf 963877533110681628)) (node (node (lf 4362330137) (lf 8781713105571002810380) (lf 4362330137) (lf 4362330137)) (lf 1925325) (lf 991351) (lf 1117019164512288870)) (node (node (lf 11879702695) (lf 130857453863016) (lf 11879702695) (lf 11879702695)) (lf 14967070931) (lf 140204578824415) (lf 837764099160358940))) (node (node (node (lf 7379382255801213173892) (lf 1117018065336205412) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094124059) (lf 128108608659625) (lf 3408231)) (node (node (lf 10671546503) (lf 15838666860) (lf 10671546503) (lf 10671546503)) (lf 141300197695665) (lf 132507192107185) (lf 107214062059566)) (node (node (lf 15503532199) (lf 1062970468674142234) (lf 15503532199) (lf 15503532199)) (lf 16040714439) (lf 8523849851) (lf 864783497096069160)) (node (lf 106114751783057) (lf 140202699612375) (lf 1157564759124410560) (lf 9150611967044938924060)))) (node (node (node (node (lf 1335443) (lf 9297969753449839362088) (lf 1335443) (lf 1335443)) (lf 417811) (lf 6778806341) (lf 3326221)) (node (node (lf 11745353863) (lf 1112496870435356698) (lf 11745353863) (lf 11745353863)) (lf 11658630518499585720348) (lf 7315742819) (lf 3375485)) (node (node (lf 981886983818403986) (lf 14899281928) (lf 981886983818403986) (lf 981886983818403986)) (lf 8412670170696942895236) (lf 2056439) (lf 131954483085370)) (node (node (lf 128104984289417) (lf 130854501072956) (lf 128104984289417) (lf 128104984289417)) (lf 14832804037) (lf 141304224768189) (lf 1116998270368809024))) (node (node (node (lf 1105927) (lf 9372062974519473537064) (lf 1105927) (lf 1105927)) (lf 1515687) (lf 1062977070778040516) (lf 3244337)) (node (node (lf 1728659) (lf 16577429564) (lf 1728659) (lf 1728659)) (lf 139100905906333) (lf 139104127639725) (lf 107213927677976)) (node (node (lf 121508719730829) (lf 1153029266142167052) (lf 121508719730829) (lf 121508719730829)) (lf 127556839325892) (lf 8389566517) (lf 1026937276360065108)) (node (node (lf 103365905588364) (lf 17181491270) (lf 103365905588364) (lf 103365905588364)) (lf 712729) (lf 9445872513900345000124) (lf 774711505353768988))) (node (node (node (lf 1188963496369373188) (lf 963886880033259604) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 8120705081) (lf 9076870068535266394310) (lf 3195205)) (node (node (lf 954848893111255172) (lf 140750777376838) (lf 954848893111255172) (lf 954848893111255172)) (lf 12819325087) (lf 132507192058031) (lf 1144021518205829148)) (node (node (lf 1297071879068287000) (lf 103364428267546) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 1794243) (lf 2089207) (lf 139654084452478)) (node (node (lf 16040583343) (lf 17181818990) (lf 16040583343) (lf 16040583343)) (lf 16846119067) (lf 9445881521099733975230) (lf 1026915283510263836))) (node (node (node (lf 7379454317793767399556) (lf 12013600776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 855787295844221082) (lf 136905372803301) (lf 3244397)) (node (node (lf 1253401) (lf 2097331) (lf 1253401) (lf 1253401)) (lf 1153027620231119024) (lf 141303419347177) (lf 13423370412)) (node (node (lf 15503581351) (lf 107763951239216) (lf 15503581351) (lf 15503581351)) (lf 1958095) (lf 17114833147) (lf 131952670801960)) (node (lf 97318390276241) (lf 1144036915530088654) (lf 3162371) (lf 9150341752166807830558)))) (node (node (node (node (lf 872488965) (lf 8412553059507934543912) (lf 872488965) (lf 872488965)) (lf 1466515) (lf 7852630117) (lf 3178789)) (node (node (lf 113261375783046) (lf 135804451242010) (lf 113261375783046) (lf 113261375783046)) (lf 106115557187765) (lf 16040960235) (lf 3383707)) (node (node (lf 4093878299) (lf 17180983304) (lf 4093878299) (lf 4093878299)) (lf 12027736546106338197510) (lf 2056403) (lf 1035935129564659776)) (node (node (lf 1044931881915957384) (lf 14899773508) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1761367) (lf 141304224719085) (lf 1080956279746527256))) (node (node (node (lf 4764917767) (lf 864790096044884020) (lf 4764917767) (lf 4764917767)) (lf 1466535) (lf 1892455) (lf 3359031)) (node (node (lf 14295441555) (lf 13154803780) (lf 14295441555) (lf 14295441555)) (lf 9298023808194401632412) (lf 9298240007368016167116) (lf 1035935126880305176)) (node (node (lf 4228112411) (lf 127552744914956) (lf 4228112411) (lf 4228112411)) (lf 127556839325832) (lf 16712114389) (lf 131955758227542)) (node (node (lf 129754989961356) (lf 15839494252) (lf 129754989961356) (lf 129754989961356)) (lf 8120868889) (lf 2089087) (lf 900812294920142876))) (node (node (node (lf 1188972293469052932) (lf 1117018063457157220) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 16711622837) (lf 1908841) (lf 3162439)) (node (node (lf 954862087519273092) (lf 1802359) (lf 954862087519273092) (lf 954862087519273092)) (lf 17114325151) (lf 9372026984762366017742) (lf 878307491728326696)) (node (node (lf 160532187643908) (lf 108861986488346) (lf 160532187643908) (lf 160532187643908)) (lf 14832738501) (lf 141303956283625) (lf 756690508969213980)) (node (lf 1369129474381430824) (lf 139103053717661) (lf 141304358969537) (lf 1144008873822109724))) (node (node (node (lf 17985404941) (lf 140749501956104) (lf 17985404941) (lf 17985404941)) (lf 1126004372998078618) (lf 136904835899561) (lf 3285391)) (node (node (lf 10268893321) (lf 135805525524588) (lf 10268893321) (lf 10268893321)) (lf 1614019) (lf 1153054011731837160) (lf 136352529481848)) (node (node (lf 3288670247) (lf 14765391920) (lf 3288670247) (lf 3288670247)) (lf 14698586323) (lf 17114816747) (lf 13423181968)) (node (lf 132503030833297) (lf 1144036915261587614) (lf 3383707) (lf 864785697729937448))))) (node (node (node (node (node (lf 1106053) (lf 6641611585233067819048) (lf 1106053) (lf 1106053)) (lf 8855301943827497320616) (lf 15369789603) (lf 3293449)) (node (node (lf 918828891648401540) (lf 12013633548) (lf 918828891648401540) (lf 918828891648401540)) (lf 33539064504349) (lf 9150666052579048063144) (lf 3375481)) (node (node (lf 10404368998033204142098) (lf 84671522357256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1459212463387459588) (lf 1007667) (lf 109964250480692)) (node (node (lf 7046766601) (lf 1044956071641022512) (lf 7046766601) (lf 7046766601)) (lf 1744981) (lf 9372081034554964132026) (lf 138550009004156))) (node (node (node (lf 565253) (lf 9298023796645367906344) (lf 565253) (lf 565253)) (lf 1098981675520925874) (lf 128108474425541) (lf 3162411)) (node (node (lf 11879456905) (lf 12013928496) (lf 11879456905) (lf 11879456905)) (lf 106115557138605) (lf 1126030764565946594) (lf 13087637648)) (node (node (lf 14832345243) (lf 84671790792716) (lf 14832345243) (lf 14832345243)) (lf 8486430125394151096454) (lf 9224480056518695862450) (lf 117661167542358)) (node (node (lf 19999309870) (lf 1044956072983199812) (lf 19999309870) (lf 19999309870)) (lf 1108007568553951382) (lf 141304224522429) (lf 6862999526919656341528))) (node (node (node (lf 13355786375) (lf 109964049088576) (lf 13355786375) (lf 13355786375)) (lf 1368215) (lf 131407277777123) (lf 3277117)) (node (node (lf 14295474329) (lf 135804585803844) (lf 14295474329) (lf 14295474329)) (lf 8523341883) (lf 9298240007367613317292) (lf 878307490923020316)) (node (node (lf 14966841503) (lf 1062970467734618124) (lf 14966841503) (lf 14966841503)) (lf 1695949) (lf 16443547861) (lf 1135032463510175844)) (node (node (lf 7449468967) (lf 15973728366) (lf 7449468967) (lf 7449468967)) (lf 14832853203) (lf 141304358887647) (lf 9297915703657241051164))) (node (node (node (lf 110511187435657) (lf 1117024661869101120) (lf 110511187435657) (lf 110511187435657)) (lf 16711622825) (lf 1621353597059760168) (lf 3318163)) (node (node (lf 14429659287) (lf 16577790056) (lf 14429659287) (lf 14429659287)) (lf 141300197744817) (lf 9372022478413690945710) (lf 1116999921246863400)) (node (node (lf 6912598055) (lf 130852219371546) (lf 6912598055) (lf 6912598055)) (lf 15906480269) (lf 1121531563521933496) (lf 94569275457576)) (node (lf 97318524526737) (lf 1135028616763637916) (lf 141303956250817) (lf 1026930676673052700)))) (node (node (node (node (lf 1204359) (lf 6862999535715749363752) (lf 1204359) (lf 1204359)) (lf 8855301943827363070096) (lf 8634112179769926238370) (lf 3244301)) (node (node (lf 11745239175) (lf 135804451127308) (lf 11745239175) (lf 11745239175)) (lf 68723839311925) (lf 9150666052578913616040) (lf 3473785)) (node (node (lf 120407194837147) (lf 1153029265873731592) (lf 120407194837147) (lf 120407194837147)) (lf 125908377215173) (lf 2007267) (lf 1116999922052169780)) (node (node (lf 128104447402121) (lf 14899707964) (lf 128104447402121) (lf 128104447402121)) (lf 14832804051) (lf 1711436586065756220) (lf 109964048859200))) (node (node (node (lf 1155205) (lf 1117002670025932840) (lf 1155205) (lf 1155205)) (lf 93696104730989123072213014) (lf 134705812644037) (lf 3408175)) (node (node (lf 10109185075051814371347) (lf 12616958003) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 139101174472861) (lf 1639378441399517284) (lf 117660831580246)) (node (node (lf 12684861581) (lf 103363488743436) (lf 12684861581) (lf 12684861581)) (lf 110514274869385) (lf 8121131061) (lf 138551888470140)) (node (node (lf 130304812916909) (lf 127556637229126) (lf 130304812916909) (lf 130304812916909)) (lf 8120885333) (lf 139104127525053) (lf 9150548914451132366872))) (node (node (node (lf 13355901063) (lf 126457260376166) (lf 13355901063) (lf 13355901063)) (lf 1515577) (lf 128108608413863) (lf 3440961)) (node (node (lf 12147990661) (lf 1112519962998456388) (lf 12147990661) (lf 12147990661)) (lf 12953575583) (lf 13503584176538449985582) (lf 1035935127148740636)) (node (node (lf 4362313753) (lf 1153051256375050252) (lf 4362313753) (lf 4362313753)) (lf 1695939) (lf 1040503) (lf 1135033563021803622)) (node (node (lf 12819243183) (lf 17181769832) (lf 12819243183) (lf 12819243183)) (lf 16846151899) (lf 140203773386943) (lf 864785696924631068))) (node (node (node (lf 7379454313395251101828) (lf 1117019164847833190) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228341787) (lf 132506789404873) (lf 3457383)) (node (node (lf 14429708439) (lf 16577822828) (lf 14429708439) (lf 14429708439)) (lf 869299194305118384) (lf 141303419363561) (lf 107214464712756)) (node (node (lf 11745419427) (lf 1071977667928899610) (lf 11745419427) (lf 11745419427)) (lf 1695943) (lf 8389615675) (lf 109962438246440)) (node (lf 132504104607919) (lf 122610245099679) (lf 1157564759124345024) (lf 9150620974244193681436)))) (node (node (node (node (lf 1597587) (lf 9371756729744811786280) (lf 1597587) (lf 1597587)) (lf 1482931) (lf 59930430971973) (lf 3391763)) (node (node (lf 13892968607) (lf 10335182874) (lf 13892968607) (lf 13892968607)) (lf 11658900736126696767516) (lf 893035) (lf 3391869)) (node (node (lf 981886983952621714) (lf 127552476479496) (lf 981886983952621714) (lf 981886983952621714)) (lf 8412670172895966150788) (lf 2023651) (lf 1116999922454822970)) (node (node (lf 128105521160329) (lf 17181409340) (lf 128105521160329) (lf 128105521160329)) (lf 16443482325) (lf 139105067180253) (lf 1035953268285292644))) (node (node (node (lf 1543577607) (lf 864786797510000686) (lf 1543577607) (lf 1543577607)) (lf 1515671) (lf 1099005867797004484) (lf 3309873)) (node (node (lf 14161207443) (lf 891820490371940420) (lf 14161207443) (lf 14161207443)) (lf 7084401006900703232156) (lf 132507057823917) (lf 109964250251288)) (node (node (lf 990895282651873420) (lf 108861046964236) (lf 990895282651873420) (lf 990895282651873420)) (lf 110514207752328) (lf 7852564565) (lf 131955624009812)) (node (node (lf 129754989985965) (lf 140752253927494) (lf 129754989985965) (lf 129754989985965)) (lf 8120885273) (lf 9445872513899808129212) (lf 6641584557038233780252))) (node (node (node (lf 1188972292462395396) (lf 1117009267364134996) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 8120639529) (lf 9076870068535266394278) (lf 3227973)) (node (node (lf 954862087519273106) (lf 140754065866822) (lf 954862087519273106) (lf 954862087519273106)) (lf 17114325179) (lf 140203907735727) (lf 1035935127282958366)) (node (node (lf 15235080355) (lf 990895282449776666) (lf 15235080355) (lf 15235080355)) (lf 1925315) (lf 2023655) (lf 1135043458626453624)) (node (node (lf 1071961176731410598) (lf 1062977070173093992) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 9224371956933029675162) (lf 141304359002361) (lf 131952939335708))) (node (node (node (lf 1155085) (lf 16577003528) (lf 1155085) (lf 1155085)) (lf 1126004373065261234) (lf 132506789388489) (lf 3309933)) (node (node (lf 204823) (lf 2097399) (lf 204823) (lf 204823)) (lf 1153027620096901296) (lf 132507057856689) (lf 125357413204068)) (node (node (lf 15503515783) (lf 8560172052492199690288) (lf 15503515783) (lf 15503515783)) (lf 6107603027) (lf 16980599019) (lf 1116985076229275688)) (node (lf 132503030833321) (lf 1004422578034032798) (lf 3227907) (lf 783720904437121064)))) (node (node (node (node (lf 73733) (lf 9150422822457658785832) (lf 73733) (lf 73733)) (lf 1482805) (lf 7315693637) (lf 3195173)) (node (node (lf 113261375897744) (lf 1044919782925033498) (lf 113261375897744) (lf 113261375897744)) (lf 106115557187741) (lf 15906726115) (lf 3408255)) (node (node (lf 33537051025421) (lf 1044956068956667912) (lf 33537051025421) (lf 33537051025421)) (lf 127008023060679) (lf 2056371) (lf 131954483134528)) (node (node (lf 1044936279962468488) (lf 127556503011396) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 122609976631495) (lf 141304224719069) (lf 954857689203769368))) (node (node (node (lf 4765048839) (lf 109963243782196) (lf 4765048839) (lf 4765048839)) (lf 1466519) (lf 61029942616135) (lf 3408183)) (node (node (lf 12147990675) (lf 16577495108) (lf 12147990675) (lf 12147990675)) (lf 9298010295745849426076) (lf 9298240007368016167084) (lf 131954482806808)) (node (node (lf 10671579287) (lf 129751768203276) (lf 10671579287) (lf 10671579287)) (lf 127556839309448) (lf 16712114357) (lf 1117010368419266646)) (node (node (lf 1062952877965025420) (lf 15973711982) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 991257) (lf 14093884496544902529086) (lf 8412471988117571960860))) (node (node (node (lf 84122371432583) (lf 139654084264062) (lf 84122371432583) (lf 84122371432583)) (lf 12953526441) (lf 66527500755045) (lf 3227975)) (node (node (lf 5838659603) (lf 2023644) (lf 5838659603) (lf 5838659603)) (lf 1581121) (lf 9372026984762366017710) (lf 963877533915988008)) (node (node (lf 160535408869380) (lf 14765211674) (lf 160535408869380) (lf 160535408869380)) (lf 15906480325) (lf 141303956185273) (lf 94568470151196)) (node (lf 167129056133160) (lf 139103053652125) (lf 141304358904001) (lf 7084333436405832597532))) (node (node (node (lf 147336437276676) (lf 140754065358856) (lf 147336437276676) (lf 147336437276676)) (lf 1548349) (lf 128108474212521) (lf 3482023)) (node (node (lf 12416393353) (lf 140753059078248) (lf 12416393353) (lf 12416393353)) (lf 1630403) (lf 1085498367919587504) (lf 138551552737404)) (node (node (lf 3825606697) (lf 14899609648) (lf 3825606697) (lf 3825606697)) (lf 14698602707) (lf 17114816731) (lf 116559776448596)) (node (lf 106114751733905) (lf 9371950412022486253726) (lf 3178761) (lf 109962706878504))))))
set_option maxRecDepth 524288 in
private def p18799 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x159a2b1c5530ac515862a9856086230bf418844598aae11624f3c55713cd11562ab845493cb155c4f244578aae115a194c2ff06510c9617f8324881f0c0c207431785fa0c5a18ac2fd06290c4e17e831282b3086c0ac49e18ab227821d2c55907490e9e2ac83a6875715641d54a4786ea2be228cc519151911f623e8a4693d70bf44f54b198caa1802306c60d0c0117e617c85f8962f0db41ad4acf87922b3a58ac34706a20f8a589c1cd04992c46213842f0a4d2c3e17e833d062529d617e8a74961b010c586460d8d26183403d4a75867a29d2586c04504992c2e307807e9613008c03c4b07883e125c582c309160719d42554b018052021257fc3b100a9182617e8a7480eb192c304407380e6001c03a4afd80762a2a57dc03b15c51a0611785090d0218fa57cc04b03a6027257bc13f04992b3e1e38526832f065c126465182422b3a321c22f0ca2190a57ac25f05dd116e247848d0806116a579c55d0be52bae1e8814315d5255e08d895695e31804577c6930c192bb6180835a95b3007456c4ae595ca01e24f7c21913dd2bae089800f01352b0e2bf85d48c4f2b0c3134ae9808200ac03545c98b9207542714ae795520f9a572c60d0d261804571c0fb00a924a6090811d12511bb636c86f303b61bb2570c51b094a11642734279843209e256fc1bb0de52b761bd852695b70d94017813115a12b660c48a0e8c5b199c31681aa95af00bc09180b301b52b5608e895e95a709b44834ad1836e022a567c11d124d0a5e08e8296959b0bf41998a74959710442554ab983122a5607d80008c6b050c54a460386ba2ae202ec18900b9078e33986910c4e069a02ec2e101f6078c31a805b8d0a180c000c05d0002016a55cc2fd15720f82564c393071a2ad2563c2fd00660c5a55cc393071a2ae2532c55914c92b162f785e904c60bba561c6910ca52b060b481d684ef086413b4abf8082028c04e4abd814628da55dc0410052028c0374ab9956a0d6a531c55914c52ade5218586956b129425185269567096417745f9804a107c2fc4ab1883e12aa557c1c102720282556c5c709c52aae1ed835a955315ec13b4aa78606149a322c6930c892a9613082ee8cfb28b433946478cfa191a14bc26d052d2a8e08f807c8c3719f430d4aa18c4e1a4431843a98ab20ea254fc09f01422a7602080aa8b430f142d04a9b878a0fea54cc0410146026a54bc0b30b752a560598a9387a2044a548c01d00f52a3e2ac855507fd2a3611e852308ad19c633883089517007402b4a5394a60352544c4f309c516862e383fa8b2b16542d08526950f011c1978326950b060c5194a838302077a540c4ad00f529fe10e821b003512b64fa84ac946300745184a7d88960cb41934a7b80f629e630986670c5a069a518c189146118de333863694ef0d9c0454a7580660d741ca831094e705944ee46778cce19da1fec36101150fe61fe835107f129c61a9835907ed29be07583a68bab15542ea45658aa61592536c6850c0515a62a98263090215a252cc5530ad11a6e52c869a9417154c5054a6b85a2177c17a469d8d3a1a6a534c42300f51956349865494cf0be430ac0250c2a01e2532c0ef14c70dec1d44a6185f201ec30ac30708471854325865a880310042114a5f884a149a4b5c96b0441297616d84e094b712dc0de4221842208822e8c5550aea174252cc69d0d0d1a2e10c858104f9193e327868d0d1509d610c827492d718ec344494592d6046c4a24275859609d2337c67f0cdd295e2a9853f04ba158a31ec40308b118ee34c863a8bfb17f431e822e8cd71a743354a558a3e0932529c2a901b129462ba85b1035e16d2527c2190aaa16042934227842e089a526c7a307721e7a2ddc3cb022516de2dd850d0b6d292e3dd8811050e2062524c55901ce0dec1d34a478aa614ec3d74a458a3610ca521c21904e929062a98a408877150c2dc42698aa609a221ac55702e2102c22b42f7886a143c21d42f385ee08cc1794a4184ce14f42b34a3f846609040cf4a3d8166044a51dc031010928e606382ed805e0212173c2ed05ce0932338c65908ce17ee2fd8670882f28ac20b86758cea195e3428656946f0d940178131010927ae01889ea864f0bfc19341a380620d84043419d833a08d40d147af84ce159a3d6c7ab0f5a0eb43d7426984d2159a3d5c3b307721eaa51ac53b0ac128ce0118a3180f6077c30686930c6528be04d809d00de01b407782d904ca27c2516c6910c4d105e17c841700420c222fcc07b0c1e17e432b83089457105c2554a2985f2107c0138308944f061c0af4a25893a0564511c17102de1382510c5410a4d287e2fd862c943b12741ad4a1b804e0be4184816114331964311c6670c45285e1e685268c531a4c3144a1587a20d6a310c0230c4201ea509c02714230604507c03b00ad283624c81c5034d282e29c85649413009c503c183140b106c0af4a03832a01ba500c06f00da27fe132819a93fb098417a46818d321a024fdc61d0cbb1a4432e49f9892e12aa4fbc6270d22182a30cc6910c3127d633b86670c2518860af860f0a671a1431040c38a66163a05cc0b90186006a4f9c37109c927c62ab816d049927be16b858104f127b61ba80a093d70d8418949e984c204024f3c17508b527960b6845693c702040df49e181ce0e9a4efc193031a09324eec4010889) (ReplayFast.packedGroup 6 0x112c25e832b09c213742bc81d507da26342d185d494332864184498b931e262401082f917ca1a0c017898b00762c1c4c98367010a02944b98181142618042ff85f50c3e1954056815d043e2cc406d4b07931e262401082f9160d2f5e19e89ea931f1a0c1b0898d17ae263a5f2c683026226325bec02716f9286650c815e97c72c4c5f0c14501352f7e0008b2d965a18025eec3cf079a2dca5edc16f02b12dde1998b7697b3171c26e4bd7872a0f1409883e297ab2a6416c8abe97a70dcc0a38a98971304545c481128cff0dbc02383270cfe0c925e8c365025602125e7c2510a992f3612381d68c4f189c1844bcb85aa04522c6c6490b192f260548bc78362021a5e2c3d507a62dca5ddc36105fa02940a183d10136027c1ad800f039e2eec08b4b73885210c42934a73814a29ca4aac17108160562497c41f172522be19786088d0724bc4578b730232046c4aa898d01660f2c2dd811502822ea44c485f913260d8c3414bc18082029c589869117812ea6015839515ce035406d854901fe089a5b9cbc516e626244c6892f00462ea44b980790c1e195c5a089910c26287c0da8a0d132a17e41848993082213a424e836309812dce5e2898d125e2ea44b988af0c122b9c199841116e626425e2c373131d2f0e1268bc181fe2ba25d4c92f004622bc02080a7013a01fc4fb8ba8832f063c0cb4bbf8a8210ca589c09b162602725dcc1d303aa09325d8c38f16d92e360a2814704992c4e16c8b1287030e041d448b3824e02cc08a48af931a24bc4578119023625541e58bb9147922be497890b176226242fc8993171a03ec00e88b1115e22cc45a8a6700f20e2c1c486130c1e287c536865715f62b8c00083091682262c01a8037007206140c08411082a26441b7832712e6112427b8ba915da02842488bb912aa09c40d54bb98286263a5d8c609171b24bc5d882ff06de2e344c485f913260d8c5dc8119023625541e580b3147a05045dec35b022a2eee2c18276977324bc5c689890bf2264c1b18a67070e265c4c78bb78b462ed61e283e0971b2ec44978bb502322e325dac90b125e03ec5d8832d1322061c0008bb38c022bbc5754bb1925e242c00e898b066e2bec3008aef15d6046408d8955079602cc51e8395006604fc06a8baf9706036a1d0c3a107092eb605a839f07092eae1198148975307040e88995174f12640d34ba58092012c1264af986d22be257bc14115ed2e8e0598b8b14792e865b6835a973f03fc5864b9d89c611a42734b9b892e06ac4fb807c95e32bc457d4b7b85fe2dea34cc1270d312e6607e824c972f01441264b9586062bb25c9c49309552e461b185a9072e0fa25c7c02500f2183c32b8b40942b127450a4b8d823625541e580b3170a28f25c5c3e9022a2e2616a8664970f061c5074b85865e00cc1ca80d501b6038c5c1c25b02012e065b780788d270db43494b7f805e022a138c26f04e21a025beca090c4619645a04b7b893a2c5a5bcc5a314152d5e29f8b5696ef0d7c2168a8c96eb034c2a580d496e7060c3104b71804a106c5ad4b6f88460c225b6c4a116d7127c2934b1b81a62c6c06a4b69816a149a5b3cacf0a4e12841ad4b65885a2b9a5b1c41106112d8617e835f06b52d7e29083a696bb18f42704a7d893a0db42748a7c96af09742b24afd816a0e1206ec18116ae2bf206bc0dd0012035a5adca6906112a2e00e818716822c6454544b386be10a4218830f159e0fa4259835a96b30f4c2934aed86c612f42cbc5a90b2e2b3c576852695b32b645abcaf115212d561ba8a98966b00b459a4b5386c62d462d184bc969f008c03f8b4d93ee28325a5c63703bd2d26305807e94bf10ac52f4b47868e0d4c2604b4594f201fa585c53316152d0e24e84ed09812d0620d8308967f0d7c21884c50a860c5a59ec5430b692cee32e85fe96730d7c27b842d09812cde0db8082966b0cbc023806c9667171c1fa40ed81d203b400d4b31870e0c1a597c589095d2cb630f815e942b0dc450a4b2b808e006a594c41102bd2c9e2a4825b044d2c1617c841f16092c96586806a9647069c33e84aa94770d8451d4b218722149a58fc33306292c760168047065e01ba58dc54b044d2be621f831c95d7007403c4ae786ba00cc1ca831695c300941834aa9865a182253ec44b09c129ce0e8809e945f0db41924a258382277624b81a68f570dbc02680a08d3302cc06a4697804601ea0bcc44d02f116062c082d704ed1a4e22583268c970134325469183160644126468d86de013404d468586a22892341c21915cd19c617c86708cff010451746698a2a2b822e4c3750b91199e2a88a728b830efc3d5455b8aa22772222c55108890c1e17c830686130be4184454d8a9a156a2a7c54f0b8116fe2a785be863b0bec18e431b85f60c6a332c2191551198e1b98aea8c970db453e45a186e21682117c68d045d189632586248c3f1a4c30f465f8cfe19a2057c699015d192634c86968c83199c32440058d0a001231fc6850cbd185e34886168beb1a442fa45098d0614221a2c6650689185e3318344845f190411745f78c7e08ba057c617015d00162fb80048beb17d40024a8d805a0c4a2b4c5e70ad129be1c08a6e8c7b155c31e4a358aa628d23d7c5530f5d0cae17f832a86470bfc191427d843209f213dc21904f5174e2aa85d2870b0c041c245678aa6)) (q (ReplayFast.packedGroup 6 0x1ec309860b143e18646558ca70686124444b810b025a22846508ca9082231dc44f412d825a333a44bc8d90232333c08d8896999f16bc1b183cb07cd191e34180250c8d2c2e0128b0b141133361ea8b589997050c54b4cab842600946554cc98696331e1ac84c4993f0d040d54647993e191c03d4cc586e60282661c34706a61312660c50d0a3610da65fc55901de09325f2c5a517ed2e662ab8be48cc3112c3304b2597322c92074c0410d22018c0744cbd8a8210da65dc0fd15d132e6053809c9433009c50c498d8a2e26325c2cb850c1132de0108ae297770dcc5dd4c3d803a30f2330c1d10cc12d060138b40996b007c5a04c9b86ce326a622c02b188931e61628c7898eb0b1c63a4c0986da3022539c37514e5199e230866696072c0c1844cb386e6051c16d80a097df0d945f74c7f855631fa617c031185d30ae1b08c2a81cf039c5314a6f8ab229ba658c353098532be24c81aa98db0d8c6364ca78932329a656c3cb162d32ae03d89f7035518b630984990c5932a620d8ca1804a3282653c213035532962d1836307cd328e2d78c9c994301ec30986231941297652e84dc93cb100c23689e499430844011816087fb00c41fe4a97824e2a5a546c32f1519327e109821102420b8414a4c178076305a64ec3cb025a0fa264dc1b3010d19c621f8670993300b41998a02992f2bfc18d4c598176006a5aec41b16b92a9e1808aa697d731643074b8b86ca04c405983cb17162faa64ac0a51791324e0918634991f007c64745618a7a1582648c1c51465323e0c384aa961f00cc5874ac786be2b1a646c02d065e0c42645c0b3022d32261c38ae0990f01040538bc889cb057c2088ae689bf13941a984de990b02cc0884c83886e0d7c2194c818ade163a12bc52d08ca095c2a64c7f84b231f62a282269417178c1318a0a98f714e42b04c798ada153a63bc4e9097931d62b8854e98e710445c0425d8a7e09742b34c7184ba14fc1134c6f85660fa2323c6470c2131b62d784c298d70bfc1808c1c98d3175c5054c678a7a09a2632c2650499318e15682f284a7077c12981e098c316b429345fd806e17f262fc04d003531761f383e306b616b42cd838f154d316e09182ec98b329b454a4c57815620ba62ac1590035314e0d6812f005e02940414c5186ae006a627c1d1105d2f260e88bc88023004421a8326970f007c5c34c4d86d230e2625c047064d2cee2018454941f00ec5078b3b15f131261b2812b1601311e0928634988b02c407e80d897e70d2c5f94c4386ea01342288326988312741b189f315860d6a1a2c49704da0d1461fca1f17fd02261b381b3011130f6090807e98770ccc54644b186c60d6425883e8987300ec18e4c378302015a61ac42908622b3c1f04c3381de0e9a3adc0fb0eb530c61748206972f169425f404f809e2e5a617c361062130b60a18116985700c418b4c29807601522fec0390bf9309e00a800b01b130960a08276962f0bfc58b46398c720882611c11b17f53086026836f0649307e13082f0983b039c1d4429b82b60a6a60dca2d0349262e1ae8316907707e4179428786ba00b418b405b80b6183a141c13301ad032e1d4898b074d02f606580bd00350a0641d82830f960a043e7428390760a0c143883c9833112c02683a7065520ee3e6883b051a210a579c59f15e5211660c884910820a044224c199832210c144883c98330a14147883a81c30394070801a982f008402a4c15804a01ea609c5a707c930462758bf8981f060c0ef4c0d884a2b3a5c0c0251701302e075801a9813114419540e981d2006a5e7c6490d3d2a262978bce94c30094530487386b20d443d6c5570aaa13722e0c7ad0b820ed41dd887290e32c34038486b862210e2416c82d10d6119443843eb8b8e2a221f2c3e506960faa603c2d903ad301631489dc9807046c03e499180522642256c4ad00fd30061b382ec97ff125c0d54bfd80760c6a5fdc02500f12f261ba809c948312a40dc499186ce2f223d7c375157d131e24287ae897f12fc1a684c68b7f006c53f816f049915de2bb857906b50b2616485be8d270cc4023869290df0bf41ae835a90db11f4520831490d3008c20c899084f30b2c13c482f809a0dbc04e482b8ada16fa414c869105e20ac22f882890d321b4232846310d121b6437846110d92fe624e84c297ef15d42ea49f3878a0dc41ad466189da0dd427045fb8b8e27ca233c4670bf61982538ca7107ea0b742e94b95893a2e541ad4bcb979628f25fac3c513292fce1ac84c097e301241734bef805e04c40454bed87322c825f5c12314792fa65368afa97cf029451b4b3386e22cca5f2c553090d2dae26384c10aee2daa33cc1390b411896250849f07260e3429344ab892e1064255815f0bef189433c40af815e17da5aec1870c412c1e332811693eb127427681d106ea291c5ae84c0932b0dcc1fb499395fa2ad24c8c4ab131f27d403d498d85fe101c201801b06520c9c1b58a6e93170dac1934973814628ea485c49d09c522d61f48577094d024e1a88093147922c62a482268d071a0c45888b5005e2f944b9890b01460bb4041834706ce2a6455f8bd5036e26265e081e501c62ba24b9cbe50d062c1c4c9802f06ce021405289730302262c1b7804d131e262401080fb0002180430f86291412057c5068991082226542748b7b093a) (ReplayFast.packedGroup 6 0x26c2d182be94ab0094341812100fe184c3c7ca1f114102f61b188b30292026c1a7835114fe093428b8b9902b212ec05c80bd07d1127e099849e85370d8c1e285af05350e161e2836314a90d4e1a88097022d0bc61b185af0f1d0826053882f060a08546308041014e02741b985f9138a029c57480ff008202741b9882f060a162c65d83ab069e00ac53f835306a20d1c04c802509ee082410681af059e0bc40a480b3003629a4184830708220e1c25e8b99070a16742c88af702ae149a630c19506690856053821503ca3182639c0fd00d907960f2877c842b029c020809d06e60854630817b0c5e270a630c215060a162a52ac5a3053527de03f89f7174d166e2cd8c608917154c2ab850b0a2e122a28ac51514a92e7e14787da86870e3c05a80d485f304cc17c8b9e821304241a181aa97730ac406c4b6b82421a0a14fc29f022d211e1848307096310441c384b08f1f12fc44f8bb907cd07ee42381fd03f61e3a423c77d0406211a592cc7101b1282e0158b99097e16ac63f8a0b055e121c0ba8b6b073614945924b6b805632a406d821d049919fe0d784bf0b562daa250c36311662a5c16a867f04ee199425084bc972f06bc5cb4c1386b20fa25dcc11918e5127e2d7867f0a0e227c24f8b91086d2b9608d8ae492db046c4b64b9f8c2a2e041c3841116d10a8e15180da968f13dc5a3464789ee191a5b4c5af096101ce015806f173e01ca5adc4fb13812d262c985ee962b04cc58a4b3184520dcc11b82331781162e05380630b152bfe1b981430135277e4ef82088c6b046431a4639842e18e22ddc5bb120d2b8e2af8b8c95b7184c50f8a24953f142c28a855519a521ee1eb835a843f107c10f448b8872122a194c047065121e643d8879049922a62aa84de914b005400580da90e710445ad46438aa615542f846418926105a284c26d023e306c5a44423809a0c9214dc02507c20f9c1c38119084505f609383cb174505e601d8c96827704ec0be898282bb197453681788277057409d817d12320a5607d805b8302016c34b417d8bf205720bcc29900762bfa09dc15d004a04ec5ad413d826632a209dc04102ba01dc20f88eb11de106c34b8421082a272c30986110c6e190430d813d06ea29841c38389137a00ac09d86830266329c6548bb913da02744e28143028e25941268197023605e400a81b901aa019c3e8413d82ba107c34b8613143e28344e8413b91da23a403b812105c221cc09c8a9712ca04ec09e89c506e62a7c0e081dd02fe056c0be829b0c860a542b7850890e70b84667467d838228ca33ac133182502c60588cd88a83150421c463984b20932302c873151d09be41781751455088e11180d682bb32e433e8ce102ba25f4137897e8b7709ac459426f930628a432c8a1f06e609bc4a88143025616ec0078a25014109be4c1826f0b5b09fc56d426f9452196c03a8659143e107c45288a9004203ec5718001092e061450d8bff043e09bc29a85fd0c71087e1848675095d05760ae8ce1043e27120aec15d19c2087e20f81811431057667089bd192603ec0c080010c02181430d86070c6e0dcc1b283c50262057434182e1023a07740aa81c102721eac0508bf507c60124531415d8caa18a430f818111de23ac0108a0d02ba274410f8b3102622fbc1e28365005e335466b80db0b3616b42518b689927324c4b24ce19962246233ec93f1256338433e894099c332e40558903004224fc67086590cb6287c03a8ae306ea00d4512809c99c328a449f4cdf8b0609ea66ec26d195d336e229832a99b302cc0a447e184da04743f04cd7878a27cc1f480170566036a66ac36502620fa212bc2570cdf19bc3474b0589262c12669c5b90bd53346170811d199f0eec0aa4cb9996224fc0518a3713792f361218bcc9963125c5824b03883e2c0a582c027160932b609a81b6995704bc0414ca9805603f405880d4994f03fc1118282994309040a44115824a045263bc0e3049903ce07e80b101e531be09983e2980f07040f14b0389262c0a5fec14703aa1eaa44bc36f112d2f8e537801a97172b5c091836507962fbc6378b8a956307540a389ec83c7125c0f18ab097c304a40db467d838a19f25b3c2e104da078460d8630925f02cc09180d48cfb2e9c33e892e95f30f446454a2b8d1a301c4174a09892e28ac2fb8a089407048c64249f186ca32b2330c49d0cc122ce1e588b28417073c04f82cf0415255e0208cb8925301dc494895691b301245f048a1974e26fa44fc34b06b2130a44bc5570ab2013419544b186c612fc25884c4884701fc21183068c5b009408f826d0c5a01fa33fc1af0c8f16bc25f462f88362862031c063014e20bc0e781cd0d1a0dbc17f8041005632ec5748a7f01fe2f0465f80e98aae0caa031c0a7105e073c346836f190e01040ca819101d2018c19383250a3203bc4f840e983220654053882f039e0734346836f05fe321c0208a7f0cfe32fc1958557086a03a22c5c04100560cd40374507835e31b2282c36316cd0afe1a38cb085330da45fe422b80762be2114c3730082029c5f142158082029c0158a028423085c10c82be8397087410c8114825b026c09f8b128217042c323802500f6184c3208a1f021608ac11482130952069465381cb0c5e192428385050426084434181210b160a62085c8d90b5e0d8c10a8213004a))) (q (q (ReplayFast.packedGroup 6 0xc5c1c8867e85d30d7c17e81330b5e18241ca8ae7096608ae1a883e8840b02bc06f84cd040a2b9c49c4205803e1044216893d045627ec513412d86be2c3a06fc0bd015e037c26684c91116221c49f8195127a24e4085c133072a2b9c1ae8427085e04b456788b510dd037e34180df003a071a06fc0af099a24e400f8683072a0d740be892704da32bc5f4862a815f02bc62980de820700bc0f240df860a042c18280af01be00840998103035e16bc534884681bf222c06f410380420c1401d82050bf2040a102c205127d02be05780a5005e03e418280a5146e08144de410b91be042a057c0af00761a0c49c8c3d0c1e29b465b40af860a081405742bf80c621dc085420f828602820fdc3d1028626520e4c5770a4d071e5788c3c83231714293415d835e10b4323410b840a037c0528be7005e26f407cc367178d037e266820502ba064449c89bd0216237401d802706d20bec264849914c201ec309860b0c1e287c32e86170bea29b432b88a1195e30e414c837701be015418481c9038e15cc22080f908421a020c8c0631225057626682050632018c2dd80af026605740d785af04220afc19c820f032207ec49e4191883610fc0c3819083f716bc0d7803b004e0be4174860100aa053c0fd415d8076009c49f810386d20bec03d84990c26182c50f85f50c2e32bc081826b11662592057c15d0d06009c30680af06a624f2057c6830c1a2224442803b004e0da417d80630932128418486271432196432981c9038e061450f865d0bea185c657829902060de406f80ae894313dc306803b004e0da418c84110942249c1368caf0c5629b431f8c39087a03ec19b805902f61222306c02702422bc45fd415d804e0bec49f8b6b00fa182c307815d0c2916ee26682050632132403188751232240c2dd8683035e0afc19c8917083610fc4268b3b109d0afe2d78133035e0d8c27b86470a0e227c15f842508560d5c1f4838f0a0916ee031812100fa184c50f862d0b7632ba266c205134213342c5c0a506ce06c40178086899b1334498451782862be2266c063121a007c57d8601133a2bbc4cd8ccb12b2046c03f449f803e0d4a233c0b30229058624986770c46287c2578161051232ba102cb0504090d4e0c38a0e840b018c48680bd1262029451b899a817b007c05e4195887e061c20c819188ce3132092c405094d02f63068afa814f124c1b484cd180a19ea031c063014e321c47940a7817a00b4053804119320bf403185170a160924092888b132228ec21981591856030400d412580c60104053802311c60dcc57f8957024a226a05ec063017a029c0c88883146e230a0c8c063017a01040538023118e0dcc57f8957112a04960e0811b13ed018e05e8041190e018c09280991199062e0918a3a824b2cc40318c87138d018e03180bd00820264053802b14fe0d3c4ab8125110228dc46041258382008c2c5409985fa00b453f406380c6029c51b8b311371025e51d802b00da031c6174063966224ec0318b31004604944b089b916622b9c04b841102f606440af818b0c3a1a0c5168cdc812f2b9c02080a715d232ec07f8b130316025c04c81cd039e082204bc0a702920b3c04b849f14b608120c5c041014e0e54099812d19522c4a096c395162904960318041014e049457480ff19762c4c57f89b9068e0e5458a817c824b062c0c8802b0082029c0598af7025a02641a7835106a6073c00d8a3d02b2049428d827680c7029c0208063013a0dcc05e899c80c700ac0318041014e07340e78209032a1a4419a8c72886b10d40ac8b5f0655162e24c8a7a85e3106417842298dde056c37b41e5835a32aa05eccb1014e02f451b81e5137902f664380bd0452029c02081e5129a301c04e8373129508a60f28063017a0c14114858b02f624fc49e841f126e009c3384229817a029c0ca8ae901fe222c44382291275174e1b988d88a2b0c0c1a48357098632f426041e58a2a255c0538063060a174c2c5833503c9174e4ab81cf0382264405e80a7032a13dc65d86c50c4e10445cc85d3111a2f02362c957039e321c44988911781189e0138627174d174e1b180a7032a2ba407f8cbb09ee255c0e7802b00c601046438b991782148c53f89e706ae121c5bc84bc8a2b0dcc4c880bd127512c613185c0893f010405381cf01320b3c10642f190b62004231885c842b046c4b7420999762f0a05ec063017a08240e781cd042a17e418280a7066a065465d8ae901fe23ac477824c85d30094577865500f20c24183811909610a6e08d895e841f06bc24f40bd817a08541828063066902f610481cf004a0c14053819509ee02f417881af0536083c174887314150bc605e8041014e0dcc04d814311b213dc0ca8209039e0734012807700562ba407f82f1041e307c1c2813712521b1403f8a7f0c1e093432b8b6317310bc60158041014e0dcc04d814309ee085419881950412073c012807714c201ec1c3860f0cae0c242088b991312087410b80db026e0e1464381cf039a0dcc05388d9032a2ba407f85150ba60f14020809b004a01ec3078657061210445cc89890a4a0ea41fa40bd89ee065410481cf0382009418280a7190e02f40d7820f05d20bc4505841106121e3c32c40bd89ee065410481cf039a070402080a7190e29540158cbb15d203fc28a8277017a22cc1078149183e) (ReplayFast.packedGroup 6 0xe64615450d8a1a2912446c40702b1146e290851b07ad21ee00f8a26843f009c10f48658a1a146c21c440d80320564290851b081a21ea430c861075a2192190ca6f00360c8407883aa8c9b04bc3264889948609dc05983d5177922161208233033117de0af85f713f1220e17e8bdd174118be0c3862e909312741b88b6090830d4425945fd956a17f241ec1d513d919361b3864c851b0a34424829310790a36148828d108122060e98af690bf14bc4b58a888653011c197802d166a01bc52489e50651217600f8a1090b700b4197804700e119fe1ae867e8a2b0bf428a447584c611d2427c0b31795211e1e68bac8c0b13e45cb40f386e21812021c04301e50e0607583808f8f0db460c47b382663172138c3631729084e109827089670bf425947b18afa0d6a3d4c1810c411e9e0018cb687d70dc41f54425803e30da0e4c42503911e96052813a8f1f2f2402481d109e2082c4ef4779979201344fa47599792291c5f846c58a4210ca354c4dd14ba2b0a257c033095d1a462fa81d68d0308fc29283a689b30e545c5429989b205d414c411587aa045233fc02d0166049c1ca8ba90ce70a8c64e467198560ff425d83e88ca70dc427384e10b8e140a326c1b316fd1896312886e8c8f0dac023832713ca01ba176c12f05d918fe0a183fa8c4f0bfc17e83350d55187656485fc8c2f1f1c04087788c2b0d8c5db460d80823312205c17108161162151c13301660a8c45944758bce11d42b140e58a4a144c1cd40e381c6039404d45ff878a2ccc53285a08bfb0bf41ae89f28beb027416c809a8bdf0d8c2d18c108ba301341b783268b970dc4556421b8436087417f8c5e8b7712741b189f28ae7066c035455f80c604ea266c5fd0c9912be1af842d065a0c4a0efcaa103bd12b61ba89ed153a027a250c629174d127e1af842d0979115e1b181330b5e0f141f4444f85c21aa2220c1d902750b9e118823f042e087417341cb8432087408881cb011a0d5453f442f85c21bca211c0fb0eb110860c0801f00af2cb402b43c185fa00c453f43a380520d121cec1ad17dd0be617c80a9146d0be6118823f042e087409882f8842304cc10843798066006a108c5af04210dde1b18b7a86a707441ba849d09da13821a2c21b043a0bfc59542bf85fe011c15f431f86ce0c7605182ec8133010404c42f9805e0b9e08080d2857f00ac53f427381aa096c06d41c988561412008c04d06de0bfc211801117c505ee4f0832a821713ec1d1839f0892113c1a240af892601640bd8937039209cc02c817b11a2234c26482bf0d06042c05789aa857f24dc0318911003a124c09080790c2619dc08589ab072a2b9c1ae83c50537104459783e084e705ec0e341c990d226ba0e3c059135905ee031817b12060dbc44b8063038e17e4486891310ea0bfc1ca8ae706ba0f145d6886f080a072448e41c780c624520c8c39515ce0d7409983c5175a21bc1f484050b3505ee0bd81911272221c1b7889705fe0e54573835d128624ec1e28bad10de10140e44115816609cc08a419182f624c40108b03126105ee0bd82bf038e00740c882f8838f00740c8801d063a0a6c03c86130cee01341b7832d064e11242278423073e0e8c17f803314fe071c5ad889705ce27020f3c1e70f55071e2498b5b038d0b9e175859506ed071e4e0804d06de0cb4193844f08460e8c17f8a7f112e12a417383770b1212bc2088315062610ec1a585c5038e0fea18ec04d06de0cb41938449089e0bfc01980b318a90afe00e817b03220afc17cc49310d226ea15fc17b006601341b782ff065a108c1938a6f089e112462a41c9878a0f842cf81c88323263c0c5417b82f617e44cd417b892605ec2fc8869133d05ee00e82f919960c7408d80790c1e29b43098677032217e407d8a95057e0d4c026836f06560e8c0bd88bd00c6124c4d28379046a073408087ab0f4a1ec41f984cb0f650afe45e83c506de225c249831f08de113c4d282bf028a0fda15fc2e7057e0dda1bcc04d06de0cac1d1889705ce0ddc2c48379090e1044257437986de225c2af85d7171a2a6a1bbc5f30bde157c2e5824c8323007417c8ccb063a046c026836f112e124c211832707460e7c22784490bf206441a9c4fb134907c60f8868c832322f425689a50b120b9c0c8434585ce2bcc29385c516910c762fc895885f317e44ce42bf8b122a020f8c1f10f550a66204845683cb152429341c795c617c20c8c5ef15e60642085c9370bf22662057c2f9021501660318059015e029451b891283172b9c2088b9282c304cc1f440af815e01640318161038e244a0b0c06300b2244c0318059015e2b9c21689191206008c208835d072a21d443b84c9021605f4341865100fa058430940df88563032057c2bf00b3037c01780a501f207940578a37137a124c00f868303160d8417e8a3700760da417d895f068a09b407d83c1137232bc1b9862b145a0d6c536867319be01645658a3b06c230ac51c80d10f52056c3d340af815e1332102c11b12b5071e18c806314e9037e05780df099a08140e381af05320c741a9849f13750d4e09985af04220ba218ec49f11cd0a660e381af06be0bf401d8369099210b427b8b4716722e5c25f8bf30aee0d4c516865d174e0a6418e839d099629c42e8885e86a700742ff8afa838f00740e3868285f30d7c019842d09ee)) (q (ReplayFast.packedGroup 6 0x4544758523011208f403083a308b2144c11888a711ca02a42798563086610643cb87810f3207dc23180c882af018404481d9005208f411888e50082028c53f818303361a92030c061022a23ac04488e5110e125c434411589da229a030c061017713ac47a406183b20224475813b00c2148c289843311ca08c411e81d9034202ec0dc8419100103263bb877308be1dc205dc181047a08ec118823f030621e2045c6810655022627788f480e7157c030c0991179017e2188882808b27a4113847502ae01842a482a7053a0aac13f808300e6011402f89570d95020e17e830306ae10dc21c84f5040901ce03980cd031d01ce030825b0176032400d8407019a0224113847505d615244fa806702d6022c27a8a6b09de21ac33a82e5054e0aa414e82ab04fe0d2c23380830c72223c44e811b00e5020e17582a7055209243e88083125a046c4a94083822a25240e28082822b020c0e282148117055c11382ab0bd22654246408980c2152411382a705520454014808b00be0d2416380888913161c5534475844e0aa415580cd07ca2702166c88d00350b1e2038570840b0bf41a484c3087105ce4b58c6c82d710dc641831082af089c03087e90a9211d4153885081071bd40418838811319341fe843881070b340b985be80e71f4c3ed87cd0fba15b404480c280c3033403082270ad20a9c42640618ad2032418a822700e605ac03082a70552096c0ab80830202019455d4157928e107c49941158052020a044c2c7011101ce0c780730ad205ac0308227054e0aa414e825b019202ec18a89f5022a0814247820302ad08163e8896d190a119c046820112aa20a44eb415780ee0bd44d0411584b6252c2b480c9062a089c05d818f02d6018415382a904b61f4424484ad0916089403b82a9053a085c05582f5040a32140ab8114895b089c11280bb019201dc154829d04b6085c47d8987128a22543d48c85022a247c0abc2cf02ad122612d822705520a9c030856900e6063c06483150fa202ec0b5845d105a12b41128077053a085c055850305ea0b94102815702290bd62af80aa831f15a411382a70ef901ce4f4853f0ad2089c12d825d0aca01cc17285e70bba019402f82f5091101ce29f8553044e096c10b825d0aca0b940808639031e01ca2b4c227054e1b342b4894d0f051b2e3bd86cb0f121d9434a46cd929a089c15386cc822b119c08a8b588d9b1e141dc877e8d971e1c3bd87850a563202256c55705e223f217ac227044a02ec064829d0556085c2ab863902e208046288587154e1b32100c3550035055e18182170c722c340ab801a82d7089c15482ab019a0f92030c227054e0aa403080cd16d10186030822705560a741538cc908cd02265e7854e80c3089c15582a700c2255c10b825b1986332404482cf197e0fd40a44089844e0aac153806112ae080447c863905ca2702030c0cd044e0a9c1548b69055612fc0308203011213dc664829d02d61d7c233894482d7018411382a7055203345b4829d055612fc101808909ee25bc175816b19921d743668467095a24e408d897080c30334365825b044e0aac15384bf04820bd43b0806105522da453b816b00ce13d42f38cc90eba0a743668467105225143e847618c9a02aa365c22705560a9c3ae8cc304b6032405d804b04820924365475d86920d5c26246cb8b7e0272364c35f062d080666189f9198e0fea0b5c22705560a9c25f8cc3048205a40b5809d00ca080412d82f509ea0672113c9e504b6089c12082ee88b70a2c640422788b6117412e845b13ca089c22e825b0335178e364801a844f116c36580c5044e279459387e70eba142e03380aa895b12b43f787ec895b12b43df845f0f8112b623184650fd5116e12d87d70a8a116c2f1856488b727943eb86cb018a089c28582cf048a27dc3b187d90bca1d8412d810100ce019430684ad0f56116c4e14761819a1d823ecc9e505e51d861dc87608ec7089c06287d70fb203343b1883b0bca1fc23b1c7630ec11f5e63880cd12ae1b2c06287d713ca06fc17985e909ea0f944dd47d7819a089c06289e50fa61f5c1dc87d893eb019408047d78fae179c17947e988f609723b2c69d18e91d8e1dc87648d97089c0628b830d9627940648b37044e03145c186cb13ca017c4fa80c906922b42365c0cd180231c402f89f518d61b2a3aec7630eca11943ae47e78fd21f9a1a3c367097908ae1a3822a844f089c17f8b83008e27d2113c9890a160b3c4ab80cd04b6089c2888c1d07f204641f289b893f30d1c1a583fa8a17096c285863893ef279412d82cd05dd27d612d82270ae2143c0ac49e7859e05220b9c2cd02e618e24f2c25b1295277e028836d19b5265636689568a17142c113498f85fa0cda4c4c25b18f925be2f38a5692d70d34609495b8ca21a0a4abc55505a218e24a6c06713d11fa63de84650fd11fbe3f784610f89252e03181008d9b05c40bb85708d971b3436583af0da524a616582768c8f0eb4357457181923162164c5710d3a071416443298c8e0ca246cc4d703ad1296252835a812f0ccc0208096919b0f241e388c796e62b9a058c0b11709230e52e8bf6918300845b78a90916b00a4051808680db0dd40208a4700da01bc2fa80e318c9227e1ba8a1c863f0c7c09d489b8a5e2a242c6c58d0d11225620f8419134d224e17e833a9123) (q (ReplayFast.packedGroup 6 0x35410e84c508222302256c2ff1369129e136810881eb129407a8055001a005c37a86a714c2019c1c386b501b20ef45ab86fc889f1cb4217c3b30e4d0c1e35b83bf0e5909c618082ff0d660efc1d986a3183a1aba07ac1b3128503564c2842f00ab06cc4a184a5182a183c32b8c89094a009460a860f14da0c1c006801700aa035407a8c2906aa0d241818301089e21fc490887d04e1113e02a84a506aa0d242af88f711ea08740b089c0860f0bfc46b88d5094a01541aa834906060c045308387136e09c62cd816080ab06cc4a182fd134a00944cb812100fe183c536865700aa0bcc0d9894305fa2694012812100fe183c536865700aa26141708307070e04ec1aa83490e3e12e41f089c080ab0bf44d281b31286009447a88f705fe26d41ab835506920034009834f002e018c02c891d13aa00ec18383090bf201545e481d1070e10444e980f503fa036425e82711216151452841b3894a06cc3d281b313a612941a4800d010e113c0d6815d132d113e0d9813b094906ce00681b301f2326c253844f130906ce05283550692005c4c284ad036602044cb82f305c21b1c08e896913822e241f344ad930a1934217c99705e610ba253c349001a021c04280f918c5129617e89a4889f113c4cb448f8dde1bc414486fe84af095c333448d85fa0bfc19b86aa89170bfc17e833488eb1ce4238c30105fe0efc1d986b9183a1cca234c373079e1292233c7cb173e1f3a229c84b0766214a211c3cb06ed105e2c083de82eb05d431e84dc880f09241af831282af09940ab42c38c9e0b0a1f7c57b0b710fb652683bb077e215a1efc3d106e618fa1eec52d0a9907ce12f81f305dd0b0e16182e28747096415382ee871b2e94050435188ee0cd20bac4dd02ea138a1a2c35f06210ca620584590606006a191c49d09d2137218fc36101460bb2013c02702bd0be60138a0485d70a243e541698392227a0abc16902ad05ce2d78172834306844b5417398da06840b942e5804a21ca16cc35d191a0e341c98a8d008e0cbc016835107920aec1a2898d0a4d0b2626985ec858f28d42b0898a857715642ab8322855713b45fc42a9959e0e3455a886e81ab2ee406a425b80660d741ca867283930f1c1a881c884932f744244227843a130a10fc5910b3a2a9a10ec5990b562a9a10cc88515e904a609481ad07f9085601285af10e612f20fbc3ef186507be249886883d700b419441e9867e310a0efc37f07da0f5a0d0c35917222ec20cfc5f5029101460288453064d029e21f81c5014d06560ef8a0c812f028c04b418f86ea1e3a0bcc49d09da141a02fc35f00661b24423805e82d70cfc610415785b231da078c0f11815052e0d18cad1475018603088eb114e052c2c588868297018447588a702961a0c0d7821111b5052e090815710ea008410c807f0c26182c3078a1f0c321974536865715c2236c45988990a1209b40e08c9f02961eac09c87a70209052e0ab8875004205e4468406182960184453415d883e125c514821f143619641448c3e82af018c453414b8bf2221a08ac88707462342064c8a700c6229c06488e5015221d400e807b015221d400e85230a3e184c3078a1f14da045444c88e106e6236c1e2886f092206ac136868302ba129c57d864b11a104564708101843208741e88c2c819308c411f810110ea03ec43a845d00ae08f4118819f030e1e72054c88700c30be446d405780ae018447584f911e9015e03080a900ae0164468405780ae018405480c902ae085c196882f0ba207ac0f484690ffe20fc0ad884c80af0184054805700b22c1445b405780c202a4064815709f612a402b85230a3e144c10c821705fe0dbc41781c103de07a4253811505720adc2d883df15550456254851f0a26086410b85b3108a078c45640c980c203240fe81e9105e239408a88d0819312a402b84fd0296018403180c91179055e05280ae829702a403080db015d0456030806310ea065405440db814a068a064c0a900c213e443a88e50c8223aa054c05711e1018602b806101b6032405440db88e21462064c23d0462120c0cd40a98ba2015c4788061015201cc020802b14fe032427a88f481932344472843f0e5102a611e8231033101864538061030221d446d8099117a03240548886819304c418f40a9917a00ac10c88b31132085c10e802514c201ec1c386130c22036c31b861b02661a0c1708cd103c204e40e0860d11c1018645380a905c21a0c16f806111ea086410b80c90576169c46d40c9825e08c411f807310ea040405584228153015c03084ff11ea02a406484810bce2082064c45d01921a0c10b81150432085c2ef81570ff2203c4098817055a15bc29587b70296163c3f987690d2a0244164880682af086429a80bb100a207c41a82ad0ade1f140a5858f0fea1ddc34a809105922032064c2170192055c2f28815017620ca0abc0c9042e045640888250177094442f40a991ea02a405d80c98bce178441340bb80c202a413f851f0a26086410b80bb1496209c41285b907ba0ee441140bb84fe08ec11882ee815309fc11d823105de022610c821710220a2440c406180ae23c447a84f511ca015c27a85190a2608f411d8231038a075c3fb880b096e202422f85671019015e05d88eb01520184044887511ca125c20b88bd078200d4472801f030e106402b40a982ae) (ReplayFast.packedGroup 6 0x9c44cc8ba7014618ac4868a6d10b903de17f80d105fa266422188bb092615444988697004628cc3098a8102fe18dc0f082c50ada153c14e86a10d8203dc11742df81a2008417e899f09f625d2101c019087a0abc231821d04e2034401082fd0406177c23884ef08ea25d406882fd13460b7c26581e1094218ca23ac701054e0b0a238c0d105fa267a232c0bb0e19118e3138018855f10f400c858b055e08742d941b381a200841ab834905fa131426088bd09d613d410f81b31195118600c85b90041110622e8514877f076c390429d8a560a721d9c0d100420bf427d84f313510cd6068802105fa25dc27789788597123438241ff8b262a9a073c5c5075208fc55340d181ce0d241ab80d103fe12f400c855f0b1907fe17e82ff003207fc19a429d84aa153434d8c7883ff008427a863e81a3113c06884770031034622781ff01ce03442f9802081a3034401080190aea15c2102c35706060a9c10240d181ce006414e800d002e03442df834906ae039c14e82cb0a8e12f437d827103f20ab44f142cb81ce0a7401082cb0bd20b442aa835506920bf418082ff07360f9c09980c709062a9c2e283a507650b2e010829d01ce0d5c1aa834905fa0c042a9853d0bba0b2c1cd83e70266049c2418ab7154d03461aa834901a20f9c2a5429d84760a742ee8020860f09c41ab8349040607e426142f5801a005c06c830715650a7600c82710a8a11c4073800d002e03642a9835706aa085c29f8aa70b0e0a7417a4307801a005c52942f5801a005c592423b86020bfc296847508e20eb460e873e83ff11ec00c40e78042122c00c82710b1a019c07385a309f9039e24581ff04760c1c00c82710b1a01a417a80e70a8231c41148271010206f217ac1ff0476190c18183010b4a165422080608477006417e82ff04760cda157c46308ca11843a6423b803209c403385e1077d07fe17a80e7055e09c40ff825f02760bcc11d82ee85eb039c15782f503b20bcc2f685e70476120c10f45e788820bd607382af04e201842f382f30bda087c17a80810a8231fc11445e785fe006417e85e68c7f13ec09d4483846201840ec82ee81cf00640068017090615d431c855301a6039c2c98b568c7300642ba83bf89160efa241c01904e20bf417f84a5091613f210ec27109060872313c27105fa0bfc19a833700d2121a2f3c063066d150618182fd0a810ad613882b513c5178e00680170b7f15d4069448b80320bfc24585bf047e08c4531857518d20eca2c6c2ff131d15d6138854585fa0bfc252448b803209c417e82ff091612960338336891715542ba80e70949113e2458018885f0d541a785c507e90eee56a86828477091411d821e859708ec16543078be20082161c7490e22056c375428f86aa0d3c2b483f481cf0c0c1808544818b14ac12a858d0a99030e29582550586153200cc72b089e006406185db0041006638c87310032030e396830705fe0ee439280e7085d00660108019001a004c00b85e10e5e030c148828f0bc61c1c06286b701a20eec39240c3804217843978c790d3e19242b68019001a004c00b80c30e4a05440a985e3018e1ada227c021089e177c395444f804215a422785e70e55151610b85450a4d13f62b484fd0af514b61dc847488bf14b422f854c8bdb08e412282ee8b7f150c11345318e1e056c3a2448d8eaa132c3a544638e8a118c3a042718a620034009848d00d631ac3238531001a004c246806b00de1ac4138848118ce1ab2237c2fd05fe11bc19a45b985fa0bfc27a83348b671b9c22f86e08a970bf4180854b073516c61ab8349116212f225cc2ad06ae0d2426184b88b571d4c386828f0e3d134e18182fd09a507961818301042e07922cdc6f3051e1bba2c7c5530aaa17aa2c5c7510e96117c3a145318a621ac2238c475077611c4360457b8af61aec1d686b88af70ed41dd87328ae3179c2ef83bf8ad20ece1d983b5077e1cfa1d9c6c107661aea2b4c35506020d3c17f83a50acb0ea407783fa8a63189c24186aa87bb1d5c1ee874688730c0c17e85290a6214ac21c874485b70b6c46c42cb85a20b2a238c3b908e1142e101850a825304a45dd4563805e24ba2b0c061117907de1bf81f680a30db4028453580c2228a0c8c36b0321147e1ae86708913154c54f42cb86ae0d5412282cb09111466386874302b61b9227ec54305fa0c041cd44d38a9210e2114c2290db112e617e82f6895b1a0c1368958894b003400b80d881ab03543a842278aaa15d4553421d85fa0bfc034833883670bf417f88b9087e233a07ac7510e96035623186e480eb1bf437c84630db10156372815b0e190086252802113a601d407a80550366035410e802500aa0d5c1a484c108222dbc34b821d80aa1bec07a81b30042253c03a805501ab13dc05586a680eb06cc4a18b7101aa015c07a8075004201541ab83491246240410e89d881ab01d4010805506ae0d2425688ff1202276411380d4895b009402a8357069212b443984c0895b03d403a8985004212b456c892480eb12e403a872a897301d401084ad09722764276805913b512e617f8021095a0c0c4e984ed08aa1ca421f89d480eb0bfc07a88928043008425680f505fa01d405e890e80eb17e4010c1b305fa24d420f82fd036624d407a890500420c2432d807505fa06cc49a84ad01ea24140108afa843b))))) (q (q (q (ReplayFast.packedGroup 6 0x2f5a0b3c00d18920dd45ea804100522d5452385bb029208dc12580e301a215ca0b2c00d16aa0d9c44f810f1601058e2c2827a81a3003424e8367113e13a41ba85bb01a20724223834716a6230c191415b8aae22a2043cc95000e0dd405284f1031e021c1a687ac82a3127427b837506a61eb422380d0829f0cf4617414d8b8e05d207ecb8d071903de1e28b3281eb06d45f940e78c120e540988ae71082147a072cb4116322e1a06ac0c70c41034e006835f16860aac0e8837506a6227c12485770c7a2dcc123823504820f4c00c40d1801a12741ba836302d22bb2063c411161d011607e8044818b07140c08194818700340598378817705b4236863c8127151c56e4083801a049c1e580b3109e28dc1b28093177901d61b18ca302f90156006817102ee006a010c00d15861ec42ea401982920e3200bc2c90be5004e1978c20801b005c00980190042113c240855d00aa01d4041800d0e7a0ed41d686bf019a1cda041c0d105fa231203ac0550026154c010842f01062a9a02ac0130aa6008418082ff074a039c2b440178026006413882fd05fe01a4242833a801b008400985530aba003400c847b06920d5c03a84bd06aa0bf4180834f002e08a40618055073602ec06981310f6606f2061c7090e76056c36f405580aa0eb439a40bb80ea0d541a482fd06020e6c06383e68107004c00c82170462144c02b8567098e11ec28c40758026034401082fd0bae0a3c4628013003200842eb85690aa609c417e82ff01ee12942bd40138c72004c0418019004216e42f940138106008400985a30176155c03a40bb8042004c2ec80830b46179413880bb03da0b2c0728163043d02ee0108013010616942d185ed00eb039410f401381060064010827106ae0d2418380bb0bbe12f406180c500ea004c0bf80f4802702ec1a48357010600842ef84bd018603141688555060e0c0c0068013002e0bfc22a83290b8608f4553816501aa059a03ac0bb06920d5c04180d10042177c25e80c3018a15541aa830305fa0bfc464807508aa170c553816507c2269a06ac4b9154a0bd203ac083004202ec2ef80c305a20c1c03a830306021d3c38580d504fe0a245528713149e059417a40d580ea1d3401080830176177c061870b15121a2431d82510e9e14ac11040c5810612a403a801906060c0422e842b08d6293c3a6874f0e161c4c2b782891135030e12c83570692130c15385b08177020c010844f09ea17a2041c019010611bc06882fd010609c403a86f903fa25d403a80bb0106034417e83550692030c06283e71335031601082710df20064040850b0ae1030e03a808300320874371871d03b61c0c03a871d003215d435e82710122053436b40bb84e2020c03a86f903fa00842f280bb056a1b3a05dc1510e39020e37d8083029e018c0dc4083829e028c138407581a20bf406189a10176020c00c835706920c0c17e80750366130c23b8549086d01d603a80d100420bf406a80750176020c010835706920c0c18084bd0a9207840f2856b03f216c412c85eb149e1d4c38f8715050a03120fcc08306920d5c05d84bd03c207942b5807504fe0a9c062c0bb01861d443a980c50e3d07861a48357097a152401082390b1e08142d840bb8106085c01080bb0b4a087c11c8c7c810702ec041843d01a20084138835705fa0d3c2d1859d0b4a1184072821f044e1eb4467864303c20b2a072c2fd01c907860f685ec8107034401082fd017601d404180d589ea267a041c167010602ec1388081004217cc18382ad036902ee06182fd01a22682041c0c301a21bf437786ff0a5e020c06a8a8901761a3c13f859b091e197c0f084010ded078617e88651251020e00c802104e20d5c1a482fd001a005c17f81b3098611dc19c80670106151c06c40d585fa117417b82ae80eb0abc21e801901aa087425b807481ab117400c8271088203540fa817f80d206720b3c5e3003105961ab83490a86151c25e40c380320bf417f80c306a2030c25487510df6134c386816501aa150405d87530e1a09c413f85ab052607e44f186d082cb006417e847f05ed053e2c680188187053c17e801905fe0cdc15782df003209c403381650186059c0bf84a904e2028c1708ade82ff030c34141678ae200820b2c01905fa0bfc0b280630671059621e802104e213ec37d81f5090d053e21e846281ef008417e83010a8607fc1cd40c3855e030c07b814e81cb039411d416381a20d5c17e834f0f5a233a0a7c27f0ea21bec159846481ef0344010830305fa0c0402b88bf0b29030e157843d0032118c10e820301860ecc19a80f702fe059c15783b3003208742548255029e1a1c335869d02ca1b8437486db0ab6058c11682db10561baa0b2c1650cce111424a8b2282ff10f423180c3003208743a286e70eae1bf420e86670a6219b415882a10c921b4c22d871681ef0abc07b83bf0dcd03de07b81678e36095c36e40f782ce076c12a86e108be19bc2ad40c38406006421e82af08c6087413f80f7038205fc37e86f30dfe1bb4061417f803209c417e82ff02fe028c19b417f84e207f452040f783c2124c07b85bd02fe133a0f0c0d105fa0bfc1b4899882ff128433d414f87ba10e42a640f78406006421e8463043a15d407b870105861c8c36182b1029e1b5207bc0190aea10f4157846305be03dc17f80d105fa) (ReplayFast.packedGroup 6 0x15e42bf84bd08da1372013c363004e02861e581f8804f009c18c80a1114e24ac455829d015a2604069824902d218044ba861f05f1028624e8363004e0284054817d063207e41e4864d0d06041c13d818111c2258414e826d033a0cf440d40dd84da067406e410786c607e41e4827b0d0621dc43a890702d20344136819d01a6037619c881a8153221c07a80a88143009c05080ad805201040c7816681430d8c24e817d1275009e002802706c607e41e483c7093a05f44ce88e111c62dcc14f89c8807f06d42f740278d2e183c32b8b41000a01dc0e489c311c203d2002c97d000a24e4326868301120d9c46d84e9093a0b8401f8913004e266c216849f112208bc4dc402781120604170836709d2127450986010c3e19140138411068e162414b895f03c226e201fc64d06ea1a0c1b388df11b6031c3d780a317aa22d44af8a4303a6089c104400592fa001406e8912800b02245bb88db11be00ac020837509d2127400281190242046c341895f0166006c4aa8a2302b22974290850f0736088a002c08912fa1a5c3098a1f005601041ba84e9093a0014059801b12aa13840e081a5007b09ac28b89b8800b02245bb86970c1e195c30586190c26287c4cd8025005601041ba88dd11be236c274849d05f6257c01f81c10386138448580a1089a111c4aa813901da0b7400d81090292093405680b50b9a093c00281070a4e00f41e1852906121054109403f81122ddc4cd86970c26287c0d3849b0682182c60d865d0c6e00fc53083ad063500fe46e803f007a29845c085370712094c109416583fa08a2063c0a302c902260448251122600ec4dd88db018e25f418c8a8b13360d7c118408989520222128c0c700c625f2124c981170e2422118cb0f03e713b41ba81d1093a1eb41af83530492036c00cc2db0c7a091c11a801882eb0d7c24e8b3f0982131427582de818f08c42548089018e0c642548089043e08c41af807703b212740ba84c1097a06d42d289c082eb0264020802d06be07e421481750d0a07ca118c9bb095208c404440c78632076434b86130c46008c069835f018d05d61af849d06ea07e404c87ad02ea15fc5ee8bc507ad08c65b8899a843f13ac4e041e599820792102c3d7081a07ce1c1801a83cb146c1eb8511086d057e05a80b307ad053e059801a825b24ac49e8b7d1261036e5e28176811302244de408d86c20942044c08900c602340d880a98632240c49e8187170e007c300861f05f2057c49884110259023618c80a901b5022649c864d06ce07e4017849d06ea0c6434181f3033a034c0468b0f0852022427585c90f5a05d42bf85c70b02053c25d81e5040a048c17e8c5a840b12ec326831906ea12740ba858106ce07e42bf84290d0600bc1dd83d70c2e149405a86850402012c31e84e1011e1db4142876a83cb0e8c55282ef0512035c1188bec829f171c2bf802f14ee048c1eb8391029d0226341849d06ea0bcc11687fd096e12ec16d882701120bd2046c93903e6034c0ce864d0d060d9c0fc802f093a0dd418c833905a21dbc04087bd077602cc1ea820509d617240f28a03011a024402a84e0840b0bcc1028b3d043d034e06982f7122d0816410883105221ef20f9c64d06ce07e4017849d06ea010445a87af15322f54051818f03a6316c4e084eb0f5a08240cd81f3046e099c102814885eb0d9c0fc849d06ea1eb417a817504922b0a17ec1cb17890a2608c80810512185a17bc0d30306242217ac36718560d1c2a182df82fe16d2144c76905121daa168c19d0ffe034c168890d16fa245a072c1e10baa050441e800f0221036e03181d90ac2021c498893d01ca240a069c181030e2602054c0a901b624fc1a9855701a50b6e120863d14b90b464c1890912560d9c45a409d8d220272166c36319450b2e30a82c9872e2ec2162ca97184a22ca161c395159e264c43740f786e20f1407b85a70ab2180a15ac49d09d6137214fc36309d60a7a159c3c50c49015602a832885630b7441e400980122e220c6c373031a064c07e416d893a05b2154c02d06660d741ba831106260e4c21382a8855f0d2c1e68b1118750ab62e784e2854f2d2c303414d86e20532117c37103fa08bc2da844717b1083e1b9820e854b13cc2fd404381e2010a150cafd1621087646681f881eb0dd41b1849d09d205440fc87ad01ea037c10e41618b5e058214fc49d16a1059e0518166853b127427480d106ea1eb20a5c0630146052a116c22d13090a4e1b2828f878a0dcc0bb41a1896a0682138c36100c625cc5f088b484af065c104425586c2018c128c8b5063e06da11ec1d102b508ee5888c2b11222c82103c2a5040d08be1b8817f0451021e1b381b1014a021c3bc42239952093407f8222845b0b844cb40c7818e057a114c3710f5a285c0bb422784da07cc3c642218052028c036421f8ac6262456b421d8b5e12f210bc4ed035e16645fc420587e217c2101c4e3012227e20ffc88d01e1003600682cc83fb003423440ed801a03b2078c00d01e1038600680e083f3003444f41ed801a0c820f2c00d111107860068a14839300342dd41b3801a14120cac00d1881063e0068a7e82ff00342bb417d801a27ca0bbc00d06b502e600680b88037003400d417187a20a7c549416d836a130207ac00d09d20d8c44f81c901e905a60068361113e03441e383c916e6)) (q (ReplayFast.packedGroup 6 0x22a005c36716f60f441e9800b00af08fc3e34015802a006448940158042193400a403f8ed602043dc4015802a045402b804d00420f0401888970032034c0ce836716f60db41dd803f03fa01ec1e680e5045a0bcc3b680810f7500fe010804d06ce2dec1b680d50afe05fc01f89c080af045402b801901a60674049807b045a0bcc19f88208127005401083bb005e045402b8367009a006406d809303e6032202bc535117a2df4472401580420d9c5bd8019009a00541e0821f00ad0056017801518b6048c0e54115804207640138086822304743dc410f86ce2dec1b681c9093a13b40d882ab0f5a17bc2cb84510d5103d62c2827681cb00c45b9817480170d9c5bd804d0016022a06dc04d00420d9c5bd836d00321274017801503c901ee275807a807f127427585c91589002e1b38b7b07a60f5444b836d093a29f4274844b14be07545f98347064609dc01f80e506ce2dec01f84eb093a12ec2ce800a802b048c00a409386ce00bc04940d586da0782064c19d010203240c0898481930bcc11687ba812701341b68a470d1a067c20680ec81170db42258323065615fc0ef407b80420d9c1b6849d0b8e0ad422881650b3a0d1c29d85e8802b225c026836d002a0f4c1ea83d102be00bc5ba820112aa05ea02bc36d093a1eb41b38b7b0062036c36483470a86048c005401583d23332005c36d0f5a0f542da8ccd0b921144207866509c2005400581110122021201fc081021e1a32010c0050042234401f80f50042031a01fc0210032001449b8005135e244400f807b0c1e195c65a899906be061c06a40218042015c01f893880af008453e81c10032198401f8023122601ec3098637150625f201fc44b06da013407a81c90115008601f802102d624c4445888706c6087201fc02300f600640108023007e05e4069809306c616bc24e86130c46045402b80c8822b225c174409382d6008445e88bf007e0d8c00c81f903920f1c19f8c4318422b3c4f08225072e0a0a01fc021003200fc0e180d30032070c0ce836303f20f1c1e488970126015c46340938032070c0da8802807f00840b58019117a045401f89a4804305ac096893106be07e4026802100320db4055882f0d1a024c26a81a481270064010819d01a6024a096c12d004225f400c8156825b006401080d3130219f462b40c9965212f2010c9390032244c0b589bb09da0db40e8890b0f560b741a98451009a2f24010812d133500860c38621082213b401081af0191008624e84ed0f5a07640138683024226741af8b6100422d0c25e859d03ea333409b87c282d700640ca801902d605b40d380d3044e245a0d3c9170836108c4838179034e1a0a0b5cb5d003205b40e1816b09d6273a0e1c1d9004e04520b6c01902da0656481862f127905b60b6801916e2245a0b6cb5d137505ae1b1849d042a0b940b540df893a13a43d6836302ee065406f829e82d70d8c0b6411586da127427687ad08460d8c1a981d10cc204540fc84510f56242c1e381b315da0b74218814901de05aa0abca850382315a096c35f022b13b41b681d103f21eac1f8890a81530fcc195409381561dd200cc00500c6024c03b8367015a0c7408a81f900320dd45ea87af03a6018c5aa8077022a028c01480411356225c10481f702ae066c13380a8812704b411481c3004a024c0e482050d261a5c3098623140e270a114c0930142018c4a8812d023608143498981171e070e0968093040a0ddc16c80a10d26018c4ac8975133e046c011818300fe184c3118229134904b6049820506ee0b6434980630259024e0e1820501261a4c5b889ba838708140498693127a018c0e14093840a0dd44cd82bf0125089e20d8620840b018c002897b126e234446980c706c603d405081f9135e25741e483c702362c2c4638998818f00144d540a99812056400d80c10b8100663d781d300c602b4051837517aa00a406383670082127427487ad041200642e980a88127089c049419f833e026a049c49d16c20b640498204844f00b4113422996520a7a083c693020d07960f284c502fe0782113c36d065e0aec203421782362e3a0a7c02b029d05464aa832a81271a4c1b6804706be3234546832f085228bc02882bb06f6024c10b8150840b0db4023849d06be00b46468a8d065e2d8451782bb06fa2f1453789e1074e04dc11b8b1a83e713ac24e8b1706da079425e859103c308141eb837f13bd070e5be892a834f047c5c041a583ee0caa0a8ca4910b6066c11b83a6820f0cbc59a8b1d00a227fa044c4bf17e62c1a00cc0410056041a002c00503b2009c0438005093a13b400c8507011206bc0ec802703a20dd41a9815b121611340a88005093a13b428389b882a3173c0c68c3101f903265f284be8033032400c8005137213b40e8814306e20f4448585811915032600c80a186c6028200cc0050032249c01186970c1e29b40318afb120d006600c81370d062b5400284ed03a20dd448589ef04da1f9200cc49d06c605f4341865102a20c6400281d9004e0d8c276849d03a20dd41a9806303f206943d6890b13de03241ed80190979054600281d9004e05420d2c4ed03a20dd4485836303f212740f9829f097a00841ec82dd0d92001c4f640c98d060ce413687e2804f03242b04005804e00120b3c0810f19041e0c78256815313a424e8177040a) (ReplayFast.packedGroup 6 0x1041ba81d50562139c1ac840507c2167c1614103805a0d746468041050e02dc4e4800d84820dcc1e28cb3028e0ffc1c0800c816f064c05b81030cfe0522081c02d06ba0c44199828706e60f1430a886f07c210142cf8432816f064c1ae8c8d050e02dc1b983c50b421854044812510dd02de1ae8c8d135a0d7464683ab0326045405b868300c60b844bf40b7805a0d741888333191a0a1c34180630082068c4e1810304ba11f429d856704d208d4035863d0146218421f89c7000a0dd404980b70376178442241038b82019c08141a3954a12c4177419380c600b41ae831106660b1c0728115045a0bcc43183b910cd0456016835d06220ccc0318115032603940d18143059a024a0d1c11502920f141ae8c6e8327169c64e8bb502910456016835d050e3234020819306e60f143068177080a2fd41c08114832700b41ae83110666323402083ab032617040338b150135064e33a82c682d305a40c983b1075e1e8a0c9c79f076e215a0b4c7a110b20ef442a41038f221e541d7879281f302bc4e3409f948e0dcc0e884f3054a313c3ac809f07d610241068b8d03261162067c005007903060908a66817f06040b440898a3a0f3c044856507e902261e7857d02ed021615c82bd019e02fc00d407b89fe024a01ec07b137e022401e80c1010a266c0528103005e1a0c07c815d1379030601e895f014a20bc0e089bf0932018c4898103005e1a0c07c826d137a06a43158533034603040b889ba807b26fc01e808980b226aa01ec939137e06d405789bd007a070c13f8089028626e201ec9bf133600f40e1c683188e26e201ec12117f6184c50f8499007a06aa0dac93900c6244c4df895f036a02bc08d89bd095e26ec0c3c18717662a520dac95f1272266c2fc89bd02362e0420881b50d0618144e041b592be18b449c41af936602bc4d840c9927e02bc4a040c380c62464057891a8113013406180b3019207c43d581cf039a223404440f59282016449b40a780c6246c02c8910812f071c4e3407b835e06d4051897d137e03d409d89bd133601ec04b89ab014e26ea07ac0f5137106d64be8913018a26fa0d7c97d12721a5c3098a1f137e071445040c1865a03020d3c0051341058e66f816302ed069620f8419133d068e0ae899a834304e408f419d879605dc1648074832b1d7c3e787c900ca076c3da418383061d9a0c5c02b01fe099c035418581960ffa0bdc39502660a0c1a182250bf905c620c887a8227044c08b8171040d05e609087d482eb0dd410140f5932203d20b9c28d08cd05b60028106823f047c253416b8c9a020a07ec37301f905a617081dc82cb0dac1e28176821712640e2814a818f0dac193810b0649011e1b68a87005a011c19780c7145d0386438888d01c1055e14c817682570dc40954151826206845f7412b8b8e13bc26e400986ca0f2c0958bd100120f9a077c415030a084c65740ed809a0dbc346819f01de054407640a986ea074402680a90f55052e53c8c1482830e541ae83cb024e096c5d1413f892e29ea09ac247194104b62d483e080330fa41158019159d04a61b081a305da06da091c26f065504565ed801a810b0304196836100620294042868d009a3254094810d022a006a05bc2770b0602da08ac36f009a20bc34681cd027e10d2088c391108d017e1b5805e81831744026836100620294617808512aa0302087c033158e0d14216833c815313c422580a909bd020641b87df01021e2a083c4ef012503d61b9804106ce028c5e98abf063a075c5608ae902de02e2060c0c1003503a600d80e78a420562072c503000a140206ec1830955036e1ae829b131502c609980b0800303ec00f818101ba000203dc361191a2a34083807a81a31444362404f856e013a063c95503d9024e04989c519622672049c0d11372271406d897f0126271c56680c6812725fc04989150302007c32589ad15f60376300861f09c9036e49d869701b6184c4e386770315036e47188e10c9626b415480bd1229034606889b9138a270c06e89c701b603944bf8683038a2d9c26c896081b7036c4e340dd9372270c06e80e512fe270c0c18093033a06dc40140e592fe271409a8183083225cc48a80df81f621ec3118607000103764e2897f127603544e140db938607bc49d40d58832060c01185f681a325fc4e289c314122672064c1e70d19022e0d7808a818f031448a40b781ea05da056c37503aa0ab2050c3cf055d024e049814a811708440454093932202b202bc3cd00ad022e0998172810f0014329407b861e07aa02bc0b70741013e140868280170cfc028800a8043050441e40198ab203a200ac7db05d61f32005ccbf009e28ba002c0210c9a001400588d311a2008400a80d1000a002c00c8911135e061c341801511a623440108367014207e4043816912ba058c06e4015818e002e0108367093a0db45bd800b03920f1c00a84e908960c8c52e805701bd0056010864d002a0084018800b112e086c073401580420d9c5bd849d001627c40b1868300320054069819d011601ec289852311ca226421b841b04da2072045c68312b212b4098811080f7002c010813106ce2dec24e89f102c61a0c00c801501a6067403d833f112e0db41b3849d1886206c2cb828b106101ee19f87bc802b0764013810e801700843268021002a0d9c5bd800b009a))) (q (q (ReplayFast.packedGroup 6 0x2bec4cc899d06de0f1401089a3015e2684164836302ed0086031890d034e02a40104051808600964cd802512ea018c486868300da24c461e8613143e01bc5ff8caf00a101be13588b3095901b60128be712e9009600b88bf117a0764012899b17de06dc164806785262672032ca0d038a28b431880be804b266c34189310242008c03f860b0c32184c50f802512b2267403283c506e61a0c498812107f626942e3802880cb24c40d08682804b332c4ce4017933a009400b89310262266a02ac167108501460d389a2804b266c00b893106ca0f141f14017801a01dc0128975133a02ac00b81190236198c4ac404f818a268a012c99d004a12640288959023601dc01280af134201644cc84c9001a243400e804f038201fc3d586130c1604e450f8619021212b422b803c80a32674012814300b226643d581c1093218d4027c00d121a011600e8b448087311c4ce40259346069c006890d1522184c3118171133e267405480bd133100864cf81a5144d005e00b800d121a069c4d18b4d15d5005e03b800d121a2bac3078a6d03b202ac00e8017105e2bec4cc4017801a243456d8aea801b0084002855f001a26944cd8021000a157c006804312b2005c498802500fa182c30c8613143e19d4341899d0cf2047a021c00d004200142af899b002e003401080050abe018c4ba8025117e01cc02080630056053c0598127152e09cc34c88a5110201140dc8194804b005c0068021000a157c4988119023604844cd89590d0600ac15183e48043018c010897f007a0034031802112ea157c00b892b004a01041b980430d06048403f86130c16287c30c804700ea2542023c509155e047a021c03d078a0034031802112ea157c1b181608043010c010800d13aa12640e2814b1349010e010800d0086157c4d089a3038a008c09f4043807a01d4010803d001a011c30a80430216271a023c55f0087256408d8029969e268a010c03d002e0034498855f127618544a14017957a00f40068063000a157c00b81b7116a0d944cd4017801a00142af88bf06ea2f540518a47008200a40c7812f0445004e2e38106801b013c032800d013200b4020803d06ea00841888315069a004c5ce809100da01540374013805a0084188834d00c6003401e8005185e06e418a8375009e019404c804100ce01ec02184e709c6011c0098c4317fa01440728cbf177e0fb41308016808700b4006803d0042010418a8067000a03440318c2f0372010c1d4845280f70104031809103a62802033c02d10da14ec13480708043003401e80650086010419980670042050c03d406780c60034199804300ca00f4002825503720cbc016808700ce021411a824100f60fb452c85670a2214ec1d4831706962cca042c08700ce01940488063001a0ccc021803d000a09540dc832f06ea013c04c802d008201a4334816904ba036461380d7016a04dc04285530ace093429c82cf05aa0ae2042c03d000a018c1998255037202640208239046601ec13e8263010a31ec29c85e1156a172a043c063001a0ccc021803d000a09540dc832f06ea02640168041148e17d403480870126093407f81688127018c11c88ab11ce066c0c140878aa6062c126404f80ca010c00682dd007a013c199807b0b8e270203dc03d000a052413889c500c601ec4dd80dd12f901ee0118938809f003401e80050aaa010c04c8063044206e4027804707560034031803d000a270404985db08a5013e032802d001a00f42aa809900da0244188834d06960014031822103720c5416e80430082050c1f985cd0b8e1a2c009807b00e227f4150800500c601040438403081610cc2a480b9009d01ee03181970176021a032c00d007a010c016806300820dd44f68b5503a6019418b831506960ccc197806907ee070403d4069870203a41d4406596aa018c00281b9008227b40e9837501360034016888d00360194199832f00ce0c341c0850d00d2134426b817707f2057a034c00500c6024c1ba83f706b2053451a83ec80cb0104016801b06ea0014021800d06220d2c032864b01420e041fb8068814313bc4e04065869601041ba89ed03822d54002806301a2019426a84d7030a01ee4bf89c3150a24ea032c34b008227b41ba809b000a01a403283f680d3018c0494065800a03441a680410196136c0ba405588f21eb2021c00d013200b40318237048e092c01e837500f6174c0a28043033601a4050831503fe0fda021c07b028a091c0168055111a010a02ac00d007a0384199806510b602dc03d85d30146001403181450372092c11b80990486091c07e81c106ea00b4020831706960fdc075805501ce038c08c8ca881cf24f4178893e81c701f43098637143e27744c18c0f139502de006803d00f605142e98375048e08dc01680b701c20ccc2b3850f0a76056418b80f106960fda05bc02d08fa01a418a407b801a00f40328247046e00b4031804701ce170403d847d163e066a03dc00d005a00f402380e700ca17040708333016d01961ba80e300f6019407040e7848e03c407383a481c3092c1238243046e026401680e1062902de12e8c4480f7019c071400d801a04f40068237050e22c4622400d805a0d741888333191a0a1c04c8063008202dc122800d0756040c08a807b0b4630d208ac35d191a00b41888333050e090431e82450132) (ReplayFast.packedGroup 6 0x5940ec8027112e0dbc0888ae7072a101401f83e08073000c4d08031000e2594005811b0c96272c01bc023030e00c2005c0230062007402489b100762b92001c00303b201841828063004600c400e800712ca23bc611860f14da32dc57d80351362271401b89d103a202a44f68ab1001500de0118031000e2594611860f14da32dc01b8039152a184c50f811b1702299c1c5838911da03ba001c8ed000e259412780230062046c61180fb14ce2e04305860f07120e2c30c8a6d182e32dc4d88035000600e401b89c5008227440e880a913da272c09c841304260412020c023006203ec00389651846183c5368c1713620dbc65b8003006a046c308861b0c1618643098a1f11da23a4127801d03b201143d5813902aa04141608047008101160e08499008901260038964808b008c022803180620164052807509e601ba018c06b00b201c402880a503b2009c0038063138a00c404b837503a229cc64a8a4700da012412689e704160b7410681ad09be28fc236868308e627ac0394031814a001c41781c101da078c018801680e301c403ac0a5146e00f2039c15d002d01c6052805103b2009c04f806f946e270202cc05901ea008c49b806b127e001c49381d9004e007c57d893b0c0218a432a8bff145209b400b8683127203dc4a14059804601ac064893b0152016449e406d846e2eaa035c1d9002a222c013894300d6033c1b182cb051d01ae00a893a80cb0d8c0ce4009991e008a003c0071392001c00489b880b3323c49f40098282005c02c8005000e00242fc89c480130024003893a80b3001c00483cb024e329407c89c4801302941ce800880ab272c05789cc80a3008402c823d11e5012e010805911e5003e1538ab8800f0f440a1837300c6332c02a800f000e01340248117007a07440fd83a914c61474025833d00a213c403382d700c9019e27184df069a11ac18b404b99960154024804d007a07ec1d485210a22298c0a181d114e60014025800700d61164152894300ce005c1888c83062901ae66580550092013401e81fb075214740e88a63001e001c278806b06220d34056806480d7332c01e814314e6001400b893900cf17e44de406582860f4408b8373151e04040c6811304ed015610781d100790146031804d066d010626682e2807f05fc5104015802a009c0678a37014a22ac0a8829312fd00560208051000a005401f806512cd00fe020801500a60b840ec805104fe04741368055043209d40c0803f00cd0156020826d05c201ac02a87e080d7010408e82e100a2001413f836702c6290c1698373010207144e340678ff609d43fe4019800a00f40988005007a00c41b383fd12e6019c6158311085210c421684bb067a013410d801880cf00141ca803c80a300140b5803c80372f3404a819f013a04340b7801a80831934341402d809a048a014c0fb17bd009624488f68047008c01280150d0600a4002855f002e0c7c0068395127100a6020802b031e003401e8395157a0e5c1c780171116157c1b18028804700940068387005a00940068395004600f2027c4470255008e012800d07320e441ca80410056063c00a86831372270446f8c470b8e2ad44af8c030c26287c00289bd00c625f41ba8023009e138c27780dd1375013e0028a25137900b65308016804b24540288025123200b400a868312260e7448185f9002e21dc43a804f03220cf2028c913004a246401680150d060e7448180c30bf2005c1ae887710ea245430e81fd02662b9c0198b1102f6015c05a8bae809f00543418913005a0e744818025123217e4304801680870e5433a402d9226009409d8017072a005434189130cea2472012c0150d0619344898363002a1a0c2d7802d193a241c01289091206046c0028b4f123500b6489836310ee21d448a82c9051d009643b80150d06244c48e84f90115008644b88d2802b008448989b9007a010455880050abe005c016837500c6003413f802505e60bbc55285c704b2097c1ef807100d6216c1dd830b014602240dd8137087609e400a4025807a00142af801700c6003413f80430b6e150c21d85c307de0f7c04683bb037e04dc3e780250501010e002855f002e018c006827f009e023413f83bb037e04dc021404f882e145a021c1730f9e009606681530f3500860108abd008200341ca802b072e0e3c00b818f0abe0d8c012888b00532db4147893a804b00341ca8017070e0302008c3630082063c1b78897189605940d98449002100860108919004a240c0908b9b04d622cc5694025804216b40108919092e00944838ad3023a06ac50f861300fa2f9c48140258042246413f8141024e020c1628017120606f4432841f02f1008643b8875000a0d8c0108025014e0dbc0ce402592120084002891b038a12640a0816b002e052c4814021800a246c1b1887710ea241c08e80211212283448a8a1f06e60f14309817702a22c244814021800a029c1b7890706c609fc56981630042240c0d880a50ef50086002891b19ba287c3098aa2802f00844ba8017004a266c55e838f072e243402788bf117a2ad40334025804225d401289310086256408d8029000a069c0dc80d5133e266c00b81330ebe02ac34989a50bfe05b2010c02100a22562010c063121a007c012801718a6266c4988063121a046c575860f14da184c31188bf117a)) (q (ReplayFast.packedGroup 5 0x1540028c911365000e005802300a6012c0098363006e0014417868d06de001c010803315ce18241ca821b0966017c00140138026002c011805300960dbc02685f50d1a001c0108055002e006400d805d0d05006e019821b032202c200cc023127a2fac54840138302008a005c00b157a008c00f801500aa005c573806b082200a2005c0cf0016008c0358013007e012420c80de802726f401189bb083221ec31186071571002e02a801b002d00264d580078012002c003801d002a011401c8bee8013002c003801d002a015400b804500860182003c3190026008c0298071000e0d845878411007601ac004401380e601c40038319007a008c0298033004a04bc17389c1003201b403784ef0026013c01880f30122056a012c07300e2001c01e80190632236c4e0806f09de004c0128031009f128c027403186c207f400c806d06ea00cc5f6823b185e019c1e6805715fa023c0e98068804b018c01240078046002c00380c51281001e01180530096291c03980cf0302001c3b3803104ca1d6a039c07115ce1044011803b084101c600b8055002a005c02a800b0046284c3008629000a28344a04009803e002200dc01904a9000e001801a805b000c01640138006004a037c003020d01b6001812880d7000c0694063800617b2030c003130901660018c5680ab000c09d4051800628aa025c003015501260018982808f000c4ba4045800625f2020c00312a100fe00189808073000c0db4035800625ea018c00303310076001892a80132cb421240078372000e00180050012012c1b9803d03b2009c00382b300c6017c087400780060014004803d0062001c00b801d070a25a200ec003000a002400b804b007a0764013801d00721a0a00ec009006201dc003865106e6008c00e807f0c26182c3078a1f0c3229b40238035196d00e61b1828f0592115a01bc33f06de30842e8882f0d1a07dc0ab40098006001c4b08009133a00140188023138e238c01e862d0d0618bc04584f7138500264718003000a00f40ec8027006201dc00382e916ca256c01b89c2800700e40108031000601dc01f80f9035e17e400b803d009a00c40018077015e076401389d50012015419680c6807f00c400185f9002e00fc08d803903b2009c02089ad13562e6c136868301ee26d2020c031000617e400b864b008200244dd40418062000c011801d007e046c03c85f9002e192c3098677007200840ec8027008a00cc0204045800600244e1404186ba0f140be861d0922036a01fc003006201dc0578039000e25844b3895d015200244b140398062002e05e8022800700e401e89c5078a002c00189a106ba) (q (ReplayFast.packedGroup 3 0x9a001c00300961a34005801700aa00341b1800506de001c010806500a200b409a81f7051e0e7c164812d16d9000e005801700aa0afc001400d8016005c06780548007001401e8003000e0084006802b06620e5c1c782c90021003e10d802301f600bc02d88868017000c3258aa90079000e00180071356000c007800b0046014c02c81c1008a28c44dd400f801624f400e8007126e008c0298189009620bc0e0800e8007000c0138013008e01541b18007004200d41b7819d008200fc00582170039004e0018007006a22bc57384110016007403586208007008c029800314ea008c0038003135e062400589371332) (ReplayFast.packedGroup 1 0x3000e00d40008937052a008a000c007000600d4011801500aa005c00080090007002c00b8055000a00540014005801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18799 : (runProg 6 (evenMask 217) (s18799,get4 s18799 0) p18799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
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
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h18 h21 h22 h36 h38 h44 h48 h56 h71 h74 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u47 := (R u48 (R u44 (R u16 Z2442 16) 44) 48)
  have u46 := (R u48 (R u44 (R u16 Z2448 16) 44) 48)
  have u40 := (R u48 (R u44 (R u16 Z2453 16) 44) 48)
  have u64 := (R u48 (R u44 (R u16 Z2454 16) 44) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s18799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5321 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1245,(R u57 Z2490 57),Z3352⟩,⟨⟨Z287,Z6062,Z287,Z287⟩,Z1501,Z2690,Z3835⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z6700 u64 64),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2910 u104 104),(R Z4368 u22 22)⟩,⟨⟨(R u18 Z1001 18),(R (R Z7663 u40 40) u104 104),(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R u121 Z2106 121),(R u121 Z3144 121),(R (R Z4807 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5363 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1330 u10 10),(R u18 Z2561 18),Z3491⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z6285,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,Z1531,(R u101 Z2734 101),Z3883⟩,⟨⟨(R u16 Z685 16),(R (R Z6873 u46 46) u64 64),(R u16 Z685 16),(R u16 Z685 16)⟩,Z1811,(R u121 Z2942 121),Z4544⟩,⟨⟨Z1040,(R (R Z7745 u40 40) u104 104),Z1040,Z1040⟩,Z2209,Z3197,(R Z4958 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5441 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u91 Z1387 91),Z2606,Z3575⟩,⟨⟨(R u74 Z492 74),(R Z6546 u46 46),(R u74 Z492 74),(R u74 Z492 74)⟩,(R u27 Z1554 27),Z2802,Z4112⟩,⟨⟨(R u71 Z764 71),(R (R Z7014 u40 40) u104 104),(R u71 Z764 71),(R u71 Z764 71)⟩,(R u37 Z1880 37),(R u121 Z2977 121),Z4676⟩,⟨⟨Z1148,(R (R (R (R Z7807 u40 40) u46 46) u64 64) u104 104),Z1148,Z1148⟩,Z2276,(R (R Z3234 u47 47) u64 64),Z5083⟩⟩,⟨⟨⟨Z178,Z5720,Z178,Z178⟩,(R u91 Z1426 91),Z2651,Z3649⟩,⟨⟨(R u91 Z541 91),(R (R (R Z6610 u40 40) u47 47) u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u16 Z1620 16),Z2855,Z4292⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R (R Z7372 u40 40) u47 47) u104 104),(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,(R u101 Z1938 101),(R Z3099 u108 108),(R Z4759 u8 8)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z2376 u112 112),Z3301,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5334,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1250,(R u121 Z2525 121),Z3359⟩,⟨⟨(R Z297 u69 69),(R (R Z6071 u40 40) u104 104),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1507,Z2696,Z3859⟩,⟨⟨(R Z642 u5 5),(R (R Z6821 u40 40) u104 104),(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R Z1735 u36 36) u38 38),(R u57 Z2929 57),Z4440⟩,⟨⟨Z1008,(R (R Z7689 u40 40) u104 104),Z1008,Z1008⟩,(R u44 Z2119 44),Z3158,(R (R Z4812 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5376 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1367 27),Z2573,Z3519⟩,⟨⟨Z391,(R (R Z6463 u40 40) u104 104),Z391,Z391⟩,Z1538,Z2753,(R Z4008 u8 8)⟩,⟨⟨Z705,(R Z6926 u46 46),Z705,Z705⟩,Z1815,Z2946,(R Z4572 u36 36)⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z7764,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,(R Z2220 u108 108),Z3201,Z4996⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5462 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u91 Z1391 91),Z2623,Z3603⟩,⟨⟨(R u74 Z499 74),Z6554,(R u74 Z499 74),(R u74 Z499 74)⟩,(R u27 Z1571 27),Z2806,(R Z4152 u36 36)⟩,⟨⟨(R Z773 u80 80),(R Z7025 u46 46),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u101 Z1890 101),(R u121 Z2981 121),Z4692⟩,⟨⟨(R u21 Z1163 21),(R (R (R (R Z7811 u40 40) u47 47) u64 64) u104 104),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u101 Z2310 101),Z3246,(R Z5088 u22 22)⟩⟩,⟨⟨⟨Z186,(R Z5774 u36 36),Z186,Z186⟩,(R u91 Z1430 91),Z2674,Z3780⟩,⟨⟨(R u91 Z550 91),(R (R Z6617 u40 40) u104 104),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1643,Z2886,Z4308⟩,⟨⟨(R u91 Z967 91),(R (R (R Z7376 u40 40) u64 64) u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1970 37),(R Z3103 u108 108),(R Z4786 u8 8)⟩,⟨Z1231,Z2380,(R Z3311 u112 112),(R Z5154 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5341,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 (R u27 Z1258 27) 57),Z2541,Z3376⟩,⟨⟨(R u71 Z334 71),Z6094,(R u71 Z334 71),(R u71 Z334 71)⟩,Z1516,Z2700,Z3866⟩,⟨⟨(R Z665 u69 69),(R (R Z6848 u40 40) u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1760,(R u121 Z2933 121),Z4468⟩,⟨⟨Z1032,(R (R Z7708 u40 40) u104 104),Z1032,Z1032⟩,(R u74 Z2152 74),Z3186,(R Z4850 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5380 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1378 91),Z2584,Z3545⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z6502 u40 40) u104 104),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1543,Z2781,(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u74 Z715 74),(R (R Z6993 u40 40) u104 104),(R u74 Z715 74),(R u74 Z715 74)⟩,Z1854,(R u57 Z2951 57),(R Z4588 u36 36)⟩,⟨⟨Z1137,(R (R Z7773 u40 40) u104 104),Z1137,Z1137⟩,(R u44 Z2227 44),Z3205,(R Z5047 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1398 27),Z2632,Z3620⟩,⟨⟨(R u74 Z504 74),(R (R Z6570 u40 40) u104 104),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u91 Z1586 91),Z2836,(R Z4176 u56 56)⟩,⟨⟨(R u48 (R u16 Z793 16) 48),(R (R Z7335 u40 40) u104 104),(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,(R u101 Z1895 101),(R u57 (R u27 Z3014 27) 57),(R Z4712 u56 56)⟩,⟨⟨(R u71 Z1184 71),(R (R Z7815 u40 40) u104 104),(R u71 Z1184 71),(R u71 Z1184 71)⟩,(R u101 Z2317 101),Z3258,(R (R Z5092 u22 22) u36 36)⟩⟩,⟨⟨⟨Z191,(R (R Z5783 u36 36) u56 56),Z191,Z191⟩,(R u21 Z1467 21),Z2680,Z3799⟩,⟨⟨(R u91 Z558 91),(R (R Z6622 u40 40) u104 104),(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z1655 u80 80),Z2892,(R Z4324 u22 22)⟩,⟨⟨(R u91 Z977 91),(R (R Z7387 u46 46) u64 64),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1998 101),(R u57 Z3118 57),(R Z4793 u8 8)⟩,⟨Z1237,Z2424,(R Z3315 u112 112),(R Z5187 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5352,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 (R u91 Z1293 91) 121),(R u18 Z2554 18),Z3441⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R (R Z6262 u40 40) u104 104),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,(R Z1525 u22 22),(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨⟨Z671,(R (R Z6860 u40 40) u104 104),Z671,Z671⟩,Z1765,(R u121 Z2938 121),(R Z4516 u36 36)⟩,⟨⟨(R Z1036 u82 82),(R (R Z7733 u40 40) u104 104),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u74 Z2163 74),Z3193,(R Z4891 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5421 u22 22) u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z1382 91),(R Z2592 u82 82),Z3563⟩,⟨⟨(R u74 Z486 74),Z6536,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1548,Z2794,Z4088⟩,⟨⟨Z724,(R (R (R Z7010 u40 40) u46 46) u104 104),Z724,Z724⟩,(R Z1867 u104 104),(R u121 Z2973 121),Z4612⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R (R (R Z7803 u40 40) u46 46) u47 47) u104 104),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u48 (R u44 Z2235 44) 48),Z3209,Z5076⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5485 u22 22),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u91 Z1421 91),Z2644,Z3639⟩,⟨⟨(R u74 Z509 74),(R (R (R Z6605 u40 40) u46 46) u104 104),(R u74 Z509 74),(R u74 Z509 74)⟩,(R u91 Z1596 91),Z2845,(R Z4256 u22 22)⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z7354 u40 40) u104 104),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,(R u101 Z1901 101),(R u121 (R u91 Z3041 91) 121),(R Z4735 u8 8)⟩,⟨⟨Z1201,(R Z7850 u64 64),Z1201,Z1201⟩,Z2361,Z3294,(R Z5099 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6014,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1496,Z2686,Z3817⟩,⟨⟨(R u16 Z582 16),(R (R Z6656 u46 46) u47 47),(R u16 Z582 16),(R u16 Z582 16)⟩,(R u37 (R u1 Z1666 1) 37),Z2900,(R Z4352 u22 22)⟩,⟨⟨Z985,Z7650,Z985,Z985⟩,(R u57 Z2083 57),(R u121 Z3137 121),(R Z4797 u8 8)⟩,⟨Z1241,(R Z2431 u112 112),Z3322,(R Z5314 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5323 u22 22) u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1247,(R u121 Z2516 121),Z3353⟩,⟨⟨(R Z294 u69 69),Z6064,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1503,Z2692,Z3841⟩,⟨⟨Z637,(R (R Z6723 u40 40) u104 104),Z637,Z637⟩,(R u101 (R u65 Z1704 65) 101),(R Z2911 u104 104),Z4404⟩,⟨⟨(R u18 Z1002 18),(R (R Z7664 u40 40) u104 104),(R u18 Z1002 18),(R u18 Z1002 18)⟩,(R u121 Z2109 121),(R u121 Z3149 121),(R (R (R Z4809 u8 8) u22 22) u56 56)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5364,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,(R u74 Z1345 74),Z2562,Z3495⟩,⟨⟨(R u71 Z380 71),Z6454,(R u71 Z380 71),(R u71 Z380 71)⟩,Z1533,(R u101 Z2738 101),(R Z3976 u8 8)⟩,⟨⟨(R u74 Z702 74),(R Z6880 u64 64),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1812,(R u121 Z2943 121),Z4552⟩,⟨⟨(R Z1041 u82 82),(R (R Z7746 u40 40) u104 104),(R Z1041 u82 82),(R Z1041 u82 82)⟩,Z2214,Z3198,(R Z4963 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5443 u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1388 91),Z2613,Z3579⟩,⟨⟨(R u74 Z496 74),(R Z6548 u46 46),(R u74 Z496 74),(R u74 Z496 74)⟩,(R u27 Z1558 27),Z2803,Z4120⟩,⟨⟨(R u71 Z765 71),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u71 Z765 71),(R u71 Z765 71)⟩,(R u37 Z1885 37),(R u121 Z2978 121),(R Z4680 u56 56)⟩,⟨⟨(R u21 Z1149 21),(R (R (R Z7808 u40 40) u47 47) u104 104),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u37 Z2294 37),Z3239,(R Z5084 u56 56)⟩⟩,⟨⟨⟨Z183,(R Z5721 u56 56),Z183,Z183⟩,(R u91 Z1427 91),Z2656,Z3661⟩,⟨⟨(R u91 Z544 91),(R (R (R Z6612 u40 40) u47 47) u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,(R Z1628 u64 64),Z2856,Z4296⟩,⟨⟨Z936,(R (R Z7373 u40 40) u104 104),Z936,Z936⟩,(R u101 Z1939 101),Z3100,(R Z4762 u8 8)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z2377 u112 112),Z3303,(R Z5128 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5335,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1251,(R u121 Z2529 121),Z3372⟩,⟨⟨(R Z298 u69 69),(R (R Z6072 u40 40) u104 104),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1510,Z2697,Z3860⟩,⟨⟨(R Z643 u5 5),(R (R Z6831 u40 40) u104 104),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1749,(R u121 Z2930 121),Z4452⟩,⟨⟨Z1021,(R (R Z7697 u40 40) u104 104),Z1021,Z1021⟩,(R u44 Z2131 44),(R (R Z3179 u46 46) u64 64),(R Z4815 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5377 u36 36),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u27 Z1368 27),Z2578,Z3521⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z6464 u40 40) u104 104),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1539,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z706,(R (R Z6974 u40 40) u104 104),Z706,Z706⟩,Z1817,(R u57 Z2947 57),(R (R Z4576 u36 36) u56 56)⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R (R Z7770 u40 40) u46 46) u104 104),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,(R Z2221 u108 108),Z3202,Z5021⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5465 u22 22) u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u91 Z1392 91),Z2626,Z3613⟩,⟨⟨(R u74 Z500 74),Z6556,(R u74 Z500 74),(R u74 Z500 74)⟩,(R u91 Z1580 91),Z2824,Z4156⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(R Z7029 u47 47),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,(R u101 Z1891 101),(R u121 Z2982 121),(R Z4696 u56 56)⟩,⟨⟨(R Z1173 u7 7),(R (R Z7812 u40 40) u104 104),(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R u101 Z2311 101),Z3247,(R Z5089 u22 22)⟩⟩,⟨⟨⟨Z188,(R (R Z5775 u36 36) u56 56),Z188,Z188⟩,Z1447,Z2676,Z3784⟩,⟨⟨(R u91 Z554 91),(R (R Z6618 u40 40) u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1647,Z2887,Z4312⟩,⟨⟨(R u91 Z970 91),(R Z7384 u46 46),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1995 101),Z3105,(R Z4787 u8 8)⟩,⟨Z1234,(R Z2381 u112 112),Z3312,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5349,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 (R u27 Z1267 27) 57),Z2544,Z3378⟩,⟨⟨(R u71 Z335 71),Z6096,(R u71 Z335 71),(R u71 Z335 71)⟩,Z1519,(R u37 Z2703 37),Z3868⟩,⟨⟨(R Z666 u69 69),(R (R (R Z6857 u40 40) u46 46) u104 104),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1761,(R u121 Z2934 121),Z4496⟩,⟨⟨Z1033,(R (R Z7709 u40 40) u104 104),Z1033,Z1033⟩,Z2160,Z3187,(R Z4851 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5415,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u91 Z1379 91),(R Z2589 u82 82),Z3546⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z6503 u40 40) u104 104),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1544,Z2784,(R Z4040 u8 8)⟩,⟨⟨(R u74 Z716 74),(R Z6995 u46 46),(R u74 Z716 74),(R u74 Z716 74)⟩,Z1860,(R u57 Z2952 57),Z4592⟩,⟨⟨Z1141,(R (R Z7774 u40 40) u104 104),Z1141,Z1141⟩,(R u48 (R u44 Z2229 44) 48),Z3206,(R Z5053 u56 56)⟩⟩,⟨⟨⟨Z141,(R (R Z5470 u22 22) u36 36),Z141,Z141⟩,(R u27 Z1399 27),Z2639,Z3632⟩,⟨⟨(R u74 Z506 74),(R (R Z6572 u40 40) u104 104),(R u74 Z506 74),(R u74 Z506 74)⟩,(R u91 Z1590 91),Z2837,Z4180⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z7337 u46 46),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,(R u101 Z1896 101),(R u121 (R u91 Z3029 91) 121),(R Z4716 u56 56)⟩,⟨⟨(R u71 Z1193 71),(R (R (R Z7816 u40 40) u64 64) u104 104),(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R u101 Z2320 101),Z3259,(R Z5093 u22 22)⟩⟩,⟨⟨⟨Z192,Z5793,Z192,Z192⟩,Z1483,Z2683,Z3810⟩,⟨⟨Z560,(R (R Z6624 u40 40) u104 104),Z560,Z560⟩,(R Z1656 u80 80),Z2894,(R Z4328 u22 22)⟩,⟨⟨(R u91 Z979 91),(R (R Z7635 u40 40) u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 (R u71 Z1999 71) 101),(R u57 Z3124 57),(R Z4794 u8 8)⟩,⟨Z1238,Z2427,(R Z3316 u112 112),Z5195⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5353 u36 36),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 (R u91 Z1295 91) 121),(R u18 Z2557 18),Z3472⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R (R Z6264 u40 40) u104 104),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,(R Z1526 u22 22),(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨⟨(R u16 Z673 16),(R (R Z6861 u40 40) u104 104),(R u16 Z673 16),(R u16 Z673 16)⟩,(R Z1787 u36 36),(R u121 Z2939 121),Z4532⟩,⟨⟨(R Z1037 u82 82),(R (R (R Z7742 u40 40) u46 46) u104 104),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R Z2164 u108 108),Z3194,(R Z4906 u22 22)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5431 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1383 91),(R Z2593 u82 82),Z3564⟩,⟨⟨(R u74 Z488 74),(R (R Z6537 u40 40) u104 104),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1549,Z2797,Z4092⟩,⟨⟨(R u16 Z725 16),(R (R (R Z7011 u40 40) u47 47) u104 104),(R u16 Z725 16),(R u16 Z725 16)⟩,(R Z1868 u108 108),(R u121 Z2974 121),Z4628⟩,⟨⟨(R Z1145 u85 85),(R (R (R Z7804 u40 40) u46 46) u104 104),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u48 (R u44 Z2236 44) 48),Z3210,Z5077⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5494 u22 22),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R u91 Z1423 91),Z2646,Z3641⟩,⟨⟨(R u74 Z510 74),(R (R (R Z6606 u40 40) u46 46) u104 104),(R u74 Z510 74),(R u74 Z510 74)⟩,(R u91 Z1597 91),Z2850,Z4260⟩,⟨⟨(R u18 Z898 18),(R Z7356 u46 46),(R u18 Z898 18),(R u18 Z898 18)⟩,(R u101 (R Z1904 u69 69) 101),(R Z3074 u64 64),(R (R Z4736 u8 8) u22 22)⟩,⟨⟨Z1206,(R Z7851 u64 64),Z1206,Z1206⟩,Z2365,Z3295,(R Z5100 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z6016,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,(R Z1498 u85 85),Z2687,Z3820⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z6660 u46 46),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,(R u37 (R u1 Z1672 1) 37),Z2903,(R (R Z4356 u22 22) u56 56)⟩,⟨⟨Z989,(R (R Z7652 u40 40) u104 104),Z989,Z989⟩,(R u121 Z2093 121),(R u121 Z3138 121),(R (R Z4801 u8 8) u22 22)⟩,⟨Z1242,(R Z2432 u112 112),Z3326,(R Z5315 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R Z5324 u22 22),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1248,(R u121 Z2519 121),Z3355⟩,⟨⟨(R Z295 u69 69),(R (R Z6069 u40 40) u104 104),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1504,Z2693,Z3854⟩,⟨⟨(R Z639 u5 5),(R Z6730 u64 64),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1712,(R u57 Z2918 57),(R Z4408 u56 56)⟩,⟨⟨(R u18 Z1003 18),(R (R (R Z7666 u40 40) u64 64) u104 104),(R u18 Z1003 18),(R u18 Z1003 18)⟩,Z2112,(R u121 Z3150 121),(R (R Z4810 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5370,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u74 Z1352 74),Z2568,Z3496⟩,⟨⟨(R u71 Z382 71),(R (R Z6461 u40 40) u104 104),(R u71 Z382 71),(R u71 Z382 71)⟩,Z1534,(R u101 Z2740 101),(R Z3988 u8 8)⟩,⟨⟨(R u74 Z703 74),(R Z6882 u64 64),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1813,(R u121 Z2944 121),(R Z4556 u36 36)⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R (R Z7747 u40 40) u64 64) u104 104),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,(R Z2217 u108 108),Z3199,(R Z4975 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5452 u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1389 91),Z2616,Z3599⟩,⟨⟨(R u74 Z497 74),(R Z6550 u47 47),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u27 Z1560 27),Z2804,(R Z4132 u22 22)⟩,⟨⟨(R u71 Z768 71),(R Z7023 u46 46),(R u71 Z768 71),(R u71 Z768 71)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z2979 121),Z4684⟩,⟨⟨(R u21 Z1152 21),(R (R (R Z7809 u40 40) u47 47) u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u101 Z2304 101),Z3240,Z5085⟩⟩,⟨⟨⟨Z184,Z5727,Z184,Z184⟩,(R u91 Z1428 91),Z2662,Z3668⟩,⟨⟨(R u91 Z546 91),(R (R Z6614 u40 40) u104 104),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1636,Z2857,(R Z4300 u56 56)⟩,⟨⟨(R u27 Z945 27),(R (R Z7374 u40 40) u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1940 101),(R Z3101 u108 108),(R Z4765 u8 8)⟩,⟨Z1228,(R Z2378 u112 112),Z3305,(R Z5134 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5337,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1252,(R u121 Z2532 121),Z3373⟩,⟨⟨(R u71 Z331 71),(R Z6078 u46 46),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1512,Z2698,Z3861⟩,⟨⟨Z645,(R (R Z6840 u40 40) u104 104),Z645,Z645⟩,Z1750,(R u121 Z2931 121),(R Z4456 u56 56)⟩,⟨⟨Z1022,(R (R (R Z7706 u40 40) u46 46) u104 104),Z1022,Z1022⟩,Z2148,(R Z3180 u64 64),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5378 u36 36) u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z1371 27),Z2579,Z3524⟩,⟨⟨Z406,Z6494,Z406,Z406⟩,Z1540,(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z4016 u8 8)⟩,⟨⟨Z707,(R Z6976 u46 46),Z707,Z707⟩,Z1847,(R u57 Z2948 57),(R Z4580 u36 36)⟩,⟨⟨Z1135,(R (R (R Z7771 u40 40) u47 47) u104 104),Z1135,Z1135⟩,(R u48 (R u44 Z2224 44) 48),Z3203,Z5026⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5467 u22 22) u36 36),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u91 Z1393 91),Z2627,Z3614⟩,⟨⟨(R u74 Z501 74),Z6562,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u91 Z1584 91),(R Z2829 u56 56),Z4160⟩,⟨⟨(R u16 Z783 16),Z7034,(R u16 Z783 16),(R u16 Z783 16)⟩,(R u101 Z1892 101),(R u57 (R u27 Z3003 27) 57),Z4700⟩,⟨⟨(R u71 Z1180 71),(R (R Z7813 u40 40) u104 104),(R u71 Z1180 71),(R u71 Z1180 71)⟩,(R u101 Z2313 101),Z3251,(R Z5090 u22 22)⟩⟩,⟨⟨⟨Z189,(R Z5776 u36 36),Z189,Z189⟩,(R u21 Z1455 21),Z2677,Z3786⟩,⟨⟨(R u91 Z555 91),(R (R Z6619 u40 40) u104 104),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1650,Z2889,(R Z4316 u22 22)⟩,⟨⟨(R u91 Z971 91),(R Z7385 u46 46),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1996 101),(R u57 Z3106 57),(R Z4788 u8 8)⟩,⟨Z1235,Z2420,(R Z3313 u112 112),Z5180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5350,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1270 27) 57),(R u18 Z2551 18),Z3380⟩,⟨⟨(R u71 Z343 71),Z6256,(R u71 Z343 71),(R u71 Z343 71)⟩,(R Z1521 u22 22),(R u37 Z2706 37),Z3873⟩,⟨⟨(R Z669 u69 69),(R (R (R Z6858 u40 40) u47 47) u104 104),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1762,(R u121 Z2935 121),(R Z4500 u56 56)⟩,⟨⟨Z1034,(R (R Z7710 u40 40) u104 104),Z1034,Z1034⟩,(R u74 Z2161 74),Z3188,(R Z4856 u8 8)⟩⟩,⟨⟨⟨Z88,Z5416,Z88,Z88⟩,(R u91 Z1380 91),(R Z2590 u82 82),Z3547⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z6504 u40 40) u104 104),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1546,Z2788,(R Z4064 u22 22)⟩,⟨⟨Z717,(R Z7000 u64 64),Z717,Z717⟩,(R (R Z1865 u104 104) u108 108),(R u57 Z2953 57),Z4600⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R (R Z7775 u40 40) u64 64) u104 104),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u48 (R u44 Z2230 44) 48),Z3207,(R Z5073 u22 22)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5473 u22 22),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u27 Z1401 27),Z2641,Z3633⟩,⟨⟨(R u74 Z507 74),(R Z6598 u64 64),(R u74 Z507 74),(R u74 Z507 74)⟩,(R u91 Z1591 91),Z2839,Z4188⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z7345 u40 40) u104 104),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,(R u101 Z1898 101),(R u121 (R u91 Z3038 91) 121),(R Z4720 u56 56)⟩,⟨⟨(R u71 Z1194 71),(R (R (R Z7817 u40 40) u64 64) u104 104),(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R u101 Z2322 101),Z3260,(R Z5096 u22 22)⟩⟩,⟨⟨⟨Z193,(R (R Z5998 u40 40) u104 104),Z193,Z193⟩,(R Z1494 u85 85),Z2684,Z3813⟩,⟨⟨Z565,(R (R (R Z6626 u40 40) u64 64) u104 104),Z565,Z565⟩,(R Z1657 u80 80),Z2896,(R (R Z4332 u22 22) u36 36)⟩,⟨⟨(R u91 Z980 91),(R (R Z7644 u40 40) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 (R u71 Z2000 71) 101),(R u121 Z3132 121),(R (R Z4795 u8 8) u56 56)⟩,⟨Z1239,(R Z2429 u112 112),Z3317,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5357,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 (R u91 Z1296 91) 121),(R u18 Z2559 18),Z3488⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z6272 u46 46),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,Z1527,(R u101 Z2729 101),Z3881⟩,⟨⟨(R u16 Z674 16),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u16 Z674 16),(R u16 Z674 16)⟩,(R Z1788 u36 36),(R u121 Z2940 121),Z4536⟩,⟨⟨(R Z1038 u82 82),(R (R (R Z7743 u40 40) u47 47) u104 104),(R Z1038 u82 82),(R Z1038 u82 82)⟩,Z2170,Z3195,(R Z4948 u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5432 u22 22),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z1384 91),Z2594,Z3572⟩,⟨⟨(R u74 Z489 74),(R (R Z6538 u40 40) u104 104),(R u74 Z489 74),(R u74 Z489 74)⟩,Z1550,Z2800,Z4104⟩,⟨⟨(R u16 Z727 16),(R (R Z7012 u40 40) u104 104),(R u16 Z727 16),(R u16 Z727 16)⟩,(R (R Z1869 u104 104) u108 108),(R u121 Z2975 121),(R Z4636 u56 56)⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R (R Z7805 u40 40) u46 46) u104 104),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R u44 Z2239 44),Z3211,(R Z5078 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5496 u22 22),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u91 Z1424 91),Z2647,Z3642⟩,⟨⟨(R u74 Z511 74),(R (R (R Z6607 u40 40) u46 46) u104 104),(R u74 Z511 74),(R u74 Z511 74)⟩,(R u91 Z1598 91),Z2853,Z4272⟩,⟨⟨(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R Z7362 u40 40) u104 104),(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,(R u101 Z1936 101),Z3089,(R Z4752 u8 8)⟩,⟨(R (R Z1222 u8 8) u22 22),Z2374,Z3297,(R Z5101 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z6026 u64 64),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,(R Z1499 u85 85),Z2688,Z3823⟩,⟨⟨(R u74 Z593 74),(R Z6664 u46 46),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2906 u104 104),(R Z4360 u22 22)⟩,⟨⟨(R u18 Z990 18),(R (R (R Z7661 u40 40) u46 46) u104 104),(R u18 Z990 18),(R u18 Z990 18)⟩,(R u121 Z2096 121),(R u121 Z3142 121),(R (R (R Z4803 u8 8) u22 22) u36 36)⟩,⟨Z1243,(R Z2433 u112 112),Z3341,(R Z5316 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5327,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1249,(R u121 Z2523 121),Z3357⟩,⟨⟨(R Z296 u69 69),(R (R Z6070 u40 40) u104 104),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1506,Z2695,Z3858⟩,⟨⟨(R Z640 u5 5),(R (R Z6771 u40 40) u104 104),(R Z640 u5 5),(R Z640 u5 5)⟩,(R (R Z1734 u36 36) u38 38),(R u57 Z2925 57),(R Z4432 u36 36)⟩,⟨⟨(R u18 Z1005 18),(R Z7674 u46 46),(R u18 Z1005 18),(R u18 Z1005 18)⟩,Z2117,Z3155,(R (R Z4811 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z5371,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R Z1355 u82 82),Z2570,Z3517⟩,⟨⟨(R u71 Z385 71),(R (R Z6462 u40 40) u104 104),(R u71 Z385 71),(R u71 Z385 71)⟩,Z1537,(R Z2748 u85 85),(R (R Z3992 u8 8) u22 22)⟩,⟨⟨(R u74 Z704 74),(R (R Z6924 u40 40) u104 104),(R u74 Z704 74),(R u74 Z704 74)⟩,Z1814,(R u121 Z2945 121),(R Z4560 u36 36)⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R Z7755 u46 46),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,(R Z2219 u108 108),Z3200,Z4979⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5454 u22 22) u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1390 91),Z2621,Z3602⟩,⟨⟨(R u74 Z498 74),(R Z6552 u47 47),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u27 Z1566 27),Z2805,Z4148⟩,⟨⟨(R u71 Z770 71),(R Z7024 u46 46),(R u71 Z770 71),(R u71 Z770 71)⟩,(R u101 Z1889 101),(R u121 Z2980 121),Z4688⟩,⟨⟨(R u21 Z1161 21),(R (R (R Z7810 u40 40) u47 47) u104 104),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u101 Z2307 101),Z3245,Z5086⟩⟩,⟨⟨⟨Z185,(R Z5747 u56 56),Z185,Z185⟩,(R u91 Z1429 91),(R (R Z2670 u36 36) u56 56),Z3756⟩,⟨⟨(R u91 Z548 91),(R (R Z6616 u40 40) u104 104),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1641,Z2858,Z4304⟩,⟨⟨(R u27 Z954 27),(R (R Z7375 u40 40) u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1941 101),(R Z3102 u108 108),(R (R Z4784 u8 8) u22 22)⟩,⟨Z1230,(R Z2379 u112 112),Z3308,(R Z5151 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5340,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1253,Z2537,Z3375⟩,⟨⟨(R u71 Z332 71),(R Z6080 u46 46),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1513,Z2699,Z3862⟩,⟨⟨Z648,(R Z6847 u64 64),Z648,Z648⟩,Z1752,(R u121 Z2932 121),Z4460⟩,⟨⟨Z1025,(R (R (R Z7707 u40 40) u47 47) u104 104),Z1025,Z1025⟩,(R u74 Z2150 74),(R (R Z3181 u46 46) u64 64),(R (R Z4849 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5379 u36 36),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u27 Z1377 27),Z2581,Z3538⟩,⟨⟨(R Z429 u10 10),(R (R Z6501 u40 40) u104 104),(R Z429 u10 10),(R Z429 u10 10)⟩,Z1542,(R (R Z2778 u22 22) u38 38),(R Z4020 u8 8)⟩,⟨⟨(R u74 Z714 74),(R (R Z6984 u40 40) u104 104),(R u74 Z714 74),(R u74 Z714 74)⟩,Z1848,(R u57 Z2950 57),(R Z4584 u36 36)⟩,⟨⟨Z1136,(R (R Z7772 u40 40) u104 104),Z1136,Z1136⟩,(R u44 Z2226 44),Z3204,Z5033⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5468 u22 22) u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1394,Z2630,Z3616⟩,⟨⟨(R u74 Z502 74),Z6564,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u91 Z1585 91),(R Z2830 u56 56),Z4172⟩,⟨⟨(R u16 Z789 16),(R Z7035 u64 64),(R u16 Z789 16),(R u16 Z789 16)⟩,(R u101 Z1894 101),(R u57 (R u27 Z3012 27) 57),Z4704⟩,⟨⟨(R u71 Z1182 71),(R (R (R Z7814 u40 40) u64 64) u104 104),(R u71 Z1182 71),(R u71 Z1182 71)⟩,(R u101 Z2316 101),Z3257,(R Z5091 u22 22)⟩⟩,⟨⟨⟨Z190,(R Z5780 u36 36),Z190,Z190⟩,(R u21 Z1461 21),Z2679,Z3789⟩,⟨⟨(R u91 Z557 91),(R (R Z6620 u40 40) u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1653 u80 80),Z2890,(R Z4320 u22 22)⟩,⟨⟨(R u91 Z973 91),(R Z7386 u46 46),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 (R u71 Z1997 71) 101),(R u57 Z3112 57),(R (R Z4789 u8 8) u36 36)⟩,⟨Z1236,Z2421,(R Z3314 u112 112),Z5184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5351,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 (R u91 Z1284 91) 121),Z2553,Z3403⟩,⟨⟨(R u71 Z346 71),(R (R Z6261 u40 40) u104 104),(R u71 Z346 71),(R u71 Z346 71)⟩,(R Z1524 u22 22),(R u37 (R u21 Z2710 21) 37),Z3874⟩,⟨⟨(R Z670 u69 69),(R (R Z6859 u40 40) u104 104),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1763,(R u121 Z2936 121),Z4504⟩,⟨⟨Z1035,(R (R (R Z7711 u40 40) u64 64) u104 104),Z1035,Z1035⟩,(R u74 Z2162 74),Z3192,(R Z4889 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5420 u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u91 Z1381 91),(R Z2591 u82 82),Z3550⟩,⟨⟨(R u65 Z447 65),Z6534,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1547,Z2792,(R Z4084 u36 36)⟩,⟨⟨(R Z721 u80 80),(R (R Z7001 u40 40) u104 104),(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z1866 u104 104) u108 108),(R u57 Z2954 57),(R Z4608 u56 56)⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z7786 u46 46) u64 64),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u44 Z2233 44),Z3208,Z5075⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5478 u22 22),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u27 Z1403 27),Z2642,Z3635⟩,⟨⟨(R u74 Z508 74),(R Z6600 u64 64),(R u74 Z508 74),(R u74 Z508 74)⟩,(R u91 Z1592 91),Z2841,Z4236⟩,⟨⟨(R u65 Z872 65),(R Z7347 u46 46),(R u65 Z872 65),(R u65 Z872 65)⟩,(R u101 Z1899 101),(R u121 (R u91 Z3040 91) 121),Z4724⟩,⟨⟨(R Z1196 u85 85),(R Z7837 u46 46),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2325,Z3291,(R (R Z5098 u22 22) u56 56)⟩⟩,⟨⟨⟨Z247,(R (R Z6000 u40 40) u104 104),Z247,Z247⟩,(R Z1495 u85 85),Z2685,Z3816⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,(R Z1658 u80 80),Z2898,(R Z4348 u22 22)⟩,⟨⟨(R u91 Z982 91),Z7648,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u57 Z2070 57),(R u121 Z3136 121),(R Z4796 u8 8)⟩,⟨Z1240,(R Z2430 u112 112),Z3321,(R Z5313 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5360,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,Z1307,(R u18 Z2560 18),Z3489⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z6277,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,Z1529,(R u101 Z2732 101),Z3882⟩,⟨⟨Z679,(R Z6870 u46 46),Z679,Z679⟩,Z1799,(R u121 Z2941 121),(R Z4540 u56 56)⟩,⟨⟨(R Z1039 u82 82),(R (R Z7744 u40 40) u104 104),(R Z1039 u82 82),(R Z1039 u82 82)⟩,Z2207,Z3196,(R Z4957 u22 22)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5433 u22 22) u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z1385 91),Z2600,Z3574⟩,⟨⟨(R u74 Z491 74),(R (R Z6540 u40 40) u104 104),(R u74 Z491 74),(R u74 Z491 74)⟩,Z1551,Z2801,(R Z4108 u56 56)⟩,⟨⟨(R u71 Z761 71),(R (R Z7013 u40 40) u104 104),(R u71 Z761 71),(R u71 Z761 71)⟩,(R (R Z1870 u104 104) u108 108),(R u121 Z2976 121),Z4640⟩,⟨⟨(R Z1147 u82 82),(R (R (R Z7806 u40 40) u46 46) u104 104),(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u48 (R u44 Z2242 44) 48),(R Z3233 u64 64),Z5082⟩⟩,⟨⟨⟨Z172,(R (R Z5505 u22 22) u56 56),Z172,Z172⟩,(R u91 Z1425 91),Z2649,Z3645⟩,⟨⟨(R u27 Z528 27),(R (R (R Z6608 u40 40) u46 46) u104 104),(R u27 Z528 27),(R u27 Z528 27)⟩,Z1606,Z2854,Z4284⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R (R Z7371 u40 40) u46 46) u104 104),(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,(R u101 Z1937 101),Z3096,(R (R Z4753 u8 8) u22 22)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z2375,Z3299,Z5104⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z6028 u64 64),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,Z1500,Z2689,Z3830⟩,⟨⟨(R u74 Z605 74),(R Z6698 u64 64),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2908 u104 104),(R Z4364 u22 22)⟩,⟨⟨(R u18 Z1000 18),(R (R (R Z7662 u40 40) u47 47) u104 104),(R u18 Z1000 18),(R u18 Z1000 18)⟩,(R u121 Z2102 121),(R u121 Z3143 121),(R (R Z4804 u8 8) u22 22)⟩,⟨Z1244,Z2434,Z3351,(R (R Z5317 u22 22) u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18799 ok18799)
