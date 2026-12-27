import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s32373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 125905692598437) (lf 1144031962760986710) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268019740704) (lf 1153019921904435236) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139104127590605) (lf 8191201133424225517600) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 163834346553378) (lf 7822257242551085383708) (lf 163834346553378) (lf 163834346553378)) (node (lf 7449862223) (lf 122057804071006) (lf 7449862223) (lf 7449862223)) (node (lf 8389566549) (lf 1044931877553176624) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642899) (lf 107215270019136) (lf 14429642899) (lf 14429642899)) (node (lf 12416622757) (lf 9371954901322555981888) (lf 12416622757) (lf 12416622757)) (node (lf 16980287693) (lf 891787500392595464) (lf 16980287693) (lf 16980287693)) (lf 141304224719085)) (node (node (lf 34636831121435) (lf 1144052856904466556) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723839311931) (lf 1044933529236733964) (lf 68723839311931) (lf 68723839311931)) (node (lf 128108474425509) (lf 1152998479011381260) (lf 128108474425509) (lf 128108474425509)) (lf 3293449))) (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 11342766215) (lf 8264925054926368129048) (lf 11342766215) (lf 11342766215)) (node (lf 141300197630113) (lf 1153019922709741616) (lf 141300197630113) (lf 141300197630113)) (node (lf 8657952877) (lf 8707863089876363362336) (lf 8657952877) (lf 8657952877))) (node (node (lf 918828892453707908) (lf 125357412974692) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062952877763625100) (lf 9372062967922403770396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376054867) (lf 6936606350433440595976) (lf 6376054867) (lf 6376054867)) (node (lf 991351) (lf 9445624781828193304636) (lf 991351) (lf 991351))) (node (node (lf 101715631349897) (lf 1116999922052169780) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023609) (lf 9150593983432754987092) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664186958) (lf 1152996279988371464) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 115457138711701987074490430)) (node (node (lf 53328528793625) (lf 1008892088102420508) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399599773) (lf 792718200235491354) (lf 103916399599773) (lf 103916399599773)) (node (lf 128108608643271) (lf 720660610156855322) (lf 128108608643271) (lf 128108608643271)) (lf 3178785))) (node (node (node (lf 1543577607) (lf 3457381) (lf 1543577607) (lf 1543577607)) (node (lf 57727649128457) (lf 8265096191712208519192) (lf 57727649128457) (lf 57727649128457)) (node (lf 1468220762757849094) (lf 1153024870713393212) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 8657903665) (lf 8560136017098110894116) (lf 8657903665) (lf 8657903665))) (node (node (lf 97316510998665) (lf 1026927927625547800) (lf 97316510998665) (lf 97316510998665)) (node (lf 1369129474381430824) (lf 837768498280611892) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8120885273) (lf 9445426594857286320136) (lf 8120885273) (lf 8120885273)) (node (lf 1121531563521933496) (lf 1044943972181082182) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 981871590655615122) (lf 1135014321366990912) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543145) (lf 846775145363636232) (lf 4362543145) (lf 4362543145)) (node (lf 8657838175) (lf 8707583855704349605900) (lf 8657838175) (lf 8657838175)) (lf 70926889590849)) (node (node (lf 123705863954577) (lf 1026913083681701928) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808193998979228) (lf 1112485875721568288) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66527500738601) (lf 8707709964190497603610) (lf 66527500738601) (lf 66527500738601)) (lf 3260715))) (node (node (node (lf 9740061028098481635332) (lf 3252619) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128105521160357) (lf 783720903631814684) (lf 128105521160357) (lf 128105521160357)) (node (lf 181426532859982) (lf 127550328799283) (lf 181426532859982) (lf 181426532859982)) (node (lf 2056439) (lf 9445777891021384646692) (lf 2056439) (lf 2056439))) (node (node (lf 14295474329) (lf 1116999920575774750) (lf 14295474329) (lf 14295474329)) (node (lf 864788446778294416) (lf 136352865026168) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 2056411) (lf 7305703361494888349704) (lf 2056411) (lf 2056411)) (node (lf 16846250171) (lf 1062977062656868432) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286299) (lf 1035945575126450262) (lf 1286299) (lf 1286299)) (node (lf 1531963) (lf 1112473779751305228) (lf 1531963) (lf 1531963)) (node (lf 6778806307) (lf 9445525676248111906828) (lf 6778806307) (lf 6778806307)) (lf 1157564759124410592)) (node (node (lf 6644080675) (lf 864790094165835828) (lf 6644080675) (lf 6644080675)) (node (lf 17114325179) (lf 1153019921635999776) (lf 17114325179) (lf 17114325179)) (node (lf 1925227) (lf 1153006175593021466) (lf 1925227) (lf 1925227)) (lf 3408183)))) (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 1035953268285292644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744829) (lf 1112492473865175088) (lf 141300197744829) (lf 141300197744829)) (node (lf 1135037413930598572) (lf 9445579730438756728864) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155085) (lf 107212853870620) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 8265006121918684200988) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 129749754937395) (lf 6107603027) (lf 6107603027)) (node (lf 7852433461) (lf 8707863098672456384560) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 136352529481848) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16443154597) (lf 1008923977697722454) (lf 16443154597) (lf 16443154597)) (node (lf 1135030266031145164) (lf 1062924286098538504) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 141304224653501)) (node (node (lf 122606352326811) (lf 1008889889079164952) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221977629) (lf 1062926485860220940) (lf 35738221977629) (lf 35738221977629)) (node (lf 134705812644005) (lf 9445732841830971326476) (lf 134705812644005) (lf 134705812644005)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (node (lf 11745419399) (lf 7896017195049270280216) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 103366106153020) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449944145) (lf 1044923081863004192) (lf 7449944145) (lf 7449944145))) (node (node (lf 95668115996806) (lf 139651064135806) (lf 95668115996806) (lf 95668115996806)) (node (lf 7449485359) (lf 783720904437121064) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631447) (lf 8559919828922833928200) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 103361475641404) (lf 2040055) (lf 2040055))) (node (node (lf 32437673631771) (lf 109964250529850) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 9372081019704308629600) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 693631313797922828) (lf 140202833862871) (lf 140202833862871)) (lf 1153061709118619870)) (node (node (lf 10625756950164884652056) (lf 1134992877669023772) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138589) (lf 98416626106394) (lf 106115557138589) (lf 106115557138589)) (node (lf 9076843046387410583718) (lf 8707601877799440515098) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293473))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 8412724187497681911832) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 963880284776317062) (lf 135802974240838) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13577380159482652917808) (lf 891802893555384356) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 10109185075051814371347) (lf 107213927710748) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 106114751783081) (lf 864793394579767354) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967193) (lf 720650712538939400) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 8707863110767084290118) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 123158725681248) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 135798813491208) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329633) (lf 738667310071709708) (lf 70925010329633) (lf 70925010329633)) (lf 8658034753)) (node (node (lf 106113677861009) (lf 102266125287482) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592287) (lf 87966299349024) (lf 4362592287) (lf 4362592287)) (node (lf 128108608659625) (lf 8707755000186771390490) (lf 128108608659625) (lf 128108608659625)) (lf 3408175))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104984289417) (lf 954857689472204828) (lf 128104984289417) (lf 128104984289417)) (node (lf 1794243) (lf 129749620490291) (lf 1794243) (lf 1794243)) (node (lf 2056403) (lf 7305757426680649449520) (lf 2056403) (lf 2056403))) (node (node (lf 14295670941) (lf 878300894658461736) (lf 14295670941) (lf 14295670941)) (node (lf 417827) (lf 900822192135553076) (lf 417827) (lf 417827)) (node (lf 14967070875) (lf 8707655911099364409352) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492541) (lf 1153051255569743952) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10805813389) (lf 1117015865977405536) (lf 10805813389) (lf 10805813389)) (node (lf 4228341787) (lf 1112479277309526028) (lf 4228341787) (lf 4228341787)) (node (lf 15504007331) (lf 8707709956493916209164) (lf 15504007331) (lf 15504007331)) (lf 1157563659344150720)) (node (node (lf 15235063971) (lf 864793392700719162) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 90165322604580) (lf 1581121) (lf 1581121)) (node (lf 8255299691) (lf 8707601881097975398432) (lf 8255299691) (lf 8255299691)) (lf 3178813)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 900805697581842456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 98418102501424) (lf 106115557171377) (lf 106115557171377)) (node (lf 1135037413527748780) (lf 891800694532128800) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 147336437276676) (lf 107214061830190) (lf 147336437276676) (lf 147336437276676)) (node (lf 103915460010125) (lf 1035937875927810076) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 1153051258992459884) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 9445777897618454413360) (lf 16712114357) (lf 16712114357))) (node (node (lf 31338296188937) (lf 109964250431534) (lf 31338296188937) (lf 31338296188937)) (node (lf 516147) (lf 1035951073020133472) (lf 516147) (lf 516147)) (node (lf 1135026967093543068) (lf 8707863076682223829000) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 16980549821)) (node (node (lf 122608365609119) (lf 94568470151196) (lf 122608365609119) (lf 122608365609119)) (node (lf 11658630518499585720348) (lf 76973800800268) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1062977070778040484) (lf 1062926485256241164) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3391763))) (node (node (node (lf 303109) (lf 3162463) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 900822190256504856) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 1044938479656304700) (lf 1728707) (lf 1728707)) (node (lf 7449747505) (lf 1153009474127904800) (lf 7449747505) (lf 7449747505))) (node (node (lf 11678236806) (lf 107213927677976) (lf 11678236806) (lf 11678236806)) (node (lf 11879702695) (lf 8264979106917989695528) (lf 11879702695) (lf 11879702695)) (node (lf 1108003719927611542) (lf 6051225685288554807304) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 999902478752006204) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 1144021520219095098) (lf 50031738707987) (lf 50031738707987)) (node (lf 2023591) (lf 806221308240166920) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 9445426597056309575692) (lf 140202699579551) (lf 140202699579551)) (lf 1148555360443547838)) (node (node (lf 10625756967207516209176) (lf 963857191340261406) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472861) (lf 1112516661644951578) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274597) (lf 792718202181648410) (lf 7047274597) (lf 7047274597)) (lf 3309861))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 8264852999531353325596) (lf 128104447402149) (lf 128104447402149)) (node (lf 15570903238) (lf 108859033698355) (lf 15570903238) (lf 15570903238)) (node (lf 1007715) (lf 1062939679261327396) (lf 1007715) (lf 1007715))) (node (node (lf 10403111059) (lf 963877533110681628) (lf 10403111059) (lf 10403111059)) (node (lf 97318390276241) (lf 109964049088576) (lf 97318390276241) (lf 97318390276241)) (node (lf 1794139) (lf 9445453616455050592264) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 9445777909713082318918) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537319477261) (lf 138551888470140) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622837) (lf 1062947927477813256) (lf 16711622837) (lf 16711622837)) (node (lf 70925010214945) (lf 9445471633052583362572) (lf 70925010214945) (lf 70925010214945)) (lf 141304359002305)) (node (node (lf 7084274890716363292816) (lf 123156846215264) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523341871) (lf 999897534305124384) (lf 8523341871) (lf 8523341871)) (node (lf 136904835899561) (lf 1044919782925271066) (lf 136904835899561) (lf 136904835899561)) (lf 3211569))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560081976655523119240) (lf 1116987276057837596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1941709) (lf 7382630451) (lf 1941709) (lf 1941709)) (node (lf 1728691) (lf 8707709976285125509168) (lf 1728691) (lf 1728691))) (node (node (lf 954862087250788484) (lf 963877533915988008) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1466531) (lf 900825491073138746) (lf 1466531) (lf 1466531)) (node (lf 16980386011) (lf 846751502105542664) (lf 16980386011) (lf 16980386011)) (node (lf 14020102025499227553852) (lf 1062971565232980062) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10805813389) (lf 1117018065000661092) (lf 10805813389) (lf 10805813389)) (node (lf 855787295844221082) (lf 891811141905858572) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7315693667) (lf 8191246158425383026700) (lf 7315693667) (lf 7315693667)) (lf 3252619)) (node (node (lf 55528894308389) (lf 109964048859200) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221944865) (lf 1044925280483172388) (lf 35738221944865) (lf 35738221944865)) (node (lf 16846266603) (lf 7305703374689027883040) (lf 16846266603) (lf 16846266603)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 8264898033328603856920) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728417) (lf 1044933531652653104) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449927727) (lf 1062937480238071840) (lf 7449927727) (lf 7449927727))) (node (node (lf 774704907479523460) (lf 13423370384) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 846773498580074636) (lf 9150539909450900865052) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 958549) (lf 5682227753418909384712) (lf 958549) (lf 958549)) (node (lf 16443547861) (lf 891816085681651772) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520954929289) (lf 109964250480692) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515699) (lf 1117018065336205412) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 1044909887723470856) (lf 53332690001951) (lf 53332690001951)) (lf 70927023726687)) (node (node (lf 14966579351) (lf 864776900026302492) (lf 14966579351) (lf 14966579351)) (node (lf 106115557187765) (lf 720660606197432346) (lf 106115557187765) (lf 106115557187765)) (node (lf 1892455) (lf 720660608143589402) (lf 1892455) (lf 1892455)) (lf 3277083))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 57727649128485) (lf 963880281621315608) (lf 57727649128485) (lf 57727649128485)) (node (lf 21744091140) (lf 103366106398780) (lf 21744091140) (lf 21744091140)) (node (lf 8657936465) (lf 8707655926492527198244) (lf 8657936465) (lf 8657936465))) (node (node (lf 10805715081) (lf 109964250251288) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622121) (lf 1117002670025932840) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885333) (lf 693629114774667272) (lf 8120885333) (lf 8120885333)) (node (lf 141303956185273) (lf 1062952873535307836) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10404369013426366930962) (lf 1008913531800387648) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362543157) (lf 806232303356608520) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465621446814) (lf 7305631306099873546252) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023808609)) (node (node (lf 88521357598865) (lf 810740301567524904) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808194401697964) (lf 135800021696538) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7047274537) (lf 9445525683944693301274) (lf 7047274537) (lf 7047274537)) (lf 3457321))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 900812294920142876) (lf 101716705222821) (lf 101716705222821)) (node (lf 15570903176) (lf 1153030368271532102) (lf 15570903176) (lf 15570903176)) (node (lf 2056437) (lf 8707863092075386617892) (lf 2056437) (lf 2056437))) (node (node (lf 14295441555) (lf 878307491057238046) (lf 14295441555) (lf 14295441555)) (node (lf 864788446912544936) (lf 117661167353942) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8255135771) (lf 8560027915313891016712) (lf 8255135771) (lf 8255135771)) (node (lf 16980598971) (lf 1044957166320730192) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638235) (lf 1117009268907638868) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416524441) (lf 1153019920025387016) (lf 12416524441) (lf 12416524441)) (node (lf 17248821409) (lf 8191147079233580695564) (lf 17248821409) (lf 17248821409)) (lf 141304224751841)) (node (node (lf 8265006124671624741008) (lf 139649520631934) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575583) (lf 1112518861070893088) (lf 12953575583) (lf 12953575583)) (node (lf 1117020816129425576) (lf 999883787054333978) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424565))) (node (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (node (lf 7181033507) (lf 900818891990007836) (lf 7181033507) (lf 7181033507)) (node (lf 6376005711) (lf 140754065293392) (lf 6376005711) (lf 6376005711)) (node (lf 8121131109) (lf 8191246178216592326704) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838659603) (lf 1144021519011135528) (lf 5838659603) (lf 5838659603)) (node (lf 11363716799950966136882) (lf 1135017069743407162) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16980386005) (lf 9445579717244617195528) (lf 16980386005) (lf 16980386005)) (node (lf 141304224768189) (lf 1153051255569760364) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1548445) (lf 1135033563021803622) (lf 1548445) (lf 1548445)) (node (lf 1126004372998078618) (lf 76973800554508) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 999876089399083020) (lf 7852630117) (lf 7852630117)) (lf 3178761)) (node (node (lf 99517145063587) (lf 117661167124566) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862469153) (lf 1062947929356861476) (lf 70922862469153) (lf 70922862469153)) (node (lf 8389501029) (lf 8707655924293503942688) (lf 8389501029) (lf 8389501029)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 1117015862554853472) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228420168508112928) (lf 846773490995847216) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 139104127590573) (lf 8560136014899087638560) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130966965370914) (lf 8264979100320919928860) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 12322920488879407095878) (lf 135804585099358) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 8389566517) (lf 1062946276331094064) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546503) (lf 13423370412) (lf 10671546503) (lf 10671546503)) (node (lf 16443187381) (lf 9298276011418640646208) (lf 16443187381) (lf 16443187381)) (node (lf 14295867549) (lf 9445624753240890982408) (lf 14295867549) (lf 14295867549)) (lf 17249050869)) (node (node (lf 52229017165851) (lf 756688309945958424) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064504349) (lf 1112516660705427468) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307497681061) (lf 8560289126291302236172) (lf 130307497681061) (lf 130307497681061)) (lf 3326217))) (node (node (node (lf 873787397950718084) (lf 3244369) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503532199) (lf 6862999526919656341528) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 1153057306105086000) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449976913) (lf 999887085589217312) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671497351) (lf 126456924602470) (lf 10671497351) (lf 10671497351)) (node (lf 8707709976289488437388) (lf 774711505487986718) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376054855) (lf 7305541231908302716936) (lf 6376054855) (lf 6376054855)) (node (lf 1040503) (lf 999902477678149692) (lf 1040503) (lf 1040503))) (node (node (lf 828750302635278472) (lf 1135014320561684532) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564851) (lf 9150593984532266614870) (lf 1564851) (lf 1564851)) (node (lf 105784551419033653416149022) (lf 5903651734897633214476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358985951)) (node (node (lf 53330676293663) (lf 1026906486611935260) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021037) (lf 806241100657721370) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608413863) (lf 9445453626350655242266) (lf 128108608413863) (lf 128108608413863)) (lf 3211553))) (node (node (node (lf 2617319431) (lf 3359079) (lf 2617319431) (lf 2617319431)) (node (lf 89464347826477860678582308) (lf 9150539907251877609496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1468229558850871302) (lf 1153024867290767420) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7047094321) (lf 846766897281597476) (lf 7047094321) (lf 7047094321))) (node (node (lf 97317584773261) (lf 1116999920173121560) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318524526761) (lf 864790096044884020) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120967253) (lf 6493974564656153624584) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315186360) (lf 1062958370958999622) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 981886983952629915) (lf 1144021520621748288) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120705081) (lf 1112492471180820488) (lf 8120705081) (lf 8120705081)) (node (lf 6510338081) (lf 720652913575460876) (lf 6510338081) (lf 6510338081)) (lf 8658067553)) (node (node (lf 106113677893785) (lf 1035920282936459304) (lf 106113677893785) (lf 106113677893785)) (node (lf 1564735) (lf 846764694902824992) (lf 1564735) (lf 1564735)) (node (lf 8121032745) (lf 846761399723458586) (lf 8121032745) (lf 8121032745)) (lf 3309867))) (node (node (node (lf 1188972293469052934) (lf 3375481) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 128104447385737) (lf 837764099160358940) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679555) (lf 127555362160720) (lf 1679555) (lf 1679555)) (node (lf 2023651) (lf 1062939679395774500) (lf 2023651) (lf 2023651))) (node (node (lf 12147957893) (lf 1135014319085289502) (lf 12147957893) (lf 12147957893)) (node (lf 1466419) (lf 139651399909502) (lf 1466419) (lf 1466419)) (node (lf 1794203) (lf 792708306576998408) (lf 1794203) (lf 1794203)) (node (lf 16846119099) (lf 127550731649104) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186381) (lf 1117010368419266646) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228358203) (lf 806232303625043980) (lf 4228358203) (lf 4228358203)) (node (lf 15504023779) (lf 846753701128798220) (lf 15504023779) (lf 15504023779)) (lf 1157564759124410560)) (node (node (lf 319523) (lf 109963243552820) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 1153057305031344160) (lf 12819226783) (lf 12819226783)) (node (lf 7449976939) (lf 6493992592248802672672) (lf 7449976939) (lf 7449976939)) (lf 3424567)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 1117018061578109028) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691323553) (lf 891811144321777712) (lf 106115691323553) (lf 106115691323553)) (node (lf 1067481769849749676) (lf 891800692518862880) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 147336437276676) (lf 107212988088350) (lf 147336437276676) (lf 147336437276676)) (node (lf 103915728511117) (lf 9298023790048298139676) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586579) (lf 129754385465452) (lf 6107586579) (lf 6107586579)) (node (lf 16980582645) (lf 999895881682239536) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 138551552737404) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 1035945575461994582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008926177527169180) (lf 74774173319176) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 17249050813)) (node (node (lf 10805829783) (lf 1116976280136253464) (lf 10805829783) (lf 10805829783)) (node (lf 68723839311925) (lf 1112518859728715788) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081079461) (lf 8707908114877520871436) (lf 134706081079461) (lf 134706081079461)) (lf 3260685))) (node (node (node (lf 73733) (lf 3227993) (lf 73733) (lf 73733)) (node (lf 15503581351) (lf 8264952076524132401176) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 103362079621180) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449944113) (lf 9445777888822361391136) (lf 7449944113) (lf 7449944113))) (node (node (lf 10604380294) (lf 878287699444989976) (lf 10604380294) (lf 10604380294)) (node (lf 7449468967) (lf 837764099965665320) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 8707493781512778776584) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 1153024867290447932) (lf 2089207) (lf 2089207))) (node (node (lf 50031738724379) (lf 1008913531397734458) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564823) (lf 9150621013826612281444) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 8559982881516640485388) (lf 123710025162911) (lf 123710025162911)) (lf 1153061709118619838)) (node (node (lf 87046201075363972919820312) (lf 1144000076923781148) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139101174472885) (lf 84670381948954) (lf 139101174472885) (lf 139101174472885)) (node (lf 1108013067185733798) (lf 738675008666370074) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3326241))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678565896) (lf 9150593950447406153752) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1035937878814244998) (lf 999907980940656710) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1007733) (lf 9445624768634053771300) (lf 1007733) (lf 1007733))) (node (node (lf 1237139) (lf 878307490923020316) (lf 1237139) (lf 1237139)) (node (lf 97318524493969) (lf 109963646435386) (lf 97318524493969) (lf 97318524493969)) (node (lf 1549304248285167640) (lf 8191075019440519381000) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8523833451) (lf 999907976310145094) (lf 8523833451) (lf 8523833451))) (node (node (lf 18143888236557) (lf 125357748936804) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 999897532694511624) (lf 12953526453) (lf 12953526453)) (node (lf 8657838161) (lf 8560027917512914272268) (lf 8657838161) (lf 8657838161)) (lf 8657838145)) (node (node (lf 123705863905425) (lf 105564660170816) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523358271) (lf 98417028759584) (lf 8523358271) (lf 8523358271)) (node (lf 136904835915977) (lf 891797395997245466) (lf 136904835915977) (lf 136904835915977)) (lf 3440943))) (node (node (node (lf 92919001325703) (lf 3473785) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160329) (lf 1008900885000749084) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925315) (lf 129754385449040) (lf 1925315) (lf 1925315)) (node (lf 2056371) (lf 846773492338098224) (lf 2056371) (lf 2056371))) (node (node (lf 810733705035399300) (lf 878304193193394216) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 417811) (lf 8264979113515059462196) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 792708308590264328) (lf 14698569883) (lf 14698569883)) (node (lf 14020102025499227619436) (lf 140746079191120) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12684894365) (lf 1135030264486920288) (lf 12684894365) (lf 12684894365)) (node (lf 8254873627) (lf 806241099718197260) (lf 8254873627) (lf 8254873627)) (node (lf 15772442787) (lf 846753703142064140) (lf 15772442787) (lf 15772442787)) (lf 3162371)) (node (node (lf 15235080355) (lf 109963646206010) (lf 15235080355) (lf 15235080355)) (node (lf 35738356260897) (lf 98417297195044) (lf 35738356260897) (lf 35738356260897)) (node (lf 909419) (lf 738678307201253408) (lf 909419) (lf 909419)) (lf 3277117)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 8264843990133075312664) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728441) (lf 96765009854512) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449960551) (lf 9445624766435030515744) (lf 7449960551) (lf 7449960551))) (node (node (lf 86321394720901) (lf 107214464483380) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304812884133) (lf 1117002669220626460) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 140746079191091) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 1062946276465541168) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797321) (lf 1116999921649516590) (lf 2214797321) (lf 2214797321)) (node (lf 417831) (lf 1117015866312949856) (lf 417831) (lf 417831)) (node (lf 1135030265628426396) (lf 999873891449683976) (lf 1135030265628426396) (lf 1135030265628426396)) (lf 16980484285)) (node (node (lf 10671579287) (lf 783712106733486108) (lf 10671579287) (lf 10671579287)) (node (lf 11658900736126696767516) (lf 135799082172428) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1099005867797004452) (lf 9445795892225754628108) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3162395))) (node (node (node (lf 9463472261) (lf 3211615) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 8264979098121896673304) (lf 22542605918217) (lf 22542605918217)) (node (lf 1859779) (lf 1112516663926652988) (lf 1859779) (lf 1859779)) (node (lf 8657936489) (lf 6936768495413189017636) (lf 8657936489) (lf 8657936489))) (node (node (lf 9731940489) (lf 878297595049787416) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 963880282695057448) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553853078) (lf 6493947543058389352456) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658034793) (lf 9445732868219250393148) (lf 8658034793) (lf 8658034793))) (node (node (lf 10404224882845128286226) (lf 109964250579008) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023575) (lf 1112466082901360648) (lf 2023575) (lf 2023575)) (node (lf 1144037465621479638) (lf 6051252709085342334988) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 2105473)) (node (node (lf 88521357631633) (lf 1008893187614048286) (lf 88521357631633) (lf 88521357631633)) (node (lf 103915996946589) (lf 1062947928685772826) (lf 103915996946589) (lf 103915996946589)) (node (lf 66527500755045) (lf 8191147086930162090010) (lf 66527500755045) (lf 66527500755045)) (lf 3375401))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 9150296715071022415900) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490503816) (lf 108863664537670) (lf 13490503816) (lf 13490503816)) (node (lf 1007667) (lf 90167336108068) (lf 1007667) (lf 1007667))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 1008911881190768704) (lf 106114751766673) (lf 106114751766673)) (node (lf 8255168603) (lf 6493992579054663139336) (lf 8255168603) (lf 8255168603)) (node (lf 17114833147) (lf 1062958371093446726) (lf 17114833147) (lf 17114833147))) (node (node (lf 1279055281468424204) (lf 139651400097918) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953526441) (lf 1112518859460280328) (lf 12953526441) (lf 12953526441)) (node (lf 17248821471) (lf 6936768482219049484300) (lf 17248821471) (lf 17248821471)) (lf 141304358969569)) (node (node (lf 8264866511433774596240) (lf 125355869470820) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8523341855) (lf 1044933530578911264) (lf 8523341855) (lf 8523341855)) (node (lf 128108474212521) (lf 1062934181703188506) (lf 128108474212521) (lf 128108474212521)) (lf 3309873))) (node (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118005452542083208) (lf 1135001674567352348) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679501) (lf 12013387856) (lf 1679501) (lf 1679501)) (node (lf 9224480056518695862450) (lf 846773494351364144) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954862087519223940) (lf 1035935127954047016) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1466515) (lf 8265006138411358617658) (lf 1466515) (lf 1466515)) (node (lf 16980336853) (lf 8191201120230085984264) (lf 16980336853) (lf 16980336853)) (node (lf 14020102025498824900668) (lf 1153043558988365918) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 12684894365) (lf 1135032463510175844) (lf 12684894365) (lf 12684894365)) (node (lf 1126004373065261234) (lf 1112497969007476748) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6778806309) (lf 8707754992490189996044) (lf 6778806309) (lf 6778806309)) (lf 3318163)) (node (node (lf 10773132748219717271556) (lf 1008911879311720512) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 70922862567473) (lf 1044933530847346724) (lf 70922862567473) (lf 70922862567473)) (node (lf 137454793089250) (lf 792721500716531744) (lf 137454793089250) (lf 137454793089250)) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 6912598055) (lf 837764098891923480) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 1062947930162167856) (lf 106115288670369) (lf 106115288670369)) (node (lf 8523735087) (lf 87968312852512) (lf 8523735087) (lf 8523735087))) (node (node (lf 918820095555379332) (lf 116561319952468) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1062952877965025444) (lf 9150593952646429409308) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1745107) (lf 5903588682303826657288) (lf 1745107) (lf 1745107)) (node (lf 16443547829) (lf 8191246184813662093372) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780617) (lf 963877534721294388) (lf 10805780617) (lf 10805780617)) (node (lf 1564857) (lf 1117019164847833190) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 9445777875628221857800) (lf 69825498701855) (lf 69825498701855)) (lf 69826438225983)) (node (node (lf 14966841503) (lf 109961632940060) (lf 14966841503) (lf 14966841503)) (node (lf 106115557187757) (lf 806232304564568090) (lf 106115557187757) (lf 106115557187757)) (node (lf 61029942616135) (lf 8191075029336124031002) (lf 61029942616135) (lf 61029942616135)) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 1008916277895102488) (lf 31338833158153) (lf 31338833158153)) (node (lf 178127595274244) (lf 103362079866940) (lf 178127595274244) (lf 178127595274244)) (node (lf 8657936433) (lf 792723701753053220) (lf 8657936433) (lf 8657936433))) (node (node (lf 11879456905) (lf 954870333587488792) (lf 11879456905) (lf 11879456905)) (node (lf 3288719401) (lf 8486529186987256873000) (lf 3288719401) (lf 3288719401)) (node (lf 5839167513) (lf 8559982879317617229832) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284712) (lf 9445795918614033694780) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10404369013426501148690) (lf 1026927930309902400) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3825639465) (lf 806234502379896840) (lf 3825639465) (lf 3825639465)) (node (lf 1144036915530088606) (lf 720652911562194956) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 8658083937)) (node (node (lf 106113677910169) (lf 837761899331797032) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697948) (lf 1153019921233346586) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66527500754985) (lf 7305757414586021543962) (lf 66527500754985) (lf 66527500754985)) (lf 3162411))) (node (node (node (lf 22541666164743) (lf 3473779) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318121808009) (lf 7822176177757792567324) (lf 97318121808009) (lf 97318121808009)) (node (lf 745551) (lf 1153057307581481030) (lf 745551) (lf 745551)) (node (lf 2007267) (lf 999889284612472868) (lf 2007267) (lf 2007267))) (node (node (lf 12147990675) (lf 109964250300446) (lf 12147990675) (lf 12147990675)) (node (lf 797232803100295312) (lf 123158725492832) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12765696389844703002650) (lf 738665113061720072) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17114816747) (lf 1062971565098647632) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805813403) (lf 1135023667417153620) (lf 10805813403) (lf 10805813403)) (node (lf 16711622825) (lf 1153057303420731400) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668512) (lf 8560081960708442816524) (lf 140752589668512) (lf 140752589668512)) (lf 141304224751809)) (node (node (lf 8265006124671490523280) (lf 109962840899630) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114341567) (lf 87968312614944) (lf 17114341567) (lf 17114341567)) (node (lf 1049465172316979368) (lf 8707908122574102265882) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473717))) (node (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (node (lf 163831125229602) (lf 8264952078723155656732) (lf 163831125229602) (lf 163831125229602)) (node (lf 7449747535) (lf 1112516666208354398) (lf 7449747535) (lf 7449747535)) (node (lf 8121131093) (lf 891809490625151024) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671562903) (lf 107214062059566) (lf 10671562903) (lf 10671562903)) (node (lf 11363716797751741530148) (lf 9371954898024021098554) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101239453) (lf 891787498379329544) (lf 15101239453) (lf 15101239453)) (lf 16980599021)) (node (node (lf 12684861581) (lf 1144040762276560998) (lf 12684861581) (lf 12684861581)) (node (lf 1548349) (lf 135799081926668) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 1044912086343876620) (lf 7315693605) (lf 7315693605)) (lf 3211529)) (node (node (lf 99517413499043) (lf 126457260146790) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268288241712) (lf 90167335870500) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1639378441399517284) (lf 792721502729797664) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 1135030261064368224) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421873) (lf 846775148047990832) (lf 106115691421873) (lf 106115691421873)) (node (lf 139104127393965) (lf 8707709967489032486944) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7379454317793767399558) (lf 3473791) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915728511141) (lf 9150422815860589019164) (lf 103915728511141) (lf 103915728511141)) (node (lf 184724396580942) (lf 135805256188008) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852564565) (lf 96764405874736) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429708439) (lf 123158389948512) (lf 14429708439) (lf 14429708439)) (node (lf 12685058213) (lf 9372062987713613070400) (lf 12685058213) (lf 12685058213)) (node (lf 16980287645) (lf 999873890375827464) (lf 16980287645) (lf 16980287645)) (lf 141304224719037)) (node (node (lf 52231030448159) (lf 864774701003046936) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570860085) (lf 1062926485121556492) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081112293) (lf 8707863078881247084556) (lf 134706081112293) (lf 134706081112293)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3260753) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 7084360455804573614104) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 891816092325429308) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976881) (lf 9445732852826087604256) (lf 7449976881) (lf 7449976881))) (node (node (lf 11745239175) (lf 136352529252472) (lf 11745239175) (lf 11745239175)) (node (lf 1433647) (lf 900818892124225566) (lf 1433647) (lf 1433647)) (node (lf 6376054807) (lf 630578719991365640) (lf 6376054807) (lf 6376054807)) (node (lf 974951) (lf 1044938474622943292) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 1144021519816441908) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 9150621006130030886998) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664121374) (lf 6493947545257412608012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358985919)) (node (node (lf 35736342732825) (lf 1035913685866692636) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021021) (lf 891811142845382682) (lf 139100906021021) (lf 139100906021021)) (node (lf 1108013067185963206) (lf 738675006653104154) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3244321))) (node (node (node (lf 4764803079) (lf 3408231) (lf 4764803079) (lf 4764803079)) (node (lf 89464347790445215167578120) (lf 8265105198911463276568) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1468229559387742214) (lf 1153057306910392380) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 8657707057) (lf 891802891542118436) (lf 8657707057) (lf 8657707057))) (node (node (lf 792721505079361672) (lf 1135014318682636312) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751783085) (lf 1008905284121002036) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510256153) (lf 6936696422425988169736) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 108859033780294) (lf 2056315) (lf 2056315))) (node (node (lf 981886983818403986) (lf 116561655914580) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825541145) (lf 891811141637423112) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329681) (lf 9445453618654073847820) (lf 70925010329681) (lf 70925010329681)) (lf 8658067521)) (node (node (lf 106113677893777) (lf 95669055520814) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592315) (lf 846775146974248992) (lf 4362592315) (lf 4362592315)) (node (lf 136904835916005) (lf 9445579727140221845530) (lf 136904835916005) (lf 136904835916005)) (lf 3326251))) (node (node (node (lf 1188972293469052932) (lf 3408249) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 101716705222793) (lf 864785696924631068) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794253) (lf 127551335628880) (lf 1794253) (lf 1794253)) (node (lf 2023603) (lf 9445795905419894161444) (lf 2023603) (lf 2023603))) (node (node (lf 14295441541) (lf 1144021518340046878) (lf 14295441541) (lf 14295441541)) (node (lf 434227) (lf 1144037462198173792) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 8191147077034557440008) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034554964132026) (lf 1153049056546455632) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10537361549) (lf 1135024766928781398) (lf 10537361549) (lf 10537361549)) (node (lf 4094124059) (lf 1112477078286237708) (lf 4094124059) (lf 4094124059)) (node (lf 15369789603) (lf 8191201122429109239820) (lf 15369789603) (lf 15369789603)) (lf 1157564759124213952)) (node (node (lf 811043) (lf 1008905282241953844) (lf 811043) (lf 811043)) (node (lf 17114325167) (lf 846775147242684452) (lf 17114325167) (lf 17114325167)) (node (lf 893035) (lf 738678305187987488) (lf 893035) (lf 893035)) (lf 3522871)))) (node (node (node (node (lf 1161947396767268868) (lf 3260743) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 8412490009117514285188) (lf 1144050654458658936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744817) (lf 1112497971423395888) (lf 141300197744817) (lf 141300197744817)) (node (lf 1135037413930401964) (lf 8560181050895361425440) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 17985282052) (lf 107213659177000) (lf 17985282052) (lf 17985282052)) (node (lf 130304812916909) (lf 963880281889751068) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430150867) (lf 129750358933612) (lf 14430150867) (lf 14430150867)) (node (lf 16712114405) (lf 9445732861622180626480) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143619768329) (lf 878300895061114926) (lf 18143619768329) (lf 18143619768329)) (node (lf 516153) (lf 1117010368754810966) (lf 516153) (lf 516153)) (node (lf 1135030266031145116) (lf 1152996279988125704) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 16980549869)) (node (node (lf 12819112095) (lf 711654512695427100) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311901) (lf 76973196337164) (lf 68723839311901) (lf 68723839311901)) (node (lf 1099008067021611234) (lf 1044912086746726412) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3293453))) (node (node (node (lf 2483134469) (lf 3277145) (lf 2483134469) (lf 2483134469)) (node (lf 15503515783) (lf 9150395792063801491480) (lf 15503515783) (lf 15503515783)) (node (lf 9445602263833815416992) (lf 135802303152188) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8657952849) (lf 1062937480372518944) (lf 8657952849) (lf 8657952849))) (node (node (lf 11678122118) (lf 878288798956634136) (lf 11678122118) (lf 11678122118)) (node (lf 7449600047) (lf 864785697729937448) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568553951430) (lf 630578722004631560) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023655) (lf 8560289152679581302844) (lf 2023655) (lf 2023655))) (node (node (lf 32437673615379) (lf 1035935129162006586) (lf 32437673615379) (lf 32437673615379)) (node (lf 2023615) (lf 9372081032898448162936) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 8707556834106585333772) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099733975230)) (node (node (lf 10625756967207516225564) (lf 810734804009386014) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557073053) (lf 135800021450778) (lf 106115557073053) (lf 106115557073053)) (node (lf 1108012517094375590) (lf 6936768489915630878746) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3195173))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824421) (lf 9298167903037351002136) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575395639430) (lf 1044943977214443590) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 958563) (lf 999889283538616356) (lf 958563) (lf 958563))) (node (node (lf 1269907) (lf 109964250284060) (lf 1269907) (lf 1269907)) (node (lf 106114751783057) (lf 1008908582655885370) (lf 106114751783057) (lf 106114751783057)) (node (lf 1549304248956272664) (lf 8707583853505326350344) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8523833435) (lf 9445732873716808532038) (lf 8523833435) (lf 8523833435))) (node (node (lf 33537319477275) (lf 126457260564582) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622761) (lf 1044933528968298504) (lf 12416622761) (lf 12416622761)) (node (lf 6510223393) (lf 8707601870102859120652) (lf 6510223393) (lf 6510223393)) (lf 141304359002361)) (node (node (lf 123708011454617) (lf 13423181968) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341807) (lf 87968916832288) (lf 4228341807) (lf 4228341807)) (node (lf 136904835915945) (lf 9445624763136495632410) (lf 136904835915945) (lf 136904835915945)) (lf 3457327))) (node (node (node (lf 110511187370119) (lf 3539321) (lf 110511187370119) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 1026915283510263836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925339) (lf 129750358917200) (lf 1925339) (lf 1925339)) (node (lf 1859795) (lf 8191201142220318539824) (lf 1859795) (lf 1859795))) (node (node (lf 954848893111255172) (lf 878307491728326696) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1482931) (lf 8265006135112823734324) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 9445525674049088651272) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658419772) (lf 8707908159957497610334) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319069) (lf 1144037463741677664) (lf 1319069) (lf 1319069)) (node (lf 94905178124558541550665754) (lf 1112485874379390988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8634112179769926238370) (lf 9445579719443640451084) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195139)) (node (node (lf 1017911383462019235) (lf 1008908580776837178) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 35738356162593) (lf 90167940087844) (lf 35738356162593) (lf 35738356162593)) (node (lf 1007723) (lf 9445471644047699640352) (lf 1007723) (lf 1007723)) (lf 3309885)))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 6641539518842936737816) (lf 1368103) (lf 1368103)) (node (lf 106115557105825) (lf 135801497845808) (lf 106115557105825) (lf 106115557105825)) (node (lf 8523735147) (lf 999887084515360800) (lf 8523735147) (lf 8523735147))) (node (node (lf 95117487743109) (lf 107214867136570) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 1135017067730141212) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 140749501890670) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 9445795912016963928112) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780631) (lf 1135014320159031342) (lf 10805780631) (lf 10805780631)) (node (lf 516135) (lf 1144037464077221984) (lf 516135) (lf 516135)) (node (lf 1826911) (lf 9445732839631948070920) (lf 1826911) (lf 1826911)) (lf 9445872513900345131196)) (node (node (lf 12819095707) (lf 810733704497758236) (lf 12819095707) (lf 12819095707)) (node (lf 11658900734477227950108) (lf 1153019920293822476) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1099008066820260004) (lf 1152998479011627020) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195163))) (node (node (node (lf 1122437) (lf 3244383) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 8265006119719660945432) (lf 26940786663433) (lf 26940786663433)) (node (lf 21744091220) (lf 1062952878165819452) (lf 21744091220) (lf 21744091220)) (node (lf 7315726417) (lf 792723699739787300) (lf 7315726417) (lf 7315726417))) (node (node (lf 10805715085) (lf 878300893584719896) (lf 10805715085) (lf 10805715085)) (node (lf 104465417232550) (lf 1026930677478359080) (lf 104465417232550) (lf 104465417232550)) (node (lf 9076798001593970114710) (lf 6936669400828223897608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 1044938475025793084) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10404368998033204142098) (lf 954870336271843392) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9076653869361316282518) (lf 806229004821676040) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008928926708973726) (lf 6493974566855176880140) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 8658083965)) (node (node (lf 106113677910173) (lf 1144001176435408926) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971885) (lf 84669777731610) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273498665) (lf 8707655920994969059354) (lf 57731273498665) (lf 57731273498665)) (lf 3408169))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289447) (lf 774711505353768988) (lf 128104984289447) (lf 128104984289447)) (node (lf 127556839325832) (lf 108859638005830) (lf 127556839325832) (lf 127556839325832)) (node (lf 111830139851395718072385586) (lf 1153011673150914596) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537345171) (lf 1116999920441557020) (lf 10537345171) (lf 10537345171)) (node (lf 106114751733905) (lf 1135012670757371968) (lf 106114751733905) (lf 106114751733905)) (node (lf 6376087579) (lf 738665111048454152) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 9445795924111591833670) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813403) (lf 963886881576763476) (lf 10805813403) (lf 10805813403)) (node (lf 12953526425) (lf 98415418392584) (lf 12953526425) (lf 12953526425)) (node (lf 15101321377) (lf 7305703363693911605260) (lf 15101321377) (lf 15101321377)) (lf 141304358969537)) (node (node (lf 8265006124671624773784) (lf 136350985748600) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575611) (lf 1112516662047604768) (lf 12953575611) (lf 12953575611)) (node (lf 136904835670185) (lf 84669777969178) (lf 136904835670185) (lf 136904835670185)) (lf 3375413))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034123400) (lf 1144008873822109724) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906480269) (lf 16576790608) (lf 15906480269) (lf 15906480269)) (node (lf 2007157) (lf 9445579739234849751088) (lf 2007157) (lf 2007157))) (node (node (lf 954862087519273092) (lf 1116999921246863400) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1482805) (lf 9371810782835944980538) (lf 1482805) (lf 1482805)) (node (lf 14698586269) (lf 8707709954294892953608) (lf 14698586269) (lf 14698586269)) (node (lf 141304224768237) (lf 1062977062791118952) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12684861581) (lf 1144039662764933220) (lf 12684861581) (lf 12684861581)) (node (lf 9224227824150620029082) (lf 76971183071244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 891789699415851020) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 10773348921001831055364) (lf 1026926277821235264) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 70922862567457) (lf 1044925281490239524) (lf 70922862567457) (lf 70922862567457)) (node (lf 1941613) (lf 8191147090228696973344) (lf 1941613) (lf 1941613)) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 11342766243) (lf 109962706747416) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695665) (lf 98418102747184) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826438291503) (lf 1153009474127659040) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828891648401540) (lf 117660831580246) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693858444) (lf 9150611967044938924060) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 2007253) (lf 6051162634893771505672) (lf 2007253) (lf 2007253)) (node (lf 16443416757) (lf 8707755018878469062716) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416458905) (lf 1008913530995081268) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 8265105231896812109908) (lf 1515687) (lf 1515687)) (node (lf 69825364451415) (lf 1062924286232985608) (lf 69825364451415) (lf 69825364451415)) (lf 115457138711704186634747966)) (node (node (lf 8191210140627843104918) (lf 954848892573876252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472891) (lf 738675004706947098) (lf 139101174472891) (lf 139101174472891)) (node (lf 61029808365639) (lf 8560009910810986151962) (lf 61029808365639) (lf 61029808365639)) (lf 3326235))) (node (node (node (lf 1351813) (lf 3375461) (lf 1351813) (lf 1351813)) (node (lf 57727112224777) (lf 1117002668952191000) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 135802303397948) (lf 1630279) (lf 1630279)) (node (lf 7315529777) (lf 846766895268331556) (lf 7315529777) (lf 7315529777))) (node (node (lf 11879587985) (lf 963877532842246168) (lf 11879587985) (lf 11879587985)) (node (lf 4362477615) (lf 9150611973642008690728) (lf 4362477615) (lf 4362477615)) (node (lf 8120967255) (lf 8707556831907562078216) (lf 8120967255) (lf 8120967255)) (node (lf 9445854497302812360888) (lf 1153024867290693692) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 102815008792731) (lf 1035935129564659776) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 806241099449761800) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 8191075021639542636556) (lf 1843297) (lf 1843297)) (lf 8658083905)) (node (node (lf 123705863954585) (lf 864783497096069160) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401632412) (lf 806234503990509600) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121032805) (lf 846761397710192666) (lf 8121032805) (lf 8121032805)) (lf 3195179))) (node (node (node (lf 1188963496369373188) (lf 3506547) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128104984289445) (lf 8486258964412544385052) (lf 128104984289445) (lf 128104984289445)) (node (lf 876623) (lf 122053777408080) (lf 876623) (lf 876623)) (node (lf 2007251) (lf 8707908128071660404772) (lf 2007251) (lf 2007251))) (node (node (lf 10537345157) (lf 963877533244899358) (lf 10537345157) (lf 10537345157)) (node (lf 864788446912544912) (lf 125357748748388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1827035) (lf 9445471630853560107016) (lf 1827035) (lf 1827035)) (node (lf 17114816731) (lf 122053173428304) (lf 17114816731) (lf 17114816731))) (node (node (lf 10537361549) (lf 1008923977362178134) (lf 10537361549) (lf 10537361549)) (node (lf 16711622809) (lf 806229005090111500) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 8707655913298387664908) (lf 6913040483) (lf 6913040483)) (lf 141304224555201)) (node (node (lf 1335331) (lf 963865987433283630) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 98417029005344) (lf 12819325103) (lf 12819325103)) (node (lf 1117020816129196200) (lf 1044919783328120858) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3522869))) (node (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 163834346455074) (lf 7084387479601361141788) (lf 163834346455074) (lf 163834346455074)) (node (lf 6375989319) (lf 1062971569863491678) (lf 6375989319) (lf 6375989319)) (node (lf 8121131061) (lf 9445624775231123537968) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429659287) (lf 107214464712756) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 9372080998813587701818) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980385997) (lf 8191246156226359771144) (lf 16980385997) (lf 16980385997)) (lf 139105067180221)) (node (node (lf 1302559) (lf 1135043458626453624) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 999897532962947084) (lf 35738222026805) (lf 35738222026805)) (node (lf 107598678076773038304280612) (lf 1062926485121794060) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227913)) (node (node (lf 125906229436579) (lf 136352864796792) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241696) (lf 98417297440804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104127639781) (lf 9445525687243228184608) (lf 139104127639781) (lf 139104127639781)) (lf 3195205))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 125906229436549) (lf 1144037460319125600) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421857) (lf 846773494955343920) (lf 106115691421857) (lf 106115691421857)) (node (lf 1135037413930598604) (lf 846764698258341920) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7379454317793767399556) (lf 107212585435160) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 900825489059872796) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1153057309863182440) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 1153018270220681264) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642887) (lf 125357413204068) (lf 14429642887) (lf 14429642887)) (node (lf 16443220149) (lf 9372081002112122585152) (lf 16443220149) (lf 16443220149)) (node (lf 16980222109) (lf 1044909887320621064) (lf 16980222109) (lf 16980222109)) (lf 17249050861)) (node (node (lf 10805829787) (lf 109961364504600) (lf 10805829787) (lf 10805829787)) (node (lf 68723570860061) (lf 1062947927746248716) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132901) (lf 999876090472939532) (lf 130307766132901) (lf 130307766132901)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3293521) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 7822230218754297856024) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 103359462211635) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8657952873) (lf 8707908125872637149216) (lf 8657952873) (lf 8657952873))) (node (node (lf 11745353873) (lf 138551552508028) (lf 11745353873) (lf 11745353873)) (node (lf 4228259887) (lf 963880282023968798) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631495) (lf 8190984947447971807240) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 1062952873400860732) (lf 974935) (lf 974935))) (node (node (lf 17044376608787) (lf 878307492936286266) (lf 17044376608787) (lf 17044376608787)) (node (lf 1466519) (lf 9372063005305799114848) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424395685918) (lf 7305604284502109274124) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358756543)) (node (node (lf 10625612834976808796184) (lf 1116978479159509020) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138605) (lf 84667764465690) (lf 106115557138605) (lf 106115557138605)) (node (lf 1108013067185963174) (lf 8560027925209495666714) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3277089))) (node (node (node (lf 1122439) (lf 3424615) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 9150548914451132366872) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127007083520135) (lf 108863664291910) (lf 127007083520135) (lf 127007083520135)) (node (lf 13577380159482921549872) (lf 8560181053094384680996) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 1204243) (lf 1144021517937393688) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 1135006073687605300) (lf 97318524526737) (lf 97318524526737)) (node (lf 8120868889) (lf 7305631303900850290696) (lf 8120868889) (lf 8120868889)) (node (lf 8523849851) (lf 1153030364848586822) (lf 8523849851) (lf 8523849851))) (node (node (lf 981886983952621714) (lf 117661167542358) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639529) (lf 98415418146824) (lf 8120639529) (lf 8120639529)) (node (lf 53332689952801) (lf 6493992581253686394892) (lf 53332689952801) (lf 53332689952801)) (lf 8658034785)) (node (node (lf 123708011454621) (lf 98967590404148) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592303) (lf 1112497970349654048) (lf 4362592303) (lf 4362592303)) (node (lf 128108608659657) (lf 891797393983979546) (lf 128108608659657) (lf 128108608659657)) (lf 3359023))) (node (node (node (lf 84122371432583) (lf 3424633) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521225897) (lf 109962706780188) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925325) (lf 135805256138832) (lf 1925325) (lf 1925325)) (node (lf 2056419) (lf 1153011673151160356) (lf 2056419) (lf 2056419))) (node (node (lf 14295670937) (lf 107213927809064) (lf 14295670937) (lf 14295670937)) (node (lf 483379) (lf 1026930677881012270) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 8560081958509419560968) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 129749754937424) (lf 2072701) (lf 2072701))) (node (node (lf 12684861595) (lf 1144031966183538774) (lf 12684861595) (lf 12684861595)) (node (lf 8254890043) (lf 806234502648332300) (lf 8254890043) (lf 8254890043)) (node (lf 15772475619) (lf 8560136003903971360780) (lf 15772475619) (lf 15772475619)) (lf 1157564758855778496)) (node (node (lf 11208532131) (lf 1116991673299042356) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 891811143516471332) (lf 17114325151) (lf 17114325151)) (node (lf 7449960547) (lf 8560027928508030550048) (lf 7449960547) (lf 7449960547)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 7084252369413516525592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744801) (lf 96762392371248) (lf 141300197744801) (lf 141300197744801)) (node (lf 9298226494919463764140) (lf 8707755003485306273824) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 17985404941) (lf 13087637648) (lf 17985404941) (lf 17985404941)) (node (lf 130304007577741) (lf 1008916278163537948) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 135805524623468) (lf 14698602707) (lf 14698602707)) (node (lf 16712114389) (lf 1044931877956026416) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910025) (lf 878307492130979886) (lf 1677910025) (lf 1677910025)) (node (lf 466983) (lf 1144031966519083094) (lf 466983) (lf 466983)) (node (lf 1135030266031079580) (lf 8560289124092278980616) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 139104664527037)) (node (node (lf 14966595743) (lf 756690508969213980) (lf 14966595743) (lf 14966595743)) (node (lf 68723570810909) (lf 98415686828044) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074085041039229092) (lf 9445777877827245113356) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326221))) (node (node (node (lf 106501) (lf 3490139) (lf 106501) (lf 106501)) (node (lf 8486285992611741450374) (lf 7084387477402337886232) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 999902483382517820) (lf 1630403) (lf 1630403)) (node (lf 8657952817) (lf 9445795903220870905888) (lf 8657952817) (lf 8657952817))) (node (node (lf 11678236816) (lf 878294296514854936) (lf 11678236816) (lf 11678236816)) (node (lf 11142328850567662002214) (lf 9297969753449839362088) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1108007568553951382) (lf 9445363544462503018504) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023639) (lf 8707863105269526151228) (lf 2023639) (lf 2023639))) (node (node (lf 50031738740763) (lf 1116999922454822970) (lf 50031738740763) (lf 50031738740763)) (node (lf 1368215) (lf 98415686901772) (lf 1368215) (lf 1368215)) (node (lf 122610245099679) (lf 693631315811188748) (lf 122610245099679) (lf 122610245099679)) (lf 1153061708849987774)) (node (node (lf 10625756967207516225560) (lf 109961767157790) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472877) (lf 1044933530176258074) (lf 139101174472877) (lf 139101174472877)) (node (lf 1908841) (lf 7305703371390492999706) (lf 1908841) (lf 1908841)) (lf 3227941))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 92919941079177) (lf 9371954879332323426328) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 1062958375723958342) (lf 128106595147913) (lf 128106595147913)) (node (lf 958515) (lf 1044925280483409956) (lf 958515) (lf 958515))) (node (node (lf 1728659) (lf 954870333855924252) (lf 1728659) (lf 1728659)) (node (lf 106114751766697) (lf 1135009372222488634) (lf 106114751766697) (lf 106114751766697)) (node (lf 1549304248956256280) (lf 720650714552205320) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8523833403) (lf 1044943972583931974) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537051025421) (lf 136352865214584) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 1112516660436992008) (lf 12416622745) (lf 12416622745)) (node (lf 8657838113) (lf 738667312084975628) (lf 8657838113) (lf 8657838113)) (lf 141304359002337)) (node (node (lf 123708011454609) (lf 117659288076374) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228341791) (lf 135800424103968) (lf 4228341791) (lf 4228341791)) (node (lf 136904835899593) (lf 999883785980477466) (lf 136904835899593) (lf 136904835899593)) (lf 3178801))) (node (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118009301034123428) (lf 1035922482765021212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128657491853506) (lf 135805524607056) (lf 128657491853506) (lf 128657491853506)) (node (lf 1859763) (lf 8560136023695180660784) (lf 1859763) (lf 1859763))) (node (node (lf 954862087519273106) (lf 109964250382376) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1532083) (lf 1135017069340753972) (lf 1532083) (lf 1532083)) (node (lf 15101288661) (lf 7305757404690416893960) (lf 15101288661) (lf 15101288661)) (node (lf 14020102025499227619388) (lf 1044957166723465310) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 103914654638221) (lf 1035953271707844708) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393243) (lf 846775145632071692) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 891789697402585100) (lf 1876069) (lf 1876069)) (lf 3227907)) (node (node (lf 1351717) (lf 1135009370343440442) (lf 1351717) (lf 1351717)) (node (lf 35738222010401) (lf 135800692539428) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906726115) (lf 6936768493214165762080) (lf 15906726115) (lf 15906726115)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 8264852997332330070040) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 999897535378866224) (lf 141300197728433) (lf 141300197728433)) (node (lf 8523735143) (lf 1044923081460154400) (lf 8523735143) (lf 8523735143))) (node (node (lf 95118293082253) (lf 107215269789760) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884109) (lf 8412670146501176623132) (lf 130304812884109) (lf 130304812884109)) (node (lf 696403) (lf 140754065293422) (lf 696403) (lf 696403)) (node (lf 16980549813) (lf 1153018270220927024) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893321) (lf 878307492533633076) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730989123072213014) (lf 1035953272043389028) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 8707908112678497615880) (lf 69825498701911) (lf 69825498701911)) (lf 2089087)) (node (node (lf 14966579355) (lf 837755302262030364) (lf 14966579355) (lf 14966579355)) (node (lf 11658900736126696718364) (lf 1153057303689166860) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1099008067021611172) (lf 6493974574551758274586) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 9298023787849274884120) (lf 26940786647049) (lf 26940786647049)) (node (lf 21743960068) (lf 103361475477555) (lf 21743960068) (lf 21743960068)) (node (lf 7315726385) (lf 8560081973902582349860) (lf 7315726385) (lf 7315726385))) (node (node (lf 11879456909) (lf 878307490654584856) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1035937876733116456) (lf 1450033) (lf 1450033)) (node (lf 6510272597) (lf 7305604282303086018568) (lf 6510272597) (lf 6510272597)) (node (lf 141303956283625) (lf 9445777904215524180028) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10404369013426501156891) (lf 963877535526600768) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515577) (lf 1112473779482869768) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479582) (lf 6936696424625011425292) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 8658083961)) (node (node (lf 123705863954589) (lf 94569275457576) (lf 123705863954589) (lf 123705863954589)) (node (lf 7084401006900703232156) (lf 98416626352154) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8121032807) (lf 792718204194914330) (lf 8121032807) (lf 8121032807)) (lf 3424553))) (node (node (node (lf 13356032135) (lf 3359091) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 6862945485923151052828) (lf 128104447402121) (lf 128104447402121)) (node (lf 127556839325832) (lf 135802974486598) (lf 127556839325832) (lf 127556839325832)) (node (lf 2023669) (lf 8560289139485441769508) (lf 2023669) (lf 2023669))) (node (node (lf 12147957907) (lf 878300893987373086) (lf 12147957907) (lf 12147957907)) (node (lf 7084346957107568115856) (lf 116561655726164) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6107586587) (lf 8191093033839028895752) (lf 6107586587) (lf 6107586587)) (node (lf 16980599003) (lf 1153030364848832582) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223397517) (lf 1008922877850550356) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 135798813736968) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490593) (lf 792710505600253964) (lf 141302345490593) (lf 141302345490593)) (lf 141304358772929)) (node (node (lf 8265006124671624773776) (lf 138550009004156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575599) (lf 1062947929088426016) (lf 12953575599) (lf 12953575599)) (node (lf 1117020816129425608) (lf 1153006175592775706) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391797))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118009301034107016) (lf 9150368772665060474908) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465223) (lf 140749501890640) (lf 5436465223) (lf 5436465223)) (node (lf 8389599349) (lf 891809488611885104) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838675991) (lf 1135014319756378152) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025198314593337380) (lf 1008916280176803898) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16980336797) (lf 846751504118808584) (lf 16980336797) (lf 16980336797)) (node (lf 17249050875) (lf 1153049056546504808) (lf 17249050875) (lf 17249050875))) (node (node (lf 1286285) (lf 1117019164512288870) (lf 1286285) (lf 1286285)) (node (lf 1126003273486450842) (lf 98415686582284) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7047258149) (lf 9445624755439914237964) (lf 7047258149) (lf 7047258149)) (lf 3383707)) (node (node (lf 10773348927598900822020) (lf 1135012668878323776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35737953509409) (lf 1112516662316040228) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315742821) (lf 8560081971703559094304) (lf 7315742821) (lf 7315742821)) (lf 3522881)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 1008900884732313624) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 135801498091568) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449976937) (lf 8560289137286418513952) (lf 7449976937) (lf 7449976937))) (node (node (lf 918828892453732493) (lf 123158389719136) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1062952877965025420) (lf 9150620974244193681436) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1761367) (lf 6493884492663606050824) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 891816087694917692) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416393353) (lf 1035935128759353396) (lf 12416393353) (lf 12416393353)) (node (lf 1515671) (lf 9150548947436481200212) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 9445795890026731372552) (lf 69825364418591) (lf 69825364418591)) (lf 115457138711704186634616894)) (node (node (lf 1318945) (lf 963856091828633628) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 806234503587856410) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798886) (lf 8707583863400931000346) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522845))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 31339370061833) (lf 7896161310237346398232) (lf 31339370061833) (lf 31339370061833)) (node (lf 1468229559387799623) (lf 1153024867290284083) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 8657903697) (lf 8191201135623248773156) (lf 8657903697) (lf 8657903697))) (node (node (lf 88520417976457) (lf 1008913529116033048) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362477609) (lf 9150620980841263448104) (lf 4362477609) (lf 4362477609)) (node (lf 6510272537) (lf 693629116787933192) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284664) (lf 999907975236288582) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 837756402579759250) (lf 1116999922857476160) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639541) (lf 1112485874110955528) (lf 8120639541) (lf 8120639541)) (node (lf 6510338129) (lf 8560009903114404757516) (lf 6510338129) (lf 6510338129)) (lf 8658067577)) (node (node (lf 106113677910161) (lf 109962438246440) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298010295745849426076) (lf 806241101060374560) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7047258153) (lf 8560136011600552755226) (lf 7047258153) (lf 7047258153)) (lf 3244331))) (node (node (node (lf 1188972292462395396) (lf 3539315) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 101716168319113) (lf 9150341751067296202780) (lf 101716168319113) (lf 101716168319113)) (node (lf 876635) (lf 135804584968272) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 1044925280886259748) (lf 2007219) (lf 2007219))) (node (node (lf 12147990681) (lf 1008913529518686238) (lf 12147990681) (lf 12147990681)) (node (lf 864788446912512144) (lf 126457260376166) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1794259) (lf 6936768480020026228744) (lf 1794259) (lf 1794259)) (node (lf 17114816699) (lf 1153043558988234832) (lf 17114816699) (lf 17114816699))) (node (node (lf 12684861595) (lf 1026938375871692886) (lf 12684861595) (lf 12684861595)) (node (lf 9150449853405299277976) (lf 693631316415168524) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7181475939) (lf 792710507613519884) (lf 7181475939) (lf 7181475939)) (lf 141303956119745)) (node (node (lf 303139) (lf 1144009972528431150) (lf 303139) (lf 303139)) (node (lf 12819325087) (lf 135800424349728) (lf 12819325087) (lf 12819325087)) (node (lf 1117020815994978472) (lf 1062934181837635610) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359031))) (node (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 163834346553390) (lf 900822190524940316) (lf 163834346553390) (lf 163834346553390)) (node (lf 7449731143) (lf 122053173428275) (lf 7449731143) (lf 7449731143)) (node (lf 8389566565) (lf 999895880608383024) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546515) (lf 107214867365946) (lf 10671546515) (lf 10671546515)) (node (lf 12685090997) (lf 9150593972437638709312) (lf 12685090997) (lf 12685090997)) (node (lf 16980385949) (lf 8707754990291166740488) (lf 16980385949) (lf 16980385949)) (lf 16980598973)) (node (node (lf 18144022454295) (lf 1144050657881211000) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738222026781) (lf 1112511163147206668) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307766132963) (lf 76973196574732) (lf 130307766132963) (lf 130307766132963)) (lf 3260681)) (node (node (lf 99517413531813) (lf 1008923973939626070) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288176160) (lf 135800692785188) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 139104127639725) (lf 846764696245076000) (lf 139104127639725) (lf 139104127639725)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p32373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1174047878d1072212c3f69073072e17ec17a856f0af6394c01b826320e141ce01785f91e7941c614f8212a0df41bc761847b1da541be312863d1d89419e274819720cd41b63bd906b90e21e1a834c43108dd417682e808a9e170bbc78550678282419600b80aaa06b061c7fd47bba06a1eea831c53707ca0ad2830c047006a01f282fd0150a1d41763c388710ef6416e089805c86eb0bbc1ba48698b321112423c869108d41660a48d7d029e3fec6e95057829236040a79048a0ab12343395053822606ba42cc8590ca941061b2845b208141168228138a0a300e40ae80cd01e5413e1b28cb8a09b0d946eb504b80320832824cffb1bad411e7fd8dd4a08b002c1405043829a34a2820c393026e3c443f44ff788fe11dc70d8ff71afd40fe01785751e7940f60898062a077060c81cc5431feb044c0d4477d832e3fd2032c8610efa018e032800100c53d6619584228ad703ec7ac44b18f161e9c0d841079fde14d425881011fde14d429b84b10e460c9c0838673086611bc2b58022a06f28941c28a2ea06b21bc3fd5033843e0ad2818c7fd0f4540be1778372a05b002402e47a18f2621bc3d050258aa611cc26e9024a057011c05980ac9f8f13747e3502981663d523d5c7ef0f553e8e3578fa2a04f3d9c372502582ee143a811c3f1035940867f183350d721da280fc3010669407680d8ec509023afa80dc47b08f23b2a80cc16d0a15405e08580eca02b1b641b95013886619ca7e4cfc90f7540461aa8422a0071174801500f816a3d52806c11b00fd402e1c987eb909e1faa804c7ef0f1d1e9e42787a6a00f1abc2585005816a3fcc00780aaa0070d9413f500189ba14da7ffc4dd0aa614da7fec047016602aa7fdc0cd1ed53fe602380b901553fde0a8808e9feb033427481409fe711cc05a817101353fc6013808c9fdf1abc355853a9fdb1abc35585329fd7066c1f280b09fd30c9433785a69fcf0bd41074fe5804e017a3ccc84f0f311c1637c87050ce50b5e14282d69fc7103c20f83349fc3118c7efc2f305e2008a3e9c8390fa53f760c785349fb711d40504fd984d6047c0414fd78316063419a4fd584323bea7e9c83910953f4623685349f9f0404257472d8d560f84396437187461b6438a430b85de0e7c1858371007a07ec06680229f9b1b1c35187350c361c727dcc2ef1f713f2e0ef8f0e9f9321bc3bc4fc78aaa143a40dc81b08c13f160178485086e3f0e3fe88209f8300bc7dfc08d090a3ef63c787ef10513eee1a880ea9f730f7c1b84fb787b6109235fc6a90d7d3d463548f509f6b02343c4805f1f2721843be487d9f2621f2792c6a91e493df67be82f89f670d74792436d85ce04a41b64fb185ce0db27d7c7f11f5b21fc43e4fab838e10a27d4cf9d01191ff643887fc9f4f3c443c24fa5805e3e7e7cf808a9ea317547a84fa3891a12c27d0c08d1f3f10dc7cec78f0fde20123fbc7f70ff221ea3ecc8690fb11f9e43f87e69f37088c2d44f999f160be235ec6a90ba21af27cbc6450c7618bc7734f1981ce142a3eec243062e3c643d947758eea1f7217cc2e505f13e5635586d30e513e4e43f88628f7321543dc4f91841e0a627c7c7f510cf21a44334f7f85de3dfa7c6c7b910aa21aa7c5c7d710c93e260d48f878f0e21c43d14f858eea1fda7c1c3db08553e062b1858c9eff0f541b848578d521a441a886bc8eef1ddc42b86549efb1fcc3ebc8770fad1cb636f872c8fbf1ddc3ef83169ef71fd43dbc8690f6d210e43f884290a721544294f798cd60cd27bbc2ef0d561b7c3394f7585da0c2a7b9c84310fe1eca7b8c6d30e553dbe0b681da9edb079c1174f6b89c605027b4c2ef0db20dda7b3c2ef06e1291618b8f190fe1165e3548a448b231ab411385690b4d10b62c8865b0b2d10a6216831b08513d9606681409ec71a642c64f618eae0f6c3964f5f86b209d27aec1691eb700e404d4f5986aa06ec091440d883a103419a4f57852a11d401d809c909321243ffc8610ffd3d5623980390fc705dc04d46c386ae1b0a3e5c2af062e1f2c43487e2889710bc2254f538d523d461ad86c29e9f0d4c1ac81d89e9b0a1c04e4a478d460f4439082af110a1f3642a87cc8b5703f40914277844616aa138c271063a09da521c35b0d8129065208a43148e12dc5254f4b86ba1b0a522c35d0d81290651f8a450972290251fc4bd098628fa7a4c68d0d7514c6082853107ce12bc334872c8fa31e1c43887d09e8f02ac056808100fe04141f183591e193d167a08f4390de1eea7a0c7850ff610dc24a80910292144279fc575005610e279ec08d0ee31e243b887ff08713cee1a584269e7315ec21c4f378af600c421c4f358d2619ca3b9c7730f853cce018843903ee3cc64018f2f90721ec23dec8710f793cb6274846e9e1f00b4787808c9e5700c411b8f29808a017a793c5eb055209f2792c68b0d7d3c8e01882390aee07d2790c01900263c7e13480809e3b0d542154f1b90ee2162403c86f100d3c6643f87de9e2f096c0404f158f7621bc3c24f1382320cd2788c86f0f253c3e0fa87890f5f21843d740dd81aa03740114f0d8d5a088c19a4f0b87c21b7c1ba4f0986aa07240914f078d563c1611585ac957f16c42df8abe9e07088c2d34f018b6215742be4eff81fa12ba592c26704aa0cd2353c6a50d4e2c9277ec33906fa0fea77dc55d0b3d) (ReplayFast.packedGroup 6 0x3aaa856c8070ef142ae01d8287013142a6131807ca14f1ffc21b50a58ee609f242ac855201e358a851c495086d42860ef827ca13f02d47ae509d809a008a843d0870871426e3bc88070881426613e90978f8a206a84ac25d05c1424e0178090a12312040c78ea2a11f05547b2508d8cd2401a82fc1dd20dd416602982a5016141060f38022a06b108416f501b8b36110a80ac03704b601f27ecc361050121de013808a90ab215443b818f1d46120475448559d4e21547eac87f1cd5215642a88769e8f00bc21b487790ee3bea77eca3f03b521de43b8ea70f0a063c0c38ea31b7a217e26a885e9df700bc0464a3f822a047419a48779d4e21dc2ac8eab0c423aa243bcea710ee21fe3128ea890ef05b47538e6b1d5218847558421017a075a43ac7f70ddd21c602980b090df033407648618dbe0f84817485f8bca1db242ec25304ca0cd242dc05301552166004827c90ab02f405580532081213e013905890830bbc82f483f808e3d1a41dc0351fb11a963528fd48e3f132451f46b58d4a3bea2cfc6a50b3d1a8635086b48d471a8c38f47218d461c8238ec6a30e390bde17282f685f70b9417d4839878a3bf23fcc15520691fbe177901486e70dcc23b901a8f3f1fe43cf47c58fde1f123cec7ef0f391f8643887e0801b21c400647ad90e21eb226dc83b09b520c642a8840905f21dc42c40c990ee0322416c87710e920ae43b883e8f8f21fc3e347ed90721fb240ec84f10591dbe430876e90332184415480b90c2202a3b6c86f0ed91dae437876a902f21bc418465590be195240ac85d0ca9204e42d865489b720bc26d4483903a120a230c81708c1204640a84608fc3204c2304791903211823b6c81108c10c5e3f0831681931e44064400d8eda00323b7c76f00191dae3b5800c9f671aa47d94fcd87a23f327cdc6ad1f353f3e2488fce9ee31aac7b846bd86b61af27b0c6ab1ec114c635585309e971aa47a54f498d523d22361c6a90d85290e3548a4284ef1ab413b444d885e1132394c6ab0e510de6177837886ef0bbc1bb47318d561cc2395c6ab0e55124e21884928d831aa436046bb8d521aea397c6ab0e5d16a635685a89e0b1ab478245ad8d5a16b22d2c6ad0b493c0e3568f028b4f1ab42d34449885e11222b6c4330ad907b617881ec9dff1abc77f44ad8d5e12b225ac6af096912be35784ae89671abc2594fe98cca3fa2353c6a10d4d422e24a850a906f213c41b5089860203aa843c7fd0ef5421612e820c94cb1384532507d817a046c830826504a63f5c83e81d0a10702f40c38f6b03ae005c068840b083602a4840c2b1066941fe24f84a31d463f7626e85551fb941f67eb80bd08160b2419a804f015141ee0b6811b03b51e1e4388786a0f3155475150718f120232837c03d0419419e017857b1e791e1e3c3808c8097012402550638b32176a025c04b066941667f2805d068a1f7282bc8710f0e023a7b9cf7304854126019809a8f0712ec02e40878fde1e0a042c085001e021a821c0451fc94076022905a8007000c80e90419d3211fc7544f1b862e195478d87e0a03b11dc31e8e9c8427098419a420b8426004c1054f4f83260cd2532c4df0ce5041e00581388007000c08383728f1f00bc79e4373a03a11f423f8edc820f11dc23c863d1d91000e5328107000641242ab818f0156013c028803f1ff213748028fff0a6a3fbc8378727093e11fc6858c731dce35fc01383351fc618dc0468f4f03b23b8c3c7835d20421fbc37383728007000c532d07108ee11fc5324ff784d60cd23d8c7b102a2410a3d8cd3b029e36623c9c7730f35000e837847f2092041c70d8ee7000605240a690671ba9000e23f8e1b07e2415c0be81971baa410423f9057032e37540be86371dc617e47aa847f1c360fc422d8ff70f1a1e143c3883910de21c43d887930f4604dc09a81a7070a002c001810b03ee394c0898d0b04c641823f2c3170ff21f9282bc55309ba0adc05780ab00a2418a824c47720dd1e564388794a08f13a40668146a0070074078486986a6108a426c4c314e11f0e2ef85dd0ac616b21b9c45d109a203c3e1410789ba041c0c780b50172155429a837320e211dc8018d7d20b23ba4684808f0c82009c3c787871dc21fbc4388805101e1dec23b88691a11400e838847709ba14d431d86371b02343482b8ee5004e023c3c787870fde21c4402880f0ef611dc6868869808a127c21c844500be15bc2cc823110950dce08380b9016a41bc23b847f1a1635fc013808d0f0e21c43bd8f2905760dca3e1c5fb0ade21a42ec437388fe137423b8c730aaa063c29b87230e4e1f0c0ad837302851f0e23b847f0172342c05a8d7f004e02343c688390f86400c6ea50258d6e1da2425c4530bb5041e26e810720e211dc83c884b0292053482381972049411e824863b1eca374a425c84b020e41c423b80b320f20fc415b842902ee2a1e2298a86a04b374c7cbc63b1bad29967cb8eea820f212c837847708fe386c0838149029a37540cb9046820f11dc23f8e1b07e24094373810702fa065c8208dd4820f1c0c7ff8751020e05dc532410789ba154c29a8473012a025c285848d020d41e670c90778c76387283ac02f20e71dc40475071a0e23b0c3228ed4a0e318ec31e8ec690970adc837847708fe35fc7738e1b0c6e0fc4771815108ee11fc7738d7f018a)) (q (ReplayFast.packedGroup 6 0x135413e8ea3054a02c48a3c19903360cd28a2c047017642a48a1c0ab015a047c08b908187c6420278bc037008e02ec78b51418922401a89fc161019a3d94076810b226942be0b080cd028912a66b18cf1004e043c6ff84a91c7a419c7538471215e05240a58dbd09c603347b28145032e0654751909b1d3210bc23785f1205d42be6b184a91c7a043c6ff8cf120ce3a9c8578113004e30a46138c2b185a3e940458499092e1e343c4878b0ee63e4c3ff87a7203a416c031843921723a64004803f0082010c11d856f0ae63a9422585a12242437c05885e1226a36f489ed101050144d60878dff02fa065c0d485431d4544a6894901c895342bc6b18cf1004e043c6ff84a90292052c6de84e3019a3d940a2819703260654751909b1d32014c22484af0cd240ba84dd01d008a11f4251909a895342bc0878dff19e2044c6b180271f4a022c24a8789007a3e4c80e8e99095236f42718161019a3d9450880f3032641ca857c10f1bfe358c8578453085e419c7538471226a05240a58dbd09c6033489dcf65032a44e62378145226f1b8481751359ac642bc0878dff19e2419c753847108a6014c08980271f4a022c24a878d0f121e2c3b98f930f4e416c0049121016205f40d4853d0a9e150c7558ea30e0e137428451298ef641ac43b50af9ac633c40138c29185a38f48948e99085e014c01e84a91b7a138c0b080cd1eca008c0c9819503ce0cd418080f3092a3e82254c10f1bfe358c67880530226009c6138c2b02963e940458499092e1e343c287890f161dcc7888f930ffe1e9c82d80630872002400380410086448c75184a908e23a9c2f29134895313742b782311ac633c4013810f1bfe052c045878b0f4e1e343b98fa5092e126424a8053085e044c6148c27185630b423785e1225644d475384a902fa06a429e854f215e1422254c03d085e014c01181e710b602c406282b30512082c1808309066a42442548492a26b052c2b89111220209f41a082a52267069c898c17d016144ae26e803d003a033c107830901b64244285912b0a2144be067912d894e124a895c5530daa1c52894c43d08a5449e0fe8022a24b031c80b51238306135409a5121854a3aa488fc5eb04f9447602780510669406e23f901a9e9f06547a7511ba07e358a88cc0cd22123d9288bd09108dd445610c8f730d49444e00c820ea22317941408f15011d21be0b0886ea21f015c19a510d8866437a885c4710e1a127428851098a220514883c3df0fdd441611e8f28a0e70d3c0914855805e15d4839410f821e427c42a510380720282880c36906d63c6a84fc475213d43fe23a82950076028287ecf231e5e200c85c50fb88ea030c147809ea1cb1c1c792507d8d224392087c10f0236043c83e8c29185a43ec873c26b04ae439a87dc10f01724182854c03721512c2e251859b161543de0c78ff8a1cf3f5c7fc507d821e046c6b1802f20fa043c752816d185230b487b90e71c7943de05c8047006e43dc03e50f98ab2143a87bc0b9008e093c12f8fd7015207440e983d70ab2109283ec10f02da30a4616907ca1db00bc873c5771e7942462f885ef0ce517b62518440821f358c67885ed021e43b277ec5eb1fe2402440d410f9dfa39ac0878e3d02da158283fca650ce641e62f8846e9dfb30b461488551d5202f40b6907900a6439c42d80ad089238f40be818d031e062c0c39091054a0ac424f85eb03be0cd47518dbd04fa106c26a87c1106e148c29e8efca0f321542388ea9004e05b474c804508fe41fc220880910161ff421c84370ade12543fc8dbd21ee178423688110a16135483c50f788e230a461690df086611bc26890f0a1eb15bc21c50f38fc220ca878c5eb0fc143b675285ed1ac643b4735862b1d5143b605e90ed00a6216c056844b0892063c0c582b121df169c33684aea1db33c40138e99008a3a647528ea910aa11c40b6847f0b3617ac22188090ffa1f8421b84d1092a142c2ac86271d5543ae118805ea1d3110c2dc9042a1cf161c238828904ba18442ef820b0e1a1c1c872c3510d7d438e00e820c8edf435c82145ed9ac633c40b6845308b2438c7358561021e38f22b0c027046e3fc43c687891e5e3e4c3ff8fe500c610dc004810b092a03d60f982f501df03d400880ee821f16bc0138ff10f1a1e243b987ff087210dc3428495092e1fe46de810f00120a9e7938ea8821f00f47c981ef02da21542fa8c271856017c02e8345046a042c08780ed018e1dbc2b0857d107a1f7c3bb8369054e17b413f437589c2138c1ba50e380a621546148c2d017a216c0568ea9031a063c0c58187054a0ac484885eb164a3a8c6de8fd709aa106c3c882e10ee60a2413e81df1c7943860c380b0a0db41b404650df88e2181c834c70d0df629948348672a11f061c84750dd87ba1fba86dc5eb0ed9436679590d7a0da3fc286ac4710e0e181a869c02d03be024478a8f26888b12ec22250d18ed21d9c867c6d30e61433605681b301610f861f086df0e61079634285eb08fe0aa4793881b04fe079424486d1102715f44188812a1970244864cf1504f9431e7eb80ab015e013c1598334a18b02ac0278334a187123425750c184b20b82789c1211e2542fe3c2808aa17b110421b90bb900e1fea85cc577087142de08d807ca16b161c30550b38f123e4c79450b18a4620dc40650af8e0e) (ReplayFast.packedGroup 6 0x456401c809b016e39ac05085f503e6014c217802b021e37fc14d84831b7a033401181dd03f603cc0758495021610dc4018801100a1dcc3d38087227e018c15282b92265120e015810f1bfe044c2418ea30a86060c0d487a30f4a1e547c98a11a2461eb6003905a890703548ac8039013602dc735802b09ba120c3bd87fd086e125428585530c763aaa241c515021e37fc3d681130bca03548ac8039013602dc73581f3087a00ac6138c2b20b6018c0048041008608fc54983690fca284440187fb0ee61db47938482942307cc21784dd142211ba549c00700120a043c981388f5b07cc217915909a211bc3d68dbd019a3d9488d81448f5b07cc21780d509a211bc8ac8039013602dc735802b09aa3a8c549877b0ffa1eb2549c4d51d46043c6ff811303e610bc06a84d108de17948ac8039013602dc735802b20b6018c0048a11100620043b987a7227e0a0415c812f034d284606a91590072026c05b8e6b00561eb621b8495229107ce015915901aa00e474c804514223a9c23a90ff013638f405b8e6b046e3cac0ef877b0ef21dac3d687fd018e07cc17a90a301e52846508847301a9284674c915d1cd6043c6ff85f500060114015805922b21794229811320b6426c508877b0ef23a8c3fe87e1100e10dc2688441092a30b425c8a8f152614442a98fb2a2bb03548adc0b71ea944c61529130a2b305dc06a50fd806243f2798cf3103e9455e1e687caa2ab11fc878515387ee45460cc80aaa29b424430548119016204280bc02b086e017424a9016a293035401c81770142137428585110aa617fc755863b1d4d45161028f74a28717943f04ffd83363ff289fc5e504f9441e0a29107028120fe026844b107e112289bc47302ca026a89ac33f0d4144ae19782b4a2431eec21c511b832a44da853c50f0a161a5436a8672a1130fa416f4ff787be05127eac82d0dd93aa60608d63851e0272616c4b7088112a6113856903d903566b180d5005a043c6ff84a90292052c6de80cd09c63dac0a28197032a419c75384711082156c383808d0a221e2424a90a690ab011c05d83f710ba2152254c0d51ac600b42548e6b01161e343b981df054d30a617a81f290ab047c83044a981aa077c6b180d5005a12a402380bb015a024478a912083cb095c7fb40d58952011c6148c2d1c7a00dc0f2842f01aa033401181e710aa05247b58193032a0cd408f908890ab358c6168c29095238f40f290811cd603540668037085e011c01181dd005e02443c68773054d03566b1810f1bfe36f40a5802f01161e2c3d3911b0216035475181830a8606a206ad11b03ca358c71e842f185a30a425490811cd63f547538471021e37fc6de814b10aa00bc045878d0ee6011c224803709ba129c2378ea9212244fc06a910aa2373f5475384711ac62154254804703ca112c224810f1bfe30b471e8dbd029610bc01b808304c63e9424a912b09ba3f3c88d512b885e11bc2f78f02a237008c0fc80f09fab30b461484a91c7a42047ea4ea589aa12043b648559ac6043c6ff8c2d185212a471e81e5210239ac6de814b085e00dc2278ea5005e21540458fa51d4e1e343c28789092a1dcc78887ff087211c42b7911b00f2453426884d508de3a8c754912b227d446e6b181e50952113c752810f1bfe36f40a58c2d185238f442a8ea71f4a11c4017808b0f161e9c24a842f008e216c056817d07c6446c085811f022e06a40ce83350a7a13740f380dd0a15446e0f2885b0952011c05683e3185a30a471e9081006e01f412782b4a103011c05d9143202941e615980a88eef052c26a81830a4620cc41a8795101604d4003844087ef02ac84080ac83cb3a642548e3d006e011c6148c2d07ee079406687771d4a098c41d80830216045c83c81491ed6065c0ca8ea309660cd425181e7128e008a83cc0cd1ac600bc045878b0f4e058489a8f6a8eef033474c87770292138c7b58145032e064c0ca8ea30966128c4a3911b1d4e40bc23890788eef358c0178777011544fe254804700461b360ee8f2683cb38f41fb86cd0bea3a646b1810f1bfe36f40a5802f011640243c487ff0f1a1dcc2548f171cd6309c6158fa5087207946b1802f021e37fc6de814b01163a64752877789523c5c8a88e6a8d9b358c0878dff1b7a052c8a443f79c7a358c0878dff185230b489f8149029636f42718f65019a065c0ca81451d460fdc753847122162104228855b0b0e1c1c28886070a4f126c84843f79d3211f40be8d63005e12a401b810f1bfe30a46138c2b185a4514735878f207e02342bc85710f0a1e243c588170ffe20643d38437092e150c25184950a4e148c07686cd02161ddc0d784cd10c60fe41fb86a0a2a33aa43c288070f1a1dcc80d914f80123c9a89fce3d227e17d46b1802f01161e243ff84390f1a1dcc8048e991f4a12a46148c27185630b48a28e6b08a207962d781e51d5145366de8471095200dc023914d00460774153514d8952011c0878dff185230b40639123026a3a8c0be84dd015611bc03c912aa28b45142285015808e02ec80a513f9ac600bc045878b0f4e3e9424a84a9006e4524271913ea293358c2548ea710aa3a94131802f01161e243ff84390ade1e143c68773185230b46de91451cd6000c8a4514b897606a28a4cea7095200dc0238c29185a0a7c2f2820d04161db40ee81e70602))) (q (q (ReplayFast.packedGroup 6 0x1d6c1ab8f249f5f1f6417c46a38d8e1a8a79ccfaf1e7148d67a18f1104fe09ec22f8106a46714f429952318ade41d2916c691245948be1ec842688030d042008242a45b0d44360522b86a21a447ba5229876a1442913c14f06ca02441ca87eb8fd61e2a912c2a505bd488e383829ea4431edc121521f8e26183290ec42f086246e290dc89f004548663a68f249f6f0d5c3aa8fb682070f8c03f80810206047c10f8334a42f1a3c2cb41918e4e064429b5215875a10a2148c17b0521484e0ef8f268e231c4433947df80821f7a908c0530045483e287850b08de1c4437f849b20250a4601d8290a41b0654066913885230a44050516f8bd645ba905c1ed0045482608581b0a097003c825520780321644225510580524412902c47f23c1480e026844aa403158c2d249fd8d6627f2856d0ad00c147fe0b681d6a3fb0f1c3e551fb808e09941298fd7015147e63b98280a3ef11cc0b29048a3eb0c1410451f382d610641e051f1849e079c10451ef8b16160c33951ed8162070405651eb85ce0f3c3f24c2b8056208440f88230ffa201c7c98c2b08711e462f185e9102511862f2836508c21e443cc87730272002c8c051e988ea0a5c04f50b1808a128c8588440a3cf05440484fbd9e223d0c09b827b02fa3ef28f2c02b086d478e2a58484a3c3011422151df846e017a845c1492115076605581d9009e01447f151dd820a12ba8edc5870c11034e0698492a3b302d48ebc18f10b547567d3808aa3a7104416c51578e121822860c411218138f626e85531c79443e8ab82809e37117413e8281054a0aec1e680b10f9605f41a081ae80ab0154887436786ce3c6a8e8c14f1511473e022805c8fbf010c3ef5003807a400c10851cd812e0a7a8e5c077024547262a785411c41471e0ca902ea38b0f640ce831f084d470e217846ea3831f5417c51bf8296424a8dec053089146ee1aa8426a37303f480351b786560c6c091499f934e267425c899e9d333a6402e5113801e444a8dac17d0a9a06a28d9c9a7098626828d8c477235f153424251ad807a03c48d5c01d041d46a62a3848480cb01943c451a78462018a8d2c17901dd0396239817b0141036607280d90045466e31e86391ce92c86257871e956f2c8455c85b7156d44d623c90258a7e121256ac4af08992b3e17782ed22692b1e8cd8d5495871c0c8124ac195822b54563837d159d2b065608ac9070a2b0a560c38107162b02843c02b210e46828d1c4391f8612128d0c02b00b927062e189c0a33f05cc8cec70b0a1944d60b984190e160eea412c79910493e767ce8090962715fc53249cf93a2273c25e89d481ff03fc0114a3d9a9615ec6c54a3b8d8e45ac377882d110128e651c8b13147612f451e4b13898212fc5894a39961228e42648b0c95f30e3c1c18af89f4319f489a4b238fce21ca590c5c30b722c6a58fc02f1f412c7601e80ea9483172c360471f94821c7c58e84bf09762c8258ecb1f098a2c8a38fc4c70e3e130458e4ab5956a16fc2e18b18956b2ae42de8ab4a337128c6ac51998c8a38da8cbc7870a8e3c3a8cac47b1cbd45ee2388e5d22f6393a8c9c08d0a271e2483587ff104210dc24284950a7a143628684650a251e1e0178786a3230f8c15a4103820603ec03f4ea980663aa28c7c41505b946360ad8f6aa3170d9440d87c504fd462608e841b03b5461e29285eb21e5461623a8f5aa30714fc7e251818bca0a028bfcfc11a9545f60228440a2f7188c72f4ea988ea3aa2521c6590d7d18462ea8a428c1318242338610a2f31b4c2948f60a2ef087c2e8826ea2eb14a47b086691dfd3dee0118fdf044a0cd2200cf7b08011b5636a86d708dd45ce1ae8122a2e30f4438e516f855209fa8b6c053015945ae363871ca2d30e2c17c4f3987920ff22ddc5bb15722adc2d98ab48b773ce42e085bb162d3ce658d85b516310d163c4906b0ffe3ce41a28438a2cf13742375115805a02321f3c3e70e613fde24990909e9b00ec7a64fd19fa214cc1f3872a868b01143bd880900ba017c2218345222920ae7fb8f648afb090c415857ca2cb02f40c781d8a107056c841453589ba14d28b1cf01105720ac3da516188da142a8afc6a11f1e0fea8aec03902ee02828acc15d1ec945262a68e9920b53ca60138f28a28b11dc2a69133a03a3a6674c8484a1f705c487d4fd989c605120c4c7bd20d617943f0808d09a200147ec814482ab05540c48f64a2371aa42ec50e9831e02aa851c18f03ad3f2638385590a1e11b43034fbd854a02ba794c08d1d4f41ac7538f0f90421212753c0450f0a1e244038f9300ba12fc2204ea388420b8274cc087105103260648316985730ac2214e6b847a3c3a71ec7070a1107d60ef81f49b7b11dc01387871b7937fe40588229b7b01143bd880921d133c67de808c985716d479441f38aa6143a087c5a30669035606a810f19e200cc0f98149016611cc04d410f81aa11cc087487f8ffa10da087c0d503e605247ad80b71cd621fc71e823703be043a43fc1f301aa05247ad80b71cd607cc0a480d521fe21fc7534c279f92018a549c69b228907ce0f98cf120520352153c855058603ec83041f3a2b203540f98ea721fe38f401c847503be026c05b8e6b046e043e0878dff0226018c3bd87bd054d07ce06a847303e5120e21c82b990062014797808703ea002402f41f381aa) (ReplayFast.packedGroup 6 0x31c2188c02f05d20bac04687850ed600fc05e90e920d620843c6877305ce0a0493c845d18fe324c2a2848485cb04ec13d8ba108e2423c144802f011a1e343b98f2f05ce0ba414092790bc22fec959908a84f700bc046906b10420ba43c687ed0ee604ec238831306220b9c17285f5050209ec93c845d08be0abc3e4882d07222c7c2428b9d092a14f437387070c9e0e54913814902a2142c2718b988c9f2f0c2a88cf88723194c32782e705ca2f2406a8151072a0e441fa86ea973b00bc046906b10420bac3c28f1105ce2c7c24a84850a7a142428684e3029204e42a68b9882772e740b9871305d60b9c174802f011a1e343c287731e221dac01f8f1504f6117422f85e1054a4ad428982eb05ce2e9c058817d02752e76389908f052611c417582e7005e02343c28f111e2a117c2f092b702724ad45ce92b324bd4ade017808d0e263c542f0845d02924ad42898bc902962e9a95ac02f011a1e243ff871308e23aac24a843b256715bc30347eb81221fac1c852b182b6061c8328f6aa55f097c03e52ad819a057c01e830501e54aae02380b91ad94a8e236850ea11f4a8c601c56f0f1d2e8617582e7005e300c8478ba1029e022c3c687850ee63c4409c845f24e1423e09284e3211d4aa60cb8ffaa54f12540774f1585ce0ba40178f14a54b1194236860ea11f423c5d052a385ce0ba401784710c16178478a520d9ff6058490652a188b2112a94fc18f015d0bf617e820aa53b1a6c7ba50c59fae431294dc55b0a1d4a662f785a6a52f1abc0828334a2371ab488d52959f5210ea949c4710e2605cc7e35291a3760b8207fc04710ba01cc07f528f822e418293bc02f24ed4a3605d80ac9e6300c479851fb817247ea3bbc47d0eed457e15f915e87fb1d041fe50b188fa42c27e4c4711f914a2e015905a9f170cfc7c541918aae0642920c73f2481479e01391e6a2ef0d6c8bb50b9806242e2944c029217142d614490b49c1311d4704525587b24952925c5b1249548f619f923ca3e300dc8f84a418d1e29028cfc559233d1a9607e91728b6b16d4352515d88e64572148c473052148ee1d5923aa50f1d647d9528581fa3e8a7e7c6af1f9d1af634686bca5071c4c238828d0c194a06182820aa4ff17ac140527d8e26182293dc53d0a1d487e238921ea4f317ac938527785ce0ba42f58f15811a3c541404fc39f8610e293ac78d24e717ac8fc525f805e497a938c2e705d20a02937c70708e2143a936c4e302b6143a935c7131d55497e046878d1e5e422a586c4a30d662c32781c449006a10bc06684e31ed60514011810507be481c113883b066917262b185c91e0547d62aa850aa33700f48fa508b85d20b9401681f6a01b3d1c84590929ff705847fd4ebd85ce0b940a883f107213aee02291a09d6f11dc8f04eab89c6059c2884e09852e02726e2c57720e935b601a900c99f30fb47554c4586ba1afa3c3c18d03c90fb66b68e0907da33e43c388210172011c8748c449adb35b475b8eba9adb3af4410906b0ffa11c40cf919b1ada00bc0458f470292052c24a8dc509c61df42ad850a9d7b3af48d4c47b235d1e1e8cd87871ad9466e1f6902919f13ace31880d487db3acc6b683ed1c12466c84f8ebaa3373adc06a51598f061102759ceb31d5544ee238850aa1af035c011507189e211ba759c02b19e249ac7598eb78c463af2759cea107da3aec2388e0902da121429e850b09ba14fc7594ea1892a2c7a622d1351d6531060158f3c903311e48d444cda082407a1f6c11307da3adc26691a087db0fb46b680d50056153421c90750ffe05240a588231b8a497c24244cd822603541f68d6d0a9a016426684591d6e018c118856f008a3a8401f802b033e311462090710ffe20648f2849521ae168475e847b0c46121475d882108e2437c835846d011605240a5850b1b8a1df42ad50d78bb21134358913aa0e30fb46b6802b20e13ade1f690d71ad913362b780451d4200fc06a854d0226112424f91591d6e16fc031877f103a16f4266515981aa15340898ebd08f612144118f931032018c26682310d62177a89dc49f0999442601f905aa0270c040914e6b83be15dc7354e7588de310e218901287db0fb47554c3f8022005489d43ed8a9a11cc015926b090a208441187fd1f26479424a817722ba12946e283ed1d661374288901d1d4210bc23785ff233512962398177019a138c884915887db49ac2428f5510421ff48f2802b08721a1441487ab10463e4c40f8817187e310c26a81830fc2148c29280b70abe121c3658e750caa044c82d84a500c606bc021823f07da1f92935c47b1d79466e75d919b1ea9497e23c925ea02f00fc80b52698c7a0352933c15d0ef9466e05b919aa4cb262426089fe8d771a3c35d4f2988ee3ca20aac4e902a9498e02285eca4c3201c2f6525f8efa3aca92ec0bd23ad496e15d805e9e633cc421c5259892a3d1a92bc48d095942ce859808ca4ab06ec8dd5253874643727c5d23d1f163e82928c0cd027d41062178057208117b623e85eca49f030c7ab524d8cfe1b242fc86eca497086c30c86b4a49319e42e09247868e1a82922c7e70fa9490e18282109f5f1bbc7d78878a2bf0d042e1867d0e92457a308c68f0c21490633b85c30d4148fe34182f887fb0d0c33b83810d920ff43fb86eca47b19f417b523b869648e634b8f74a46f)) (q (ReplayFast.packedGroup 6 0xf42664815854a44fa06cd2e725be036493a881508ba11ec23c8e8b20a638ec79b857b10063f4c23981770bf618e437381f31d2d414e01d934508f637ec23c8e8b08ee39ec22e802b09ba0a44829849523ca200c4028773010e4b72829c47b08f23a2c26e84730c7205dc8298e96a5bb416c00492dc902b036493a8815263246bc41087fd1e6e217e3118e3a902b036493a931901b249d440a885f1032188c745485fa4ea03649a288150c4620843fe91e5092a207c74584a510be36da40ad319268a46bc14884dd08e600ec015882110461ef47c99347085e11bc2f0905b0012188c96e44db89b6205296ece7325ba0a041b28db6a68f44cc3118e7aa68b188c6755261a4c21fea7b9c5b5043204447b95343a36e3d9a9a0c6e106ed49d606c8ce91bf200ac749847b0a9a1214410882308e61e543fe8f9323ca416c24a8009000e12940bb8db526823a2493a9122a683137428585530c5a3a5299fc18309aa1492899c54d005611dc899533d829a0e461b2839081b318f406c533b871e3e2a99bc8210ffa47944118f93103e201c23b917d09763aea06cc0d9265718c47165309805640726d4c805010e40f206cc63d01b116ae7e780f301da0d3c2d540d981b236a499550538aa6142a732c29b22b936a67328da902261534242845d20a608dc031877b0efe1ef43d390a1054a0af498450538c62398a732cda9103219147328003235d3996239817b0a9a121423b8ec91daa1c2c0f94da990421ff48f2849522ba0a6c25288290f56208c7c9847302f6191481e8237057e36a4732870b03e6143472c853d0306414a984c87102fa06ba06cc63d2656036499d930881b30a4423984dd267618c475c81130a9a121432293071df210bc029855302ee1df40f9850b1ed24cdc6ef80d906ca28ca99dc291104220a43fe87ab23ca12543188eb9022615341f884a5036205346ef53398462083a99bc02103d211bc36a85f2a66b0d940a68a7ca66711dc02291e100be4cc611a86b4a65f05340d8532d8c62333a0f9c4dd03e54cae31e9322a65310bc906532788e605dc2885325803a03ca991c6311a394c76079801d042120f63188d748d6b3c0435a8843107946ae0bc8305086e10e424a856f234a03cc1ac91aaa5cf4b9c98e90291aad4c76814931c8c6f18dc3128ee2a45348a479b532183be4c5a914d22910054b660be83f1029a4b6426281a6a5e7047c979531da5ce4c7498fc6251afd4c7697390291af94c6e773862b1dc14c663118dfaa2570cac89550a980fe42a422853178af63cc298ac3d9075a108a989c38b1f154c4640f881725954c3e17682f1041d4c3617982ed01e14c2e26a92c8a61318c440c8ef0a60f11ec23b8ed2a60b05d404c4117806a045c06580eca6071c2c2a9850ca60315bc97852ff9e6e1ffc41191b0a5fb0a9497552e18c7a4b8297dc15f02894be625192caa5ef00242f652f581f60cd2979c30116394bc6107820d060a0a7a084c11701960422977c18325b14bb679b88030ee64bae2f290a0a5d33d3c7fd52e7a0524b7a972c6310c863bd2971c4950869043e227883b021e112a96fd2df1aba4b863118d5ea5bf18f43188d90a5bb065c066814710e241041ee82b4a0b305f482c52db803a08228d2c30523494b660a69022899b05847fd80cd01e6064c0ca84cca45315ec2f29228a0cb065c8328146a5af3f3c01152298ee63cbc0fa82bb21411296828815d08e6138c8ae922909494b560f38f4e84a30fe42a481ac8427094410952d381a2051a968c4e30a214b3e7ff8d0ca59b05341b2916f0f260e42965c18309aa148a964c14d08c147ae8f58654a58f429c237519190b646448b652c582ce1432961c14907754b060a881aca41b138c90650af89c642ba95fc3f503594af602380371fbd449e15980af07b20b72103c207224d438e00890e2a5770bb41788210a5730964180820aa51b0d946ea4a0b808e4a32504ca090b6e282a8a8c04f22a14ade35586af031e14ea95ac42f08aa2262959c41507814ab6232846d0c19431e863832f254701441fb50c7817a431a94bc0bd00a6216c0c583f6a4ef1ab435780530899050e0c38142a0070a242c3825d2236082c1769002a4eb17ac3de87e1025649fa92fc02f029e0d9493a8090a34f02f4159818d0151423e23d84771a01400e05e900305620acc845d0c520ff106c13382e0a00702f405680af05b6013c0c68b249e3f046c8304f15851a49f26f6cdeb0c5a37b2668cccf0c5a334275ec4710e264a8c94142659c62151471140ff80e602ec8b682b30562216c2178047006a4a3c8308fdf023e215494b86ad089901ce05d916d0566216c023826904ca03fc039844b08923fa40828f0c81ff099413480bb22da0acc158885b085e011c7ef883f252e1134356859101fd324e023803518ff11440404c7183be447a61bc47120fd30ae238860708da14225fdc47f22f92f6e0228c2a978703348834bb59f8620625d3c479174313543b64b9d860a400c1058b998216469a3e4d2ad1971194e022901a85fb096417e464f808e02ec8a9439189aa060c09b4313808e02ec01a8f1e86230bb417783be85cb0bcc177814484f715bc86f413b827609ec017808d0f0a3c443c687ed0ee60bac1738f1524f2117c61b8ebd17b61fe45da814f027109ee09d827b17420b94383831124ee) (q (ReplayFast.packedGroup 6 0x15bc01b81150112125431b82631fff4bc40ee8f2723020d843c890af251a0352778c0d9005e3cf406c81152636098c2b78ee7006e00bc044808d0f1a1dcc366c6cd25e12b6e0a581a8819700f418291ab02f2032c0794791860a05e499292f0822b18f406c8adb022a022432286311df2398c88a8789163e4da47c984951de21fe487b855502da467c6ef932305463ae40a7823714d61314031411581b22b6c97285af03de00bc044808d163e4da43c28789092a12644038f930ffe10e4318856f0c8a18f46478c8b1de23be412f803d031e15540b684dd26ba3ffc99181910ea24ccc0ea8ed3022a28fc4388213044a1e42995c36524692b6e31e8adaa36b05842864adba6560364017808d20d620843188b1f092a46d49728089103215347e0864508ee3b4c7788ef90aa62b6c8ce82a295b7274456d844f018946d631891b51c594dae710936988f24d9e29f8fc0a36b036458f802f25ca023483588210c621e2c3d384950112153440c8fc10c8a4c1c6478c8b1de23be401e84cd0aa6377c0a58a8f018a347442d811323692a3e2278adb151e05e414f52e58c7a4b929b2c14f02963812981c179260546760bc919ca6c715349b0c4771f814d7e9748db0873b0f541ce87eea6bb05b4286414382b6138c0a14c91807a02243c78c911fc91e46106820f053e0ed43c85353a68a1e3a9a8c47d174143f60ef90fca4b73d3c43851d59ca6496c6d2512382964754891534f886607a401153458af615d472745e997d62fbc0f244d38bd2134c3b64c29985203c2891c14b22454c7e30a8520a61721f438e434588ee0d123c8c1730a19179e2f38790a6030d2c19a52e78ffe42e296fc4791de14abe9888818a1b7014c2258ff3a2da08ac8c840d9a1b600e406c8ff321b5499e004913ea4b7178c75250dba1b64c7a914c36522dd47060b480eaa31b063c0584c9184624c02567cacf192143c61b28996a1b7036480792dea15319a4803853aa0ef43c44104fe7854a4bb27cbc5771e613c4e6ff85ec86bf0c041af45398d5e1aac29c4c13855217ac0ef9098981f0bfc1af4a11a1b61fea042c44b10b6168c0c6818b03ca3c4c0424849830e4632417c11b049d1f3638587688eff10bc8b6885b031a3f5c7bd822b07df3f3c226424f808e02e40908037215201f4217927710b6093c95e818d2189048601b8121255d0c5e10f826e85230f5c212425f806e02e40238f1f0236093c12f90a91fae216a092c3d70569036697380d9268a4d3c0928df305223a0c71a83171cfe0fbc6d88f3710061dcc26cc5e503be49d414043ef9e6e201404387fb1e2200ac1f7814d14210fbe79b88030ee63cbc3fd857b005617940ef81f525d62e8431d82811e6608cc11d84810d060da417c82af0f9a1f6a18bce831c6a3cdc4018773062e36c40cb81651ed6005c97e80b0862f3a0c71a831706f6399218bcf37100a021c40187730af6303c609802b0226416c03180090bca08ec79991810c760da434187df23810a460928e83269e0c5c73f8df3005611cc14880d5213639dc217920d1d0a36c4240930a862f04947418c0f1be6304c9a7802b08e6137414880d524ce05dc6d8814d06ca0c5c82d877b0ffa10dc24a850b26a2154c1fa8e86862f0d940a6802b0012001c020804323021efc3e087ff0f3210dc21c81330272125424c84970ae2060426c9351105e0fbc18b463b887221242fd4395872a07747f34125a69e04943bf8e190c763854015847305223e5c6cc84a5092a483421b842f0ff6382c818c80724c53e5e70c8e15052203542f284d506ca386c240909722dd1e861f98e1c8eff04949a787a126aa1dfc3f4c6251ca51dfe914829101aa0fc401c802b02ee40c43bd877f0f2a1ff43d38437092a12943f48f96a063044c914829101aa0fc401590770a863e5c7fd84a502fa12540d79031086d48a63128edca0ef053483b47a19db6044c3d09352a24b05f47fd448d891a3bfc07547a18056426c761842f0a860a4406a8473241a374c1c8c14d07221e8497747e9830605343f49122a0ef060c02e81a7000e1e8c3ca91228fd344940d34125a69e1fa4092863b024a4d3c3f492671b3200ac14880d50bca0d9483b8495086e200c4028773010e09fc140800924b541de0bb847309ba142c2a990768c7700ac9148de4824b1fa49a781250c753e5e3128dd48c77499c015863b092a10dc40188050ee6021c82d80091e4e375231dc17709ba11cc933850b0aa63e5a092d34f0fd20494089802b0c76200c4028773010e416c0318009057644fa31dc17709ba11cc9aa802b086e125428585530c7639529adc4a708924d662e3844c824b4d3c3f4812508e613740bb829101aa0fc40a69359100620043f687a7022606c429e850f0dce0e4c312928ca6b30a4406a8125269e00ac21b849506ca4d4258ec01d16394d5e2f1847f0fc14d560158f370af60ae611b82b88fd34d3c70c87e902264d4e728823700c61dec3de8e512693077c7938ee68fd31fa49338dd28fd33864239829102ee03541f8814d06ca3b9c15492350c5e1fa4774934907254d460bb84dd08e6142c99385531ed210a453e534f9a12338c9a6c6251a154d2e3de87a2a6931b9c0f95347801246029a2c0d9263f35f498f8d56a35700f48d591a4a5bb017402f810b046246b28d5d1ab024549d61b090aea0a7) (ReplayFast.packedGroup 6 0x1ae481087670df21cc2068c2a52632034217fc5592105034688c82c505860bfc15982b11e2e48943118beb17de3354953931b01a20cd298dcbef25f31ae422987c2a54f0acc15880bd0aae4594862845306ba1f0a88cc2a526320acc15880bd254e0c7c19383332189034688c80d110914a9e15982b1017a188c5f58bef20fe0cd217fc2b305620a9405e85f50112475c93b885b030e062c98c92f90542188c0178beb1c9a0cd48ea87fb086e28fc0b582ff254d4c6679b87bb18e14be693b80bd20fe4a5c96cc62317d548963118e549e374bac72f4f179e36118631c84608c671fe46e844618c4218cc771424f89aa053c23041199e2e093c228811902410bf614282fca2b315ec31d4f1ba2b2097405e802f0c72188459080d50dd21fe478d8dd485af105416b5159817a4694912862122b202f4017916d058a18e4946cf3d1ca54896310928d22b3456479b88030ff61dcc40392d9244a18e4978cd0b25bb498c76252d9817a4bf494f528d817a49dc31c907f18e64a5a912c6391db946961348f1ea2b318e47295119a2b2446431192631b4a202426a9356a2b3188c72651198c463912844c57b0aea3982811c57b0aea397a5dccbb717720cd25a7c61f0c423b925a6cb4f169a0cd258ec3051639405e00e801301e540367fd8dd49fff419c7334b1d963a466a7cfc82f1bad3c6e0a78f1a9e7b15ec79b88031e5e1dcc3c8d2eb0f2207d278dc0910f1a1fb44178365054a42241c94b21882a2c82749c56f1e793a2635486ab0ecd3a0e06a8e71850a4a026fcc50d242e1da26dad0091df533a63858764992315bc21d4b21850a0b82547c3e703a921fe410849510fd217e2ef85dd0ac616521a2c02f068920be1b2814f246a42fa40ad06b0ffa40323c8c2312449133e35884ce8eff08a47bd42518296060c12846cd805e1424287849502923e7a31bc4e302ce143a12fcd131e7e3bba0e0c16109c6446207ac04522b103660b092d08007000c07a8e831d2611ec12f863701b202249b48b1f1f823a2424a84c30c5a14f40c7815503823a540b684dd0a6e36d43a6919d1ce20a8c0a78a708c6f03d400180d91d06097c4178ce926d23a2401e802f011a1e247c987ff163e05b4590818f09ba155429b8feb092a05546da81c120d620840448e931ee211ec8ce874d090a39c4261814f053e29c212fc00301ea3a0c06c8df90a9a3f0423d8e92842701040218f1a81eb084c07a80d920ce000c42f42138c6e014c06c80f504be00bc046878d0ee6188c9b4821300063a2c366918c8c6f036407a825f005e02343c48f93163e188c3c884c51d7618da109c25f00b2036404480c5005e02343c68773042645b4366c2a50d9a44fa109c0f50f221534109425f81b2000c07a825f20ce217a12fc0030efe03d43118c1d183e097c675479181b203d43118fc108ee18da3bfc0f500060364311877f26d23a2a3bfc0d901ea188c58f8495207e000c109854d1f8218e423b86371d2e4c0c0448e8f1d2e39cc675855302a22a3a31bc0031cf5084e07a8003263103d600180d901ea419c71a41b989f20eea07ac03d01ea000c06c802f01122c7c04684950f1a1e143c48773100e3e4c3ff821302da1fe45908db10c6e39dc3669181227e0d9415280d522da02c40dc91a48d9b00bc04687891f261dfa31bc02f0f063a12109c0591be6031482d901d001239dc40a916c81eb03d40018e3520ce036208ac0910ade1dc207ac00319c63054608803701b200bc044808d163e1e3c81f878d092a15bc740877304c61e44978829f01aa07740f3820b23020c041b2935e8197077492f400381b200bc08a80cb0c6e000c68482131ca208dc7789115163e042c3c68789092a3cbc7c98fe502da002407a4213822a000c77381150006036431b8d090fd23b0c0f78c6d18d2032c0178ff1163e1e143c48499092e1ffc21c87f90ade374c1098edb1d4a18ac2f342139fe21e343b98053007a31bc6358089031e155426e8fdd0a6e12ac3158feb1dc2084c36647e9805e3fc458f878503661e22001c637022a03640018c9126aa1fa2648d06719a92c8600b901680070364001878e8367201c7c98782800715d42b780d90c6e032c08a802f011218946858c7318ea3b8c7f88b1f0f1a1e143c484950ee6201c7c980031dba498c76281b310e20a9489f877f8012077464841b380a600f40c581b30efe0c748c8400398ea31cc01e818f1fba155426e849f0a6e000c02984ab1fd6084c7ff40039d8a45f40228003060a4b720e0c55526b906ce0d981b903822c7c24a80ed019e3f3c590844d0b961122609c4d51825048605c8047024200dc87b842f24ee4af43bf40cb822a03640448637018a408c9468d0902263bc40658e509de308dc0329114819734240178ff1163e1e243c584951f261ffc3d3901d01963b0c06a885b02fa3bc2946c0d9251a1e3a933d26720b53bc60a88ef0a51b15ec08a87e9007a036401781150c6e02343c587a70f121ffc8118089018a2c7c24a928d0c4a31cc63a8ec50196133442d80d525b23752946c02f011a1e247c9901d2699408e08a8e190c4a386a3c1cbfb008a1e0a31bc0d90f1e036408a86372046394488a878d0ee64d228d5c54325f1452e25b914aa047045431b857b0fd13bc61f881a7098a408a31bc0d90f1e036458f80d9005e3bc4046878d0ee6))))) (q (q (q (ReplayFast.packedGroup 6 0xd041f582430f661f1c157927924be2eac4d74119805e04621b4c5af020e06341b49067005e02343c48f930ae221c480e8e448ae3063483381070ae23934833802f011a1e247c9878d0ee61be4857928b06c24d1a2b8c5e502fa419c5f68be90f1e15c42bc81971b4a052c017808d0f161e9c3c48f930f1a1dcc58f8113251640f424b81a7001201040218341227926be0a88113251640f40d3804100860d041f587dc8fd3054481c4369a0ce2fb45f4802f011a1e247c9878d0ee60adc15285e504fe44fc1b0800903c60174086884f06d242bc6d246f99b4a47540a590be899b3e1c045418d820e03440c6825d0425063608380d1031a382c3f48e1a8427419c6f2418d820e034470d802f01a202343c2878f0ade2c7c8338de50bc6014c2178bcf0c4238741098e15031a216c43882c70566438c95c803d0aa63dec2558534842712545e58bcf1d4a414c6cc418d82fa00bc068808d0f0a3c443c687730f1e15bc0cb8d991ce21e4406a41078426041c31180d1211e06347e042ff980639c2083c21305fe419c93b80d1005e188c3c78b1f011a336c5aa856f092a1e1412e8f11031a3f0401e8e7108b6133467b8cbf02a20d9408391108bef4da466542138bee084c37c4859a21202c2109c02f011a0adc2d78623068a3154628802f011a1e2c3d387891f261e343b981130a9a4a2c81e8fc1001200fc10946f98bee00bc04682b70b5e188c1a280d10df11e460a784008df3188c70845f785fe17dc1cb887102fa1e3c2b7862306be00bc046878b0f4e2c7c24a842f00a600f47ef9277022615340d48151029613346e145f7805e0234835882105fe20643c587a70c46419c1cb887102fa396c0cb81130a9a2b6c6d54397805e02343c48f930f1a1dcc152913f00124a2a17fc62320ce03446f5825d05fe21c43c7856f01a20d7c01786231c0e05f404687851e221e343b98b1f092a0e5c2008da1032e4da4711440186ca46040058132872f00f47038bdd24ee053c2668da086bf097473842ff805e02343c687730f1e15bc31180d1054a179413f83611ce2381c41790af1b410b5e3ac907c84ab105c16c424f8dd20fd41cb41bd8a9a3f020c6c54d199d04663c7808d0f1a1e242fb87731f26216482d40d1817a0344023824f023245b40c6825b006e31fa0c6c0bd049e00bc0c684211f3e0b5c79e86351cbd063605e80d10232093c78b81bd169e32548fd8f1e8233093c0688119054a093c78b818d0842095416bc24f017a00bc7cf928c84ab093c152802f1f3e408c21c88030ee618d478d418d805e422421c88030ee6063430f8c62849f034405e91a4837b31e43118c96831b4bac73340d181a202f40c681bd22da4a7c1278ee31a163b7479f87fb100e4bc2127c0d1031a02f40de916d049e08c401786351a3242cc767424f817a06f40c680d11e2e40d412741bd837a0954142818d017a11644e64255805e3c5c068818d049e0a9405e82b704aa31cc63a80d5105e0bfc6ea4255805e18d468c8eb5105e02346ee8345030e216c767424f9dee18d477541bd854a06340688f17017a00bc8118fff087210844018f2f0ee63c6c3c886351ca506360688f17017a0adc2d781bd031a097481a82d6831b02f40de916d01a23c5c2fa802f1ffe093c21082df04620954133818d015200fc79e8fb519b50636229818c837b16bc0688f17017a0adc15881bd03de097416b8b2106be4be401780d1054a0ac415986f9056e02f478b82d70842067c229808d135e27c44df878d079210043b981e3227d1be60c3818b177220bc61e8c391fad0d7e0de825d017a0adc78b80d10b5e0b5c590842105660ac4152802f23ae49dc42d818703160d7c8628bb9105e30e216bc02f1a423bac2f2808d068a1e1476b91d710b63bcc0c38ba71bc106f615985af01a23c5c05e82b7005e3ffc210824f1e7a394c5ff8cdb037a2c940c5808d068a216c72441bd817a034478b8fff049e0acc15881bd25f247fc86241bd811217d405e842105c20a8415982b124ee06f494b424fa0ce2ff20dec85b23ae0c6435c86f9037a303a068c2d7017a034494f916d169e0dcc2108ae7049e0a1416e424f817a4a7c3fc861f0c463b6406a824f1ba12b9e22a802f0c3e17d42168bad15ce10e431187fb1a0e3b04818c619100e481216bc0bd01a24a7c8b683732062097416b9035017a4a7c78b8cf92232061c05751198c463b7c1278dd6a06302f4068916d253e40c421082df04aa099c2299119015d4896752881ea23308c42fa818d0cca3f5c99092d8831b06340c58fd71e1a195c33186a90b2a175a818cf17244a3cdc31187fb1a1a3b7c8188ec698c74c6473040d181a20a9430f8f9f169e4a9c3118c6318ce0bfc88c52a785620acc05e82852182188c30f8c6718c6431288cc02f0c460354417861f1ba13e7e3c78bad8c464d125a7c623169d0346068825d056202f488c8f9f1642188c06a92f925622eb28ffc6ad0d52114c2ee4bad854a00bc8ff882f175947fe01782a5254e0ac405e8fd7084215648ff52f986424be27cfc25d054a3c5c05e8b210ff23e7a958c0bd256121264248dd6a233034412e82b3054a3c5c05e802f23ae49dc42d818722323e7c210835f252e188c06a92a7905e2ea21afc6b921a206f41af4f9f9f3e33e288cc0bd16413e7e01786231f3d1be674490c5063e) (ReplayFast.packedGroup 6 0x137423885531b813ad650580bb251e418408f8eb517db0a3417084170ab62fb275ac2b3056233a402380bb1d4f40bc857819d01552fb6238871317d93a0e238846f0bfe1b3270fc26908a138366388e068627282c05d8313139b0b0c4e6431386260da231bc7130c6d370638386cc8e231bfc3884ce98cc23de2649c49b019e03b2632c471203116ee2d785bb0b2241ba005c133026e002c22f828098c74d946e081511b3d31861d980f098bb09641268334824f03540a88e18801b049c0064c55887215bc3044c5183e2271a61ec4770909303e00385ec97ff3dec114833497df1c1c2ac8c2a97db182495685718ae2143a5f4c14f01212f7e1b28b9c97ab182430582e105b617bc91b8f050bb12f4e7d9923703b52eb62d0844c97573a842884b9d88b611748224117806a045c07982f306692d3e0ef925e95cf11ec0de4adb89ba05b48fa49af88e242bc7fd83df1e2a40bc3f785f10c0d216638385590ec9213e23b8ea68fd30a9441747c98c0e1f1e23685108f2315bc83146f987aa0b7a327c821235d15c60a4923088931c4c78a9283255a17bc8858592872f15bc5da42ff889e112217ec6f50ce5063638984710c1d04560c681150032034401782ff01aa0bf40a880910f121ffc21c839726890bfe00c818d207e419c31183971cbd084e1af82db05c20f5c20691ba831b00640c6803704d200bc17f8115042603540a880910f121ffc21c856f261e446c84042ff842600640c680d117962f3c84042138032063401b8269005e084c046878f0c4641ac2b78821261e206480a80ff023e46c47658c570c9d084e00c818d01a2188c5ef8bdd2101063600c8047017609a408a802f01fe4a3c830811f031a084c06a815101221e243ff8f370df1084e833862326c639220c6c0d10426006405d81150bea02240c68f3710061dcc97e82af85420b6a0c6c0d10c4637aa08ac5f500320634157825b02290636157818d26a50bf670b861f1c3506360c682af80320abc13482fe855f00bc157879108722014804809102960dec2b882fc8f2315ec17e43a387463aaa17ec2fd003209a402380bb251e418408f86f997d62fbc1fb42fd855e0064134802f20ce02343c7862320d615bc41088191ce22ffc5fe8e5b0c9e0c7c18d8854855f006413480d10df200dc142835f05fa2f3c15742fd81a2006437c828501760bf431186391c611be606890671bd6188c6f24115850a00bc08c8e71029204522bcc41719d1057e0af8f648ae310e440187731e5e4bb42f281df03ea18ec79991810d060cec17c86c9079a49147d844d98d5a1aa42ee439784b60da605d80ff19250d7e17682f104110d160cb80aa85fb105c84a42afa02a096c05d8305251e047c8f8833505660b6a12fc439086e15bc24a803d050a0c140bc931c83d307a42ec8f050866159c23741e99e4a1afc347851083c70bb49804019803207a40f1903f1a0d078e81f81e900323b8c01780d11c2e419c3c7856f1c9e02343c48f930bc6078c152878b0f4e1e144038b1f092a0bf406a825f1ba20abc43887831d810abe0be81970fd23b6212fc08d0f123e4c3c28f110f1a1dcc3c8901d02fa21c476041e3811a1e247c9878d0ee6393c6308c65056e09fc13e800903c63f9402e8231021a39c4427836301a907a600c81e9207e188c68c41e9803207a4017808d20d620841578819031a1e243ff8f930f0a3c443c68773056e188c81f8345163e12543c7856f1d9e097c438819702fa37743c88eb505fb0a145ce42af831a00bc04687891f261e14788878d0ee60adc311903f068a2c7c24a878f0ade0344706887102fa0abc1428e030f2236740cb93691c3d0abe438817d17aa2f4c01e92b9173a380c3c88d9d019a41047a741e9803200bc04687891f261e343b9903f0c46034415292671c510636311903f20ce397a08cc03d060a39c48cd801d03d23d8c0794107882e0f0200cc119020e0abc17e887119f60344664818d19aa179412e80191a0a00bc17f80d502a202443c293511ff632e217ec17d0232041c0688cc9031a335412e802f007a0bfc06a815101221e343c287890ee63c443ff8791086e32e424a80cd02c2064c076901301e50abe08c810701a233240c68cd50bca006401782a504ba2d1c5a482af012205440a580d519721f2473890af093612742c0836f0ce50abe6858d050f1a1e143b98ea504fe093e93a8cb8831b00bc79b8803100a1dcc80480910296136465c4019820e04645a38b4901a23324017906719aa09740c682af0162014402780190f1e023417a856f0f1a412c3f6828501aa0544127901f1a1a1c9c96742af8232041c0688cc920ce335412e802f02fa065c65c814b01221e343c287890ee63c443ff84390ade100474140198032003c0178209041e0a142b780d5087205447ce418d820e04640688cc920ce33540c682a50bca0974017878f011a15bc3c6877304fe0d84738904701aa20bc65c418d85620a945a38b49005e065c8a38cb9029620bc04880d50f120bf43ff90f48233041c0c68369023200bc04687891f2621641cb818c82331e3c2b785af02320d7c06a817d005e02343c587a70f123e4c3c687730bca49c483387e9056e31744d741198f1e15bc0cb817d0b5e0adc1af80d502a200bc046878b0f4e1e247c9878d0ee6419c089928b207a04640d380090086)) (q (ReplayFast.packedGroup 6 0x16ea0d9c0d5087a01cc0b081b302a2114c533427f81aa066421e8073022a06cc69483650226114c50e9343159506ce01592a90555066689980d5033200ac13f8289083a06cc6a4441d83d22b745bd427f805606cc6be41998056011423f843d00e617d408a8ea7054244cc06a8d7b083a09741638f9d1a521ec496484d504fe13446bc81990162013c5188f0b21520dda518d13308fe0d947538d7b087a28c43fd88071d6906661b2817d033606647b38a3110061fec3b98f11080128c601584390ade044c22985df22e628c27cec03d019a3fec85781612552028c1ef902f1af219647ce81c101e6118c180830a883b3a9c08a802b008a11fc0398b7b16ee03546bd825d1f3e34a43d892c909aa35e48a8827f054a02b4057805103360cd43108d81083a0b7a13fc365022a3a9c6bd85eb005611fc21e827f246a1efc3fd880b087247842b7859910953e7e5bb8b7b007a03347fd81612552064c6bc8f9d01e60c0495192e89f3b125493084369ef301cc66a8b4903d13d160cb80b0887710ec3c44f3f8c4618a468b4f3d8a7a3a0e3838c2a8f9b105c3e64e7588e218da668cb1f011a3f0424a878919a214f43ff87070872358e2b78c2a9787213c04645218e0e1822245c61918e10ab605882cb01550aae84d8d78849f11fc25192630e32203441b852083d3456c093413188ea358a093c5fb049e03240bc8127051a1c4c1888f1703d1049e02280311afa03e623f808d0bd6077c3c687850ee61dac3b680ff02620d848578dd2819300c406a812708e2032469d8b4f1b32138c857816106c22f0c7a280fe819303540188add019235ec0898e828193035456e8b7916ea0114018847f00e617ac0ef8f3d087239d479888030ff60ab4155823b0ee6201c3b5876d01fe2fec098848b01f2032279ecadd008a00c423f843d0ade26bc694836501fe1efc7c9880b23c216640898f1b88a6018411885da95bb00c40d9c1512251049e0188d7d024e184c3c2878903663e92127c5fb087a01cc5a38cc91a12329412780d5051a3c5c22a8d070aee166c56e920115bd3c5e3898179051a11c493e9283255a15fc2c2846b0a22126c61b424f80e60544309878d0ee62d3c12780fe9d7b02dc706c475051e00e404e45fb9c1a04548ad8d4883ef077c2f18fd31e5e1dcc2fd81f7070a03fa754c36501fd3836706915b1d513ad630c91e09d5301cc79b8805010e04549848ca4902320449314ea79e7e42ec3294c3f88e644dc2718165187d3a0e022823d215a406a70fc347048538360398cc91bca3cdc3fd903125d933c6836901c981f18a469f4b69a12206325b0ccf11031282e0a786128c2b13540c1814b0902022c3c28817174e18542924613805a024221fc613087d273605d808c8c9f23f40f88906823f03f425940ff83be49fa05dd06b0c9d01ce02380bb00e600d407f811f141627347aa8b9294172e3c7f08f4c823f02ec7aa811e939b420407fc0bb1eaa03fa42ac28b26090fde4018f2f03e903fe039811f0176353c07f8d911fce35fc31a86391b1a365413482df082e0aba08fc0ff00e6047c1fb8d7d0c3f187c6bd43f78c46047c07f807310a9047e03980bb04d24a3c7418623017609a4830811f251e03fc0398047170e2e2c1fb48358946060c96584d5029a20cc41a87951016303c09a48558c52362a1b4cb6116ba0cd207fca0b017603fc42a836908a2273242aca0b054a3aa403980bb04d24a3c7068b6910aa39d42b78e1e90ab282c1598b93171e2152741ca0b05662dec5bb885496d3282c1598b6916ce215273ac031224231c270fc471017609a4830811f251e282c159803501fe011c88d88550cde3f7c782846b0bb243943034deda4e6200a21dc7ff0875359e23d84791b0d33a631f8d94991f359c0a68d3e97db13ec07843138df61c342ff8e7480e701cc05d8f1f01fe387c1894121831604825eccc8b191e0cd256ac6711fd22b525eac4210ab2076a039c0ff00e6282c15982b10626045405d845104d24a3c830811f17aa2f646358c6f06692f660398115260e06f25eacbd717b20cd2224c02f0ffa3152153c1791d7907a6146844880e701cc18980ff08a101ce1348bed17aa2fb405d826914160acc830807305c237048dd4073806a011c05d80ab0626113c134807314160acc017808d0f121ffc21c856f22360a9c7f08dc105660ac405d915104d2418408f8ce90e5613740858047015605f4017808d0f121e2c3ff87a7087215bc88d81e9054e052433881a9200e48ca5f6c26901762fb41348a0b05660ac402380bb251e418408f8ce91d4d01ce1898ded00e6387a224c179089137b65058ded1c1b0a2401b835f202a0acc15880bb06d24a3c08f858722360cd26f6ceb51bda2f5602380bb0156065c50582b305620c4c23884dd0e261b342958bd508a210bc226929908dd2f563898471051a00bc05d844f17aa4a0c2b785f108720de44029009012205241df851101ce41826f6c3690626113c75a80bb14160acc8308dc11e2e4a4415982b10176454402380ab032e418408f8ce91b821cac26e8ded1d0648742994ded8176418408f8e0d1bd93c5e05d915117962f3c42a4e0d88e2180c27f81e89bdb00d42388047017602ac15982a5005e3d047a18ded087215bc88d8607054e11ac7ef4ded900a40240488ded18e238340a78da09b83) (ReplayFast.packedGroup 6 0x1e0459e8c17177e0c8c19382ed1016044c4008ba3033a060c50a478180de2cf43c080c50f522efc3ee880b182e197c18c8671064e0bb425781131452289c25184b9181628b402986c10b961132405c319064e048a3eec2ed20a21f72037c781101601bc267c4cf05da2462037c07700de4c32405c7a9182e1e042f18bbf06460c9c1768801174606740c188d700d22a92400c4fb05c91f7660b8bbf06460c9c1768ba3033a060c55247a98aa6178a034c06900de3f7a3c0c5e305de154c8578c17177e0c8c19382ed174606740c189ac8bc72efc2f187810f521534191831908462dac5df87dd075a27423eec9a102960b945d147bb807a08423d4cbbf0bc61ea460282ef05da15343dd86e702f20eea3ddca050e161c4c610863918351ea65df87810bc60bbc176837b0f5227a44f089f3070a15444e589f7244630823d4cbbf0bc6153417782ed13da0df44f2479b85de0bb44cb899506fa26623c0c5e31ea91c9e18c832705da0bcc0ba86378072187e09180ea8bc7178c5df832506460c6433282ed0c3e2dac062800308e218dc5d1814b1f4a12540bc81168c3f2efc2a685e302f611cc30f82e518361c9c26e850f0e1618e4610472797462efc191831905e20c9c17682f3182e06740c188df007203ac011806702450b9627182e48c3f05ec38982970621178e5df854d180a0c8c18c842305de0bb430f8aed15e624e41c18a890bc62b4a30fc2f105de0bb4179861f15d624ac1c48a83159a025c0628035008e008a30fc2ed06fa0dfc5628a7b123a178e04b80c5099f011c265c0351fbd104659e83958c622d521b7c471229a1c3430442ad80a610bc8de844b1f9e168c90542a7850a1c4c8ed42598b0a30da00cc62300310076029842f0039093601e81f780a610bc22c801da37a481c96b4019819200740398018803b01cc00e8115194907a60299277049a096415640f9819a0dbc97d401d822a187c08a811300562ddc029927703d207dc00e8d491e6e200440e80f90c4236042a9919d0f9a125426740f996ee14f42a78d81082e1c2c8ce87cd15861d9424a849b0d621c8c2658673093e2eb200ec17900a649dc039803d04ba39c4142830501f216048cd849b003a1c4407583c1082215ac8a982cd10e107de08980d5255234a40a681f71a921c9c12e803d0b5e00ac5bc8b75056e0d942f184390ade17e41ca87a90f02018c02e804300820a9a0fbc02b0af63cdc0fb88028e4f4aa469480d5022600f412e8365029a00ac2f184390ade17e41ca87810f360174004800724fe04cc3e081a320150e563b987ed072a49fa2f1c803100a1dcc043902d24fd07a62f18d79090207a46948ea509aa1fec79b8d4904be4b2406a41e99af2150c39380d51ff6064c5bb9277032a2c9485783e100a617d4039862103d2360420b870b0ec6172c35c844d25d2048c86182b1045e004c4374727a15e0d847fd817d019a2ddc0299277085e1c9c6a4803d20a6008c24a81dd1bda10da393c5e30af63cdc400863b0f4e06bc1c681a8855b451c15646a582fa3fd22fdc2c710e116ee3b487650d721c9c19a435188221afa0f4cffb032642bc177819524ee2c940b0805300e646f422584af0b46197424d81e920a6217c352835101dd159e2b385a687931a6c33942a7836206a41a083c90fb907a67a78335056602c200cc0191add03268ad806100e603240f48ccd1936332423f802f00e633420f4c07300c203243118cc88193018406481e91e52303a0f4c1e9019201841538f2916c62d9478b8d40854f07a4064806100e63ca4022843d1a6e350423885fb005634cc1538d2306ca03fc3df8f930ffe202c8f284391d6e2fec2b7859909763c6a153d0af03820d8424a80ff0f7647920f4c6230193018421e80731a76045470c81e9007a0a240648e1708aa09dc2cd8ade83d301845e781e91bc903260308d3b022a38645e78bcb087a01cc78b85fb01923792030d15b00c1032e0bc8510817715bc971406180e602ec0658061054e11fc7e085510a8e18a479f8d1b1b82343a153c0730c5232a205dc07300c2032c2dd847f101e02ec7e0853d0aa2151c1538cf91b8233ca05dc47f02a202ec047480f80e60184065880f109718b4657480f80c201cc59880cb0b762ccc78b843d0bf63274018847f08a61534407856f2345203e3838ca108e226bc303934119320d9441a8af70aa6329a329c585162517ee238803d04ba0a2485a85870bde08340f385ad109516ee3118073195611fc0de40cb80c210f40398ca51ef200f406584551a0e04542cd8d0905122b7c13bc2772402164410640cb807a01cc5a38b4904ba04546848f170512161c06a89af041a032c65c441d8c46362a07cc03d050a097418280f88557009c67840f981e600748cd406180c203e413fc0b7036700e442a40f9a26603e20ccc02b02f211c43898c550ff61ffc3b6882309a249ec24241279012186475b40f980c20664093802b01f20a343898fa918a9049e5bd81271a9103e6015804500e606cc00c80f91ca106ce2fd8d7c833300ac12f8805010e4c22030d15b2266011406a80610332054484987891f264a2a0cccd490bf60322030c27f01aa066401581b30f6244a421e80731afa114c089806104ba476c2c385df25724392030c02b008a35ec3298809101e1ff4043843900c215bc118820b245a))) (q (q (ReplayFast.packedGroup 6 0x20043838b949003023c3c2878920d6201c7c98821004a190c318812d0bea2064400904326623ada400cb351e5a2d2a332c025025a0fc417882ef05da00dc95e8897122e249c1c289410c06083c03c893289d3025401282b700d20a640968b6f1002199401b84e890032d0440588011849202e04a8b6f004e45140964801812a009415b80690e4f0a642178053007a3f7a034c09500d22dbc012809500d20adc191831908460c9439380c51682272c7f887891f2620048c88c2490030afc8214727825a132c332d363184901a60128095025a0adc191831908460fc44e58901018a01a4568412d825a02545b19369163e2f4424a839588e205e438984dd0a2104b604a8b63004a2f1409683f317c24da46e08bd0825b025401282b7025a0e5401a80c4872b04b45e28025056e0c8c18c8423064a0bb43d489cb0c0627d401a803d04da1c9c5de412d85e20bcc0968023012a2d8c5e283950c6f0bbc0a790af17350e5604a8b63004a2f1404787891f2600fc15b83230632108c17882ed008e031459c87a91396009c02f860326720a62096c095004a2f1415b83230632108c17882ef05da240444b8917124e03141c289411266180c03c8f90812b025431b8033004a0adc19183190ce20c9c17782ed1002011c0598fdf1c1222544498423112e0df45e28c2507f233e4803854d113a227c2518553185d02961f88896812b00940528095052e1f7204ac0a5012a0c641928025056e202c136866f0cbe0bb40968b3b136e271c0f889d30c3e1652096c0a5012a0c641928025056e202c1368395025a187e01c8e08872b08dc4db412d8c7a2fe2052c025014a18c461c40a5804a202c04a80a506320c9415b826d05de0bb409683f1177a08dc4dc837d137504b6012880b012a029415b83230632108c192826d05de0bb44f089e9137a0e0c1b282370cca1e6a052c2b706460c64211832504da19bc32f82ed16722cec5a083f113961c9c3d489f50147180c2ca40958146025c04a8319064e0bb4179861e8147202c17882f3100200e47ed882700460294051812d004a18c45fe412d9016009440082f105e63f6c4138023007e0e540158319064a0adc136823700be1de45548aa305e20bcc4008fdb104e008c18c8325004a0adc405826d05de2aac01f8323064e077c154876b025a05745dc482786320c9401282b7101609b420888e7046e05d45de82b706460c642118be5103b0fc4480480b90160a54400480f857a2242405c03b05e2009415b832506320bb4108820904ea161c0014801804a1f7615b80028f530bbc17689e113d20e144fb4781968a08dc5f34727937a07c44f0435f850e00ec1af4637806613a2060c63701823d5231bc319064e0bb417981770c6d0b8e0bc82e28ccb05745cf435f84ba0d7a037c4bf09090096037802522b62d8c08a8bd717ba11ec9b48fc117a2152c6e08be08bc712146ff926286231dcc413848485c71c4c18840258f52178c03782ef215e01cc01282e30cca2cc2171c0730f0201cc08a82e309ba1c9c8998ba5029621dc83a8fa50f1a1e14835856f092a1dcc78888210fba121478a8bdf18491f76238853d0aa214243838c5885c7313c8998b50804b009408a842f05e20bcc0298023007a0b8c17790af064a0c8c18c832715ce32046458bfd17721374238814b08de21dc83a85e103be1e342b787731e2a0a041b28c3885c701cc5738b54804b10bc17882f300a6008c01e82ef215e0c941918319064e2df41b48b67004a2e1c00c8b8e804b13740398b31165e10bc17882f300a6008c012831905c60c9c17782ed08e211bc5c785e108f6048c2a68113090a208441187fd0fc23e4c8f2843909ae4a2c03184990ae607c402180410476440451147a9a2b601ba3c0cb4b2266312a2f1c06f0bc6456c19183270a2a06742a3847900e60bc417987a90fba1c9c3c0842f00a6009401147dd89aa060c2a387dd100242c45b848018a2a19ac1918671064e014c42d8871058e0b343988b8f00322e1c3168b950e0e12bc56a86090ec6173c8de47dd804e448c0a5800720b91ea67e08b5c8f03151c5aa861516611c9e0398b5500c22d12332d13316e1178e17790ae89d30bc4179842f213901be0378c1708f2178c29e84e9085e19947ef80391f822daa332c05309d3302c03784e9167a19c419384b51816305c5df832305de42bc5d1819d0306128c55389b111ba01a2274c06f182e178c29e8bbf05de42bc5d1818309aa42c2265c42f009a132a0dcc475034b02cc7ad411789d24192037c5e306460c6417682f30aa610ac61081a500de042c01a8bed01d501be03785e30a7a2efc17790af1746045c60283f5029a1c9c0dc817716d606c482b87a283732a2c1c28a7c822f0c9419183190cca0bbc17681790372045a393c32506460c6433282ed09fe13e408b41a58632178c2a9865f0d7e3084191842b00de2efc1938b3d0246044c3938c05034a26143a4898a8e4f0bbc17683f5206e28bc51b838309fe283a0d2c727018901be5df865f06460c6419382ed00de10ac61081a5167a1afc0918113145a1d2451244cf82ce0b920d2c4cf06460c64037842b0bc614f45df82ed0f0201a403b842f122e22d460581a508ee1214410906b212602cc5b5478180de3084191831908560bb44f082ed0cbe0c6435f874913cd01be2f187a900de) (ReplayFast.packedGroup 6 0x397c3188e370056121441087fd21ea26ba46fccd90e82395c29f87270bc6391a427c7411cae14fc393884f22fd21be38390f8909f02cc8fb47dfa55a143a3a0c7411c6e1f7c72e884f017a02dc6f380191cbd1d063ef8740901702f406447df9c9e1f7c83588210e4e12143ef906b10421c9c8bd91e30a9a39846f3870710151f7e3ef884f005e00ac6a580b319b11f7e3ef886f1a9521fe14b80e490df05dc43f870710dd21fe8bd81f310df45747308e4f051e46623efc4dd22f62fdc5f9808b02921f7c6f38151029639046d3910b0e2603e462180d90936445a3efc14922f61f7c7e387131c81215614b91028c0745740bb8602909f393c7aa8d4b1cbe188c72e8dc10c5a3982413c5eb06ca20060b5881a8fbf053c0aa8da68f7710bc22888988f3b10bc22847419c9e18f472e4727a32a393a301c3130a1d14762388e3c8897011c058441186ae1a341f6c75f0d7d0ede3a093128707284c519838314550da61b483b715fe1cf459343b78e761d2c58243698e921d1c39b8b0085e700f492142f1815a0f8c05542b980620ae421c42dd8d1e1afa0b5c79d0f8a411209fc7950f7a2e743f0412787b60f54372409380a6112a002c0051e4d01a6034809305e605ac09382ed05ba0564178802f011a1e243ff8437092a00943c18bef06d204fc3f48bb6827f009405e916d0f0600bc04680ad007e0da45fe813f18a50da63c687730c5a30047548bba85e3009458f849517de0fb43168c3885bb0b74034809305e605ac09382f105da0da41db8c311cd62f9414487ba876f0b74034809305e60da4093802f004a0bbc3c183b7175e02f41b2882f13d60a948b68454876f00bc04686290f121ffc85c8f93163e2ff424a841086d30c941918319064e2d343148b5485bb01cc049416b804a05ac16e42f380d2024c2b7878f024d0b7617782ed06d1049e01282ef05da049c16e82f306d3105414683b685e70bcc1b4880116ce2d7416e87df03be15bc1778b6f06ca3ccc4e489970c060e3c4f742dd82da0092093c12705b90da63c18024824f1f7c179828f16ce077c5c780731662049c1528c710f7e1ffc31687271729049e5c785eb08f6009433583230ce20c9c8b6929f16e212d43988b7d0a3a0da48aa812686d30c941918319064e0bbc26a814306d1147684c89dd0a3a277a3efc0bd00490b76179802505ba20045b380bd05da1f7a400d0fb00491f7e4db8c5113a50b7601290fb171e009416e90fb166209a43148b8085bb009487d82f3004a2d9c3168b9508420b743df87ff0e4f009441391e485bb17ac85082a5017a0b72179c02505da493c0ac8b810c522e3a0acc28904ba161c105409380d21c9c0ac82f30c62190c40087df0b0e2e3c17882ed01251f7e192831904ea1f7c5c0480185e6190c32280690e4e0564192832306320c9c4008b59169a161c0128b1f104f12545f7480180d21c9c0ac8c031fe22c7c3c484951f26104601e880117324c32179c0690e4e0bca049cf57052a43fc049821085e70bcc59e415988220564179cc1d004a11ec3168c2108e21c1c2ac82f3182e202e0b681f285e700ac012853f090a21fc9ae41598822056401580250c8a18c464a82f3190211e429f8485104205b43fe90f51f910bce8ec8dc1171d056618c832504da19bc32f8671064e114c80381590b261b0455a8c1917e6313411b8477266e2acc55c84bd0909056618c832504da0094405815916d6302c41382f31d7505664058319064a09b40128159104e3cac75d8b6705e7042c179482780561dec3bc87fd100e10e43c88eb682b30c64192826d02b22dc405a89be901719c4193900700560c64192826d011a2c7c3c28789100e1ffc21c856f0bb6166475b8be702b2302c77884bb15650bce17682f300724702400c2f105da00f410747df85e20bb401d829504111ea60b791e88f370bc4179842f24211c9e01a87268f07056c1724727804a0bb4179811b02da03aa05fc0bf08ea3d72034c06916a21a1e039800280d301a423d8c8a80d31a1c5c38003004a02f40348149212641ac41084850e4e063c29f8c7c8e4f1a1c5c38003004a02f4034814921261e247c98785100e3e94015832506460c64193885b17b21e0c6274069804a0bbc179872700d22eca393c687170e0094177872717f21e6c61a814f21e11e6e17782ed082a0a141db47278d0e2e1c0158025011a1e243ff84390e4e30d4567862d19151e063ef87f08e4f0bb40a789950f3626440f882cf131d1a1e01287dd183619960618f54825b0bbc176828b0259045e17782f3022d18164f589e306fa27c2267c5b70b86270a0acc781181504fe016808d0f0a201c3c6877300e611dc221884f09162d52096c415076d045e0ac813e812b08dc1548aa880d3061c09f4025804a0adc00180250c8a18c464a8069099e00943188095025a2edc0a5808f20d6208408b451380e201ac0114095812a00943188b8e89d300bc83a808d0292144a08bc8191b823202034c025056e0c8c18c8423012a01a414c84e90c0a1c9c012812d07e2025415b82ef16e20544047906b1042199406289e910320d9462581171749181601284e9012a0adc034829906460c642118665004a04b427483f1012a0adc034829903de0c8c18c842305de0bb406288970f5227844f486030bfe18144fa868707060d940128645012a)) (q (ReplayFast.packedGroup 6 0x208441187bd0ffa3e4c8f2843900c6125424c849722ba129414a8dad1c6615cc11d89ef01fe39ca220c441011203540628171000626f44f08e688883110406a4ac588ca0e8a4f0cc09180a278413e8ac519f22b2e2a28fc0958b1564383935d092a460a4f0c47102da10bc26e8fdd221611bc2539090937b11ec7394441888239a405c89bc888302e46f78477000627846d6814b0881278695489e11bdd28b6383855a937b37bc06a842f000611c4220814b241a36b2220d09320ea3e94835856f092a20844de8e7282e32b1406a847719be11046a98171159612148f1853f19f209f426e886f145a1df2565ccdf266e0352220c0d5266e00ac83680d508ee1214015804500ba12fc262844122f92b1666f8def22660352561c1ff0de12af610e802290fb159401147218c361cdc1e886a110fa1c8255dc6db0e512ae62f291f895671564383850c9553119c8b041b98372000a553c67d1f4215fe7ea886485fb0bf484887010b0a182217ec60b0c1a16142bf82fc906b11f441a4aa5885e115a551c56503d92a2e018915894fb1964333859494f716e455e4a3d8b8616dc2de8aba924f17347cd46498c2e19223fbc61b0c931c74324877790a6221237ccf6707ba1be2396c1f1094113b60ba87f687473d9c81780cd09da44e2172c329063609b2000ce8705ca000c23a87771bfa00047468c2118463d548ae817709ba0c4c059910b264e33b424d802b228a42448e18e7c85cb0b94188c47100050b967438d6100023a341728adb1bfa4aa46dc91bf1d2e1534835847b1e1d0b96001849d0936000474684dd1842308c848846f093a308c61080011d1a13747438d61085e310c73e86fb08ee06f436685551bf906660c38ff8800300046b093691d0d00064938e97000239f42408e870a8e28f46dc82e5033233b2172c3a3147a36e40008e7d033e1454857872d1d0e151c240855b162a0c4421780cd009a00d401181dd215e0d840b08c230bd60a0c30e82e516210e8e51e8db91d0e151c24080011cfa0664676844f14f5066627190af1d0e10bc242882100061ff4238846f23ca48342f084950746066253dc6291d2128f626a8e87090241dc40c46158a8e00bc30a45e38306052c7c491be8003178c4108e870002358440c89278eee37f22f1c0011ac211f43bb8dfd124e02cc7438ced0a8e178a493c0011ac21ddc6fe8795124e05d40ae8cf9267a36e2493d18500051dde84f8002888342ec7a3400180023a1a0c4c027213500066108c23000227446768a151d2e18a48738e90800314fc251847d0a2a37f42ad8777090a36e4410881f019a41ac40384410002022c0a4815119f239d40c48e9490ab011449347f788ea2152379c74507020fec3fb924c85870b0c8bb45c18d921bb45918fb0876f17040f883b68de30d3491c44038de2192c37943ff87ca433a186c403061a0ffa51bc1cf084528c633e8f991f4128be1fd8f8f1f4128b631e86231ce528a618e832f0245289e3148e72944b014c8b6918d018921be238886e80c3067c03041b5836a4c52511c2852181287693b929687fb0f141fe483f8f3620fa096c16f025920ae066882a8c6f054431b410989ca44ba024c0490211285605c8f1e941f0a248ed4a05868e4902409c10510250406080914093ef00945e549f580d231aa172c2e51e0527c60bc920e90830dd442049ef85ce44024f6c46d214d1df63be80d493cf0a1c8ae49e59f1221da4f1c187017a216a3bec77d1d71277e003928a8efb277c4ee8d6908f6278c410906b21261df463149e388f6277c8d78e048efb27746b489df1c0a05243be89e1a32e09f24efceb90d0e33d400189dd1ad202f401589df04fa475c5e18e9c93bf11ec4ee93671ad127764cc8f5493a7146413e49d188fa011446fc53f11bd272e2a084d5049d043e026810e938f0a94225427d9d6209f475980731cd9270e34380b31ead26e601491de93170a548ae42598afe096213ec9b91aca035413e80b7131526f623d862d090a3cf467c49b981aa09f44dc80bd1317262c73649b981aa38045738eb0936f1c1c956886e935b05a487f4999816e000a4cac115000509f64cc899519e626b46b28e6d01aa009c0468785100e1e343b98eb10c523ab44db8c710bd638fc13e82890b0e097482f49b781aa0a9430c916d1d6e3a6a4d6c9951cda38344ccc0d51d5e188c758499581aa262e3188eb0925715bc86a492788ee3a6248ec2950c15213e1fc8cf88b37166c58d48138a56430a3a0cad715c212e456c472785e20ad22f6c7490bd91b2e39b873d0e6a2c0a2f6c745165910ee017843a8acf159c51e443b887602422b3c5750aee3532250c4a11c9d157e27181610a15148e115856681f313b407c44a18e82395c29f872717e22fd44278da709aa1214410881f20d61ff43f08807102e24742f68e4700a6249c29285230d96127c25091bd08b21a1c2fa855f005e40a46a5455f886e10e424c855f1025249e3a08e5702fa060c0558de7016a3fe46a58ff119b124765f887411cae14fc393848510421ff40008437092e10e44278da709aa1f845fa84990bce397a46fcf130909213e4278e5d0c7a38dc46f807319b1237e4278e5d0c7239843a08e570a7e1c9c24288210ffa016446f842f09c645ec0668161105644e438580d9092a4792427c7411cae14fc393884f19b2) (q (ReplayFast.packedGroup 6 0x81c2b580e708ca10a4928856d0a1a1c1c312c6570dae1bc43bf86251a4a05446cb477f9a5e05446d046f1829a053c69a86251a851b5e0b486251b86381c0a58d6a8caf1b5c3be43098612035c07182ed03724d3c234846b243a124a2b6c56d08ca133c10381490852000c87f922b0ec115b60a48207069e48e487f80028a3349a43be446587da10341ec81c9015d111e2328536888326cc22089b50a2e26c2220c5190a362802206c34f040e108c0f181c3039a1aa435781c9084a039c7aa850d07ef1c1c14f89ce87db081c09241ed869e3dd40dc865b03d9096e1ec819c84270f5c11481e2840f0d3c1f68a5913f60d3c1038f750cae084c0f1840b00e646da109d2551379081e10380df07ee41f4206821304b5103652c89fb01be081c073899c8427081c06f821314b2130c2068213040e037c78489a0881b01dc4d042db95022a142618a8284270fdc83e834f01ce081c06f830905b629640e689cd10ba01dc03d81b901c6039c0fd81e704261abc4cf43f7869e0fb6210844685b7233c90e88d1097212dc46a83ed11a5096e52c825b059f07244d3425b869e048c03b89a6840f081c2b590ae840f2b5c10382cf14b2096c566840b0392038c06b811b154a0b6c6198bb1029e2e0a16dc34f03c60fdc3bf82da841b079c1064207869e1104206929d03fa1a6c2b686f10cc2035c2c3814914b2039c28687150842282455482069413118c234850a8de30cb40a48a5901ce0d3c0e6885d237606e43ae846308d2144236bcc63157915b61a7844114b22a7c167834f05da0b6c1eb86d688830524073834f04ba1bc413489cd0a19103616782ed223611042ec922b20de41f40f3840c88830b3c52c8a0913f60b6a167c14914b2039c1a782cf088207342058a930a1a0abc08d92372236078c2ec85a308a51106220846302922964073834f08e611c42b6850d247207ec0dc8aa980da048a2b6ca59069e21740dc81fb054111060a480e70ada144423482d30ada2aa4167814914b2096c073834f05da143426e89cd10ba41240dc80d7159a07ec220911b2456156c57085d89553052407392d08daf4a8c0f1456d8ad642bc0a482d3069e48e485581fb15be0a241028697059e096c07382ed159a446c2858aa908d21b5c53287150ada2b8622b840c95bf29641a7885d0eba06e492a91bb08d248741ed8ad095bb03246634ad59a86032469c47c788ce1f1a52cc25b0ad6039c1a78a590d2e1a4434d80df215e2b5c56e8ad514cd2b7628681cd159a177c134812295b31ec406a4ad79eaa0b4c8ae4a5994b210841a78f75039241f40dd840b04b62b5c56c89bd03c52b666438c850c5a319a56bc25d0bbe17741028a0905b526ce50389ff0a3e26ca56ac2d313352b4629d855a959f1afc91b875f0a192b365668c8f1a552b365668dbf02a23672566c14f0296380a562c6a90d561d82548c5870bbd29661a7844780e6048a12dc5af245a096a139ca59119a16e422b8a9084b7111c0e4825b04e62b141848acd069e472a566c5af156a3e0455b4ac5888e096c1a78a9f156a2adc139858301c6035c2d78ac52082169a562c2d304ed2a7e0e491ca94bb2a7c2e185b714b92a7e52f85b9153d270630692ad1fed217603689cc8927124c3728672899f1aac1ed81e2888f133c139825b05b6217410289c1088d2afe06b934f037210bc2d444cf888e096c2678a0987ae1ab411581e2888f111c4ea49cd839a048a223c25b10ba09cc2d781fb040a25c455a844713c1096e139825b20e609cc10182d510ba0d3c176840b1e1a282242ec273069e0bb442e825b139a102c7868a3d0b5e11624e6c85d139a09ca51ec5b10b7a2c6a4e6c25b20e521764e6885d13f701dc784485d939a15bc13985af10ba07ec4f089fb088f06e4036844708a927ee2b785bd14792176139803d04e615bc10681e710ba27ec8dd832d04252af6696814d1a8127ee2b782ed081a1ab44f049cd8ade2ad242ec56f156a16bc157c11b08b109ce1a78f750cb648ac94e85af055e27341a78f750cb648ac94e85af05aa09cc42e807b13f629ee58c85b7162d27ee2d889fa90bb0d3c139806b0b5210bc42e49cd93c216a42178ab5088e217625481b8855f038c06f834f253a48ac06b82ed24763dd432b82af02e2278422bc22713990abe19482af1e1a217421785af08ae252c2d8894c855f2784115846b08c6181c15782d3147a16f44834a3d91ea16fc4b842af9eb60aba4f0ca3d157e29ec59549cd845a06e230ec67f0bf2187435a456b87aa278406f89cd069e108c039856a944f0d1c39049e18376070c4e6c3d5139a3d947b349cd88d22b124dec051056202a22bbc0d701c6039c0dc921b1136487425b889c8883081c94e43f7869e0bb419a8221043a06e607190d682e3088455e4169888227340b481b904fa26f46f780d502e211e473489e1000506e60b489bd1bde11040b891d71cd105a60b489bd142a37ba0b4c0d502d2098c5138e6e82d306e40b48d531c6600b41188acd1cd2113c737857707ee42e2566c43d037226f46f78c09180a439c22841b9808e26f46f784411ad905a64de8def02d206e24dec441137a27367aa8d52937b00bc06a89bd139912962bb823d1e6111062208d53016611046a984a5016a37ba252ccdf005603544de84411aa6301c4cc854d0226452424280410086) (ReplayFast.packedGroup 6 0x217c216422d88c618342ca41238f8e487a072c07b1399012e02b83050eae10240e680e700ce1a6c1d383a907560d3c3e385530246487c02586630b29012e02b83ab07521f1c18280d701c6019c34d834f05da012c53280e50b1d088690e8220840f081c3af907c844310cc23189c10b2908561ed8755085507ae34380c483770f641eb80a880cf015c1d4839907560d3c176820701ce1f1c1108067037611a426f84e109ba3bfc7b080e301ae0c1c56781eb081208b403d885d0bb2446c0118569042908b62ef8f0d0bad07ae10381cd04e606ee02b83ab040e073407383a90a22118c110834f0376154c07180d7045a3fbc02381eb016108b61ec82ce83d70f5c7bd41bb80ae0eac10381cd01ce0ea403382210f8e156c3ab84090ebe0394356911b00f6175a072c057060e035c071839907560d3c176804b021e047c249406781ae0d3c02b83ab040e073413a86af243a0c14071822d073242bc91683a70442039429e81bb02160c24033811f0ab60134204802303c6089c4f084a103d6362c6bd86231b19019e8ba81cd06f6154c295842b07860f5c03389c513ae27544ec861b0cee1cd451d430980e6088213ac22104ea01cc1a78057040e073411083a701ca1aa4198832d0d5a10ac2a9830504de278463d8c6726d22e0a13ac207039a09d41ed8221069e1d5c167c073085509d602b830704e9039601980e484eb015c1d583a9040e073407382210f8e0e641a782ed042a038c02583d908122b44139c4dd0ab507ae8338ddb1dda178c713404b88660bb40f1804b03d6008a116c17103c610141374221840e08760e69072842b2994249420780ae0ea41d585cc83f30cc495141bb80ae0e9c1d586088133118c235860e80e301440554057840e0d3c0388329084607340e48057043a08842bb4057869e081c03883290846070c0dd81c9039a10942b580e705da02640fc92390ea2079c07180d724a208540b482cf045a1104139921d00ae008a116cdb3029e3d546ac42158652108c0dd81c303ce10943ad87510392073419882150452008c02a822d04e609d4167c44715b509d608d811f07ee461422985dd156e4b9476c42738a2a047c220422991220aec446421586520cc4114921b1ef6226c0fec4c3114907e61a7820700e20ca421181c3039a17320f6c3cf06d9026604c820700e20d3c19484230392070c0e680e704ea268204cc099069e081c0388329084a108c0e181c9042a0cc42b580e724563edc3ad81ef03ce48b40f68309042607e44c689a9132626ac4d1861d134907e62ed8a9314cd07b60f38331045a0c2204cc34f040e01c419484230386046c2d7922d04e62974552845680e307f42d7922d03fa037c06b8099040e07b42d7834f04de3d7c038806b00f607e4157c8cd004507b60fe80df01320d3c0f6844b253907b604c80df03fa297416785af099e081c1a78ab507da3dd4157865b10ba16a421781ec87db026406f81fd156a297416781fd0b5e103419684cf040e15ac073834f055e21742c88308855f1d841578428859f081c04c80df03fa0d3c91c844b059e038c2d781f91ebe01ac03d8abf08c90b3e1f6840d0132037c0fe834f2472081c312844b156a0b3c1ec84cf13f615b44d3444b8b5e080c52e85630b4d0b3e1a7923903fa037c04c80e708960b3c33d8a970b86080c52d42cf953a2a4c53841fd869e07f434b82cf0eb61afa167c20703fa189406f8099081a0f6419683ed05da0b3c36b8fe30d020d3c091806780ce02c2340c0e70d0102a602380a88de3186c8b846d7840e07f431282cf01be0264073842903921a064d084c3133918960e6875d08510b3e04c80df040e2a6c3128733059e10a2312c099081a0f6406f84cf07da07f45388a531542146c56186f0889719e43428a9884eb18944ce41fd83fa133c13a82070896046c3b084288897037c0738099081a0d3c0918f09081e1b5a0fec34f03fa037c04c840d065a133c2b580e705da1a4491581fb0d7e3f8c091830900ce01b44cd4275881a0f641f681cd069e112c09141fd81be02641f684cf040e07f453082750b9a0734214873314e629d430d8fcd0bf21ddc32345cd81ce143213ac1fd01ce026406f8207099e0fb45348a61069e09d453884c314d6073415d8a55132201d40914275a45607bc1a780e714e629a453a88c914c21a0415d8a5503f206e403582750b9a29bc30b821b0bf21ad20fec0df013210340738a6d14d207f40e6840f14d641f442641fd869e4a740fe88ce931b173c91648cf81ce15ac04c80df081a0cb4267834f02460c240368a668eff170c92346f1954229dc52f861b042e0aec523456d932626ac2b6898f134616f451346d7933a41f48d946258986269a2b6c9a1131a146c4d54099881a0f642b5814924a20262232ca3d14f502660738465040e0734214875d02921f1c1a780e7040e11940e684290eba15b43af8149081a189404c8a930dae1df423991b7209227ec03a85df156a389c0a68dda8daf11d43034099813211d43064625869e039c1038465039a10a43ae856d0bea189404cc14901c6266404c4625869e039c1038465039a10a43ae856d0ebe10341a78a93029211cc8db904900ee01d42ef8ab50c4a1b5c0a6926902d11b5e6ee86231ba1189671486231c2d15b60a487c70c4a435454984710c1911960a4840d07b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225204cc2b700ba11ac23184cf0c1610a42b78513120102363ee80310c62325c02e802508d610cc86f856f08721ffc411846308d230f429e860280bb1eec05a886900ba000c23580011b02190c6c7808d0b0e2e545cb910c811b01743dd842f017232bc0158869000635dc5cb8b95000211ac2318d511e561dec3fe80990871017601787bb002a007c217805d10d200040468e4b222a02e43c687891a063cbc7c98b1f046e3bc44dc849502160024614408d90d2000402e87bb0172000c2fa83a91caa023466e43a98f7602e4434800300020174044846b08c643645ad8b590f1e02662b7860b0c0e120c14c405d8f7602f402e8001013210bc3188ed68133000c2fa87bb017200040f7808d0c623482046c6431df61e3c58f876f0f0a1a1411a88070751017600081ef005e1eec00f842f1d8e31e463b80b90006023468685f5163e31043b7878d0f0a1e24022856f0d0a090411a8773100e3e4c04c805d19f2212435a8444909348a44244869817a1eee43487bb000222b603992b490d31eec0008015003621f413490b68f77118c43487bb1eba36023ddc4631eba21a443a87bb08d610cc00a801b172e2e54657811b1ada01f42e9863d21be364a43ac42f00b221d2434c86910fb10bc43ac453113121a63dd80150036226408d807d110e175445284c7163d217e32186311ded2176772862b1dd521364ab8959106f10c421784c9097a22ec8dc895483fb07f490d48358972131c45e42ff8e6a2502026c04d05fd0bce0bc82f28fbf150c41a47db8b0e35ec2b787df195200ac21c87ff10461f6c6ad8289106e121423d8d8c906f11c42a5854d1b1e34fc0b689b6901b1f6c6ad47df80e6161c6ad8d7b0fb718c46c647a98c7e00023c3c43310f91dde1a088750df91c3e1eb82cd0e03072480843f7868e0cfc55740fb81fa03ec29d42cf86aa0f5c167833501fa14ea164c2c907ed0bde25082891dc1094e17b82531e010bee3eb82fa8dfb1d1415f83fa8a4b43cc29243b5876a2b0a09ec3a10279070e0e190108deb0d2c1d384228daf1374287405580aa1132340d11d01610cf619e923e8cdf237447084c11159198e0e48f1c844f0d2c1d3842484130cd462e8f6d044e082231bc6f50c0d189628887c70a5f11a429745918b2232e230ec709060a0a4c8f9460f85261822091c713024518061498b688bfb0f3c3e345918292164419881510bfa32d2091d21f079e048a2fec5fd0e2600bc65f847b232517f64ca8cbc8bbb138428845cd892a0bce182901705e516460a485cd1976164431a8cbc8b2332ec3218cb30bba3304210886f0e0e137427085908bbb18fc65d45cd8b9a052459a8b370b1e33043168cbe8b9b32f42e680d11965173631e8cbc8b4f15643b4458f8b1e21ba2c8c5590eca37e4547458f8ca63f222bbc62d0001062e0c587868a5f14bc303456d94ca4b1a2b5c0d10ef915a62fe860108dd159663080ec8a5f137c12c451383be0afc79844cf88d6118c14b84ce8133120c149809885e70a4c17944cf89061832249c6f50e02310a241c6fd0e1e310a232c02b09050b96172886888bf02d43d44457805e1c4c7498606889714bc8ee4447842e0aec70f44418052451221fc04d089e020a216c0b7026110369ac860888131d5439544058d9207b21fbc353043e09b21f1c1671fb1033e06783e287db49dc5e343e3807a05e4182849b01e50f3e236910b0a4d0f0e178819c875318c435a8eb6866336841988d970c6236621b6c8210f7a484a1afc78d0ee6484a199c4170ec50cc61988d9f1b32188c6d0433186623af469143319b3204546cf93691b3637046d1862d1b410016002808c8207040c055430989fa41c2183c3570ebe0b72167c3e325e909d63478c4484e70bb402583a7065e0ccc51f9010827b04f47dc425390621f6a127cabb1f2a183210ec29702f61c4c3ef42078946117c22e853f040e20dc98f420789461174406843e825b1504127403b807601a44fa81e3025a3af45bb412d807601a44fa81e3025a035414682e2825b00ec034812d0c6e053c3c18ba8825b00ec034821d168e078c01582ef01221e343c287890ee63c444038f930ffe3d1c8578ba9105e0d941528b9d025a45b443880bd02fa27dc4ef8132825b00ec034821d168e00ac07a8c46818317ac23f881a8077078c129827304a600ec06a812d0182078a096c1e3025a081a01dc2530bea09d401d822117d500ee0f1866f0cbe00ec143835f0b1a4aea13ac25303c609ce08a8b7684a7078c01280d10c462e3c0f18665004908860ef857b0bca3cdc5458f3310060e1455c421d80e6078a103c1e301a22dda0f1cc1100d206e62fa800282e31b2c2f68b0681cb014c95040e38aaa063c80040d7856a4a7a036c2a913b501ae19f8a3080cf00bc94a40578dca310a025c05707520eac2e680670d36015c1d383a907560d3c17681cd01ce012c036820301ca038c06b81b902e2087403a806b03c614441038463004610ac2b28f210b1d081e19682211546008a0f1c32904a610aa0b8c1b900ce01b406b80e304061a6c02b846902e21654331856503c6144c20282e48373015c1d583a9074e039c091406d81ce019c34d8057074e0ea41d5834f060a081c4e6806d04e616542198565037109ce95684710a21081e02b83a707560ea4033869b040e039c18287c7243e) (ReplayFast.packedGroup 6 0xf661698902844f23740468227122e1a0c02e89330f3a3d442e785af0b9623b449d893d067607c410c85f90aba15f431786b4844f41f446e40bb811a089c02e80bb0e8624e205dc227011a02ec13a82fb128614a449b88fd126a12ec45b42278176089c0e38275003e00540e680ec844f02ec17d8469086210bc113832b06460f6c1ec83d500ae101c4b6893111ca14dc34884b5124a259c1c289d2844f089c02e87431209089e20580bb06ae10941d68227115d102e02e82fb108a102c05d835714861022422c74312d902ee05d873f00b91ece10d889085ff0bfc0e381cf11110bfe01080150036007c46981c5243502ee046893f00ba1ecc05d42fb80ba0bec17f47b3839e2292361c4c71189015e2358469065a0f5402b4411839e10aa17fc7370e6a25f217dc05d05fe1ecc13a884520fa232449186890d86104417d895091931cd402e42fb9ea2172c17d48458e6a256a17dc05d0e6a25cc49188f712f20cec0f886170b6a0bec42247b38e6a1cec4b542ff811a0bfc02e408d87d2017404688cd0f6625442e7879c8f67233402e8973120209d44ad868512a21e747a885af0b9623dc83e897906820afc10c89230aba07c4121857d11921eca13ac015003e09d416e84fb1f75233e46c88ce92031d143a5896a91fb072c44b48dd811a017246cc74b0e7a25b2467c73b128514a6218842f0a5123363a2805c91971a6c2ca48c9908618842da48bb88661a342ca48af80ba005400f80eb01e6073413a80ba87570eac79d48878bf2241a434c90b0c9f1cfc484430f8c9e239a125c015003610bc63f92b4848b092c18782449093005400f80f0908311ac23185d10c0d207632280d48fc71304457478f8f1e23da3ddc0ad037e02c23c7c73f11e914a629484ac8b7b25dc2de896e8ee31aac3698c428c171a342c9456592261cfc48a412788d611a41ab8127084d02ee05d89690e7e25aa05dc7430e8e25f2052c53d1f7d023604689410e7e24fa046c7490e8a25f2043c8a50e7e229a02ec0bb010e02343c7805d0ac90236046802f014a11ac231860b0ade1dc477d808d810e0294046846b08c610cc5ca8b971b2641a430645659dd2347c8998e2e810f021c08a8564810f1594052808d00420054043856f0aea15ec6c790851aa1021e04680bb195e00ac21c8805010e02343c780bb195e00ac02e901d1a89159605280bb011a01742b2478f885e02343c78d768acb031444740bb885e02ec03980011dae18c476344018f2a1ef4200448386ca002a05dc0bb014a005400f8903111e2c7c03b8495116203c4263907d121111164a784bd128d0f7e45c84c9129d0a2e218842f114a132425e88872372227205dc08d051634c402e8d451b0246c42a688210ffa01cc343808d172e2e54052846b08d2118c219843107be11143888179031a02ec28844458002023402e8d45014a11ac2318cf908520fc40a688cb09fe18321efc001011a2e5c5ca805d1a8a11ac234846313e233e421483f112710a2e0468b97172a0174235846908c642bc9548ffb02c20f7c2ad89f1108102960528179011a0a2c052843308622e5c5ca871108c611a42888495085e35dc02e8d451b0246c48998821195e1ff421b80311aa20a4c343428b9df61e243ff9259005e3bec3c48f930f76005400f80a50aca042c8e7846908c610cc218828b16b62d64222428b814a1eec1458efb20d6208423484630d0e46c463c8c770906032a3ddc42f0f1f316c62c80a508d2118c2198431163e1254222c71101950a2e02e8445014a0a2c001444580ba02945f08be31df61e243ff802f08d6118c24190f50c0d0a2e14681151c5d09ee2db85b911e9088e11185ac8443228c30b88a8814b0174052802508d610cc13d822117c600bc77d87890ffe10e42b7828b21be000a145c05d085e384c0648e308443029413d805d011a33e42178151011e41ac410828b000210a41f88897018a18c411080a711b2111461e8ed6888b06844998077116d08861f88221112d0a2e039808f0f121ffc0178439022a15bc02e8025088a44cc5ad828a888b11ac219842f18b6437c76a428b88d610cc86f8d1e84f7017404680a5085e35146bb827b00e644cc657427b811a029402e8d4519f2005400f800108520fc444b8933018a01dc45b854d1272156c9548d31029a232c27d893501e2131c83e893e814b01740468d81005e33e470e815101221e243ff80a5000631dc63c846b086609ec21c4221926601e447682bb121d02962178ec700ba0324775408d814a266404680a51dd2118c00a809d088a3d341458e55044233e2222c003014b023402e8e1d002a1e3c0988e09088a0294000478f816e01740468e1d08d2118c00f80010f1e0a5c04b8cf908520fc4465814d1bae441c28792a90ab51e3e000808d00ba38742768cf908522072222c463002a027404d8131242902960528cf8811b023422280008a2724041c0890a899f23f447f8385121511162318015016e1f8a189c93f116e130449b409988c6005404e83ad013502363188c970c7a0adc02e802508d611a42318433085e02347098ed5099e111467c842901320fc444b90df0626025c0ef856f1282232c1c78f32811b02343ee84458c62325c32182b700ba00942678cf9085238c41f8844509420a5448044458c62399c23584630b0e24721d4c89306fa)) (q (ReplayFast.packedGroup 6 0x8a603d81b50a0a226a03fc07f038f10cc21785a4836b01ec2198021002a10c400d801f036a01740e386ab0da60f6c125921b04521d1c339868b1149092e03d81c722f222741ed81b50da61aac2198431045219cc345824589722292114c07b063200ec15b842503fb0ebc44741c7836a070e02e807b11521cdc91b88a4836b01ec01080150036007c3ae875b03f9040e1108c8281030204081419d8eba1d6c3c741638a2a146c28b88e3096a2592040c5150a2e12d444e407b80f6058a03ec8430c2e16d203dc07d245a020403d8245114d058e040819c82af0814145413d88d6118c3038a930c190206453807d00f602641a5826908d611a4231822907ae223c37a83a71526181c35a80810efa22541c3888901d2071c284408188c600547b3829f02ae026a03ec8a7010e1ccc03e81630b5e2294449806b111e224c453801b01020e1444a813d0155067603d888d0d12229a0b1c07b049502064538893071e222203fc27b11e6170c4bb407d80f601fc0b1868d002a006c040807d0b9e165a0b1c07f256a173c44c407f80fe01ec0108015041e11ac231860704d2058c0ce8e3882c701ec0db407f80f6008400a820f08d6118c303807f06f609a404c83571f6e0bec3af888f053e026c0da8163036f223444981f11141058e23584630c0e058c0cec6b5114d058e23485370036008400a801f1cb222a490d81038a36222a04cc88d057e225a03fc07b002a006c217887d010211442e788a70b96223444988a10d6a228c19d868304a501ee453807f00f60264447409d9f3616f204cc2010d6901ee03d807f0bea09a404c82a3111d026603d807f0bea09a423180150536027203dc07b0fee09a41eb903280f701fc453807b0bd21ad203dc09900fe17d445380870fee087c1348433085e1d8c3b48f0707ca040c17783270632197c1dd826f04da16542eb807b0a52058c01284070af621120b1c01b036e02aa081c103063e067404c83b90fee229c043876307ca1da403f85f5003602ac2968162833b01fc2fa826904e6223a081c7f7043e09a4137826d114e021c434807f0fee005400d81030ba61ad204cc07f033a02641d985f503fe09a4231801503850a2e21988ca833b11ac219878304061a6c116409980fe17d413481ff1eaa0a8a03fc7f7114e021c03f846b08c6026430385e90ec60f94134903282df10cc21882ed0791058e1348273053a0eec0b1816f033902664478269109a02642318015053a05d404d427388c600541d081c381360a7204cc84d04d20a6c447407f8fee087c134884d06a609bc2d782c907ae229c043873308d6118c00a801b0132181c30688410ba6229403f82731126070c1bd839b154e1b2444a41c387ae005400d807f03860a6204cc21f06a609bc16483d708c6005400d8875013602640e18149084601fc17f85d5051521d614e888e909b2134100888e90d31aa43558762909b11ac231860704d2000a422c971118213044af45bd8b7a16c42db8970906f4c2c7d045e98ba217a2111c433085e088a3fbc01b0159130e42684c3098e13144b444c3917e130c46147d5820a1ed63ea87b512ba13244b147d5917e230c25e88bc820b11a4218842f095a401c0828536896b10c4217810509691f0e341867712411ed626084bf12d1070e2318015013602640e1478f8516486a046c08d010e250217dc08705f626022f4c46b08c610cc2f4868d040218342c64783910e242a327c6191de909a632788ad04d221f235ac5f91141193e15b888d114e193c344c8a50b861a2443a82488d1310cc21782170432224478288a28c9f0adc125824590fa16bc44680150036016404085cf0b962284451867f0bf209140f8888f1126193c0f7922a8c9f0e9c1cf8897112a0d041e286f2848b458c1224637810e1ccc4a7892912320e140354249868e092218ac3410c6e1fd43058315125e09261248f8d1409182e1a0860a862b0d0418a82190dfa0e04496463790ce1edc5028249043225da305c3c507021bf2301c433085e3c122f6c3c507020fea2f4c4330c150f461e887f68b7711b47e8405787b6015a2d6c53d119d130e26188368b5317c431b457d8d120be2223c5c3088d159639e85ec8abb11f48d544d3805e10e2202c38708090b0e10082c28897123c22540878dce021a25dce890b75119e23a86028817137c94d4409805e3d02203c2630bd10ca623389ec844f13643e1421588e226da00cc19f003107b624084d2824f1e0c84140bb886610bc493408780ba1cfc113805d05f6049c10a83db017607b42b28407085210ac18e835308120ca402c800310d2021c14b80c4881310cc21785af04f616a44bb4407824e229402e8127044e0b4c32741ed824e089c0f682cd114907b6093822700ba0bec10a83db017610ac1a5892106aa230c214837b10d248541cd88d5125e1b2419e87d50fce07b447080a7010d0ca6093822700ba0bec10a83db017610ac1a5892106aa230c1a9878f066e10a41bd82bb042e09243da87d70679085639f897e824f089c1ab86a901760bec219842f042a049c213832306520f6c1ea8c4320fa249449885ad0cea1a341c289531ea2101a10ac22706ae0bec1bd82150f3a3d442e585cf20fa1afc33a8659080e0f6c204440791f225ec4ba89250bf20cec129c1f104a5085617d8953113202ec1138357042a) (ReplayFast.packedGroup 6 0x246434b8673065a1fba101c021002a006c00f838909fe0aba100c37d12320ed4481410392060ed448c867d05f101d603e809b129e06e408187330e9e1d5c4a889330cee0d0c35088650fae080403a834d06b2246445c838b0679080603d82d1120506e6219842f0b5e16dc7cd894c80eb01f404d894f02061d5c499807b086610bc100807503723e6c7af894d043e16dc48882bd0c323a3a0dcc07d00f6080403a809b129e040c3ab893306861d3c4a886770e6610cc21885af0d4221b47c281b90406161c2c2826d1eee087c4948911057a17b2101c07d0136253c081874f12a21d5c499867706861ccc2d786a110ca1f5c0dc890302ae45a448c42018136253c03e81030eae24cc1a1874f0e66080c4a282010372026c4a7807d02061d3c4a886770eae24cc1a187330b5e1a84432882d086610c434c8f7712521b241c086ed0bea240c0ab86368403254433b846b08c610cc2178f9b129a16dc350886310d6210c418822112961a647b1859304021832110c42f08663e6c4a685f924963c0448881ef062d080e45c84c7129d06e611185d6820701ec02e874912660b540e783531f05026e04d89530ea6021c0818950813701f41ad809b12a21d64792409b80fa02ec4a686170dce021c39a86c70bd21d7c4a589330bf219fc1e5916b1102020641686ea80fb14f421788ef00fa253c0408951010e1ccc3af87531266254c1a082bf0d8e0f2c04d81c7129a185c2dc82190c9245ac7678c3d1106221441087b710a61ff41218f370c8d026e03e894f01022544043875f12661d4c4a983cb0d8e23bc1a0873301361bf43f88fad1f9a1c7448881b58c2e180c4a6409b91de02044a8807d129e021c3af89330ea6254c36383cb0136246435c85af057e1ccc29e807b0042005400d801f085e0dec1c6922b027a240c1578205012e252c2ed85f90c06244430d83d11b224d84769409b86821a0c1c58f7d0df9020603e894f002a007c943875904ea0b5c078407d91de01ec01080150d62170c04085df1296026c4a8807d00ba1d2439b893312a6073c1ed83ab033b2464107872c80fb1ccc3a7924912a6071c431807d1299026e4a585c308d6118c3738087140a17e4303886d1f0a026c3ab8933076e182c48c890312520e7c430409b92a6071c4a686171de90206040807b00ba021c3a4873712a224cc4a98693039e0f6c3b8831900760adc215408191de1ccc04089330eba1d5c4a889530cee2814363886310ca3eb44168fcd0136244204ec3d30a3e1a8a04dc3d700f60b344a8809b03721bb204dc95100f6073c23584630042005400d801f06f61c0451b80830696031448c8003071e183404b82ae810323bc2e1843308620afc01d808112a21a4c3a7895304521ab426c8c850c2e253204cc6a10cf613e44a2408187d20d1c358843308621b9c50288690ec6219443687d71f0a182c49486df1eee05bc34c8919128a0e2c2be407f8b5e10cc2178693013a01fa03dc08100ba026c03d889701321d2445281038d161dc418c92188133020402e809b112e1cf445440818102026c03d843308621ccc3ac874f036a040c2cc8245068609a417686970132080c454822107960a6c1fd837b04f6124c33986c50e3a220c433888f033a0a2a13dc321183e321491c825d212a08142ec42038b3210cc2d7827b0b7a080c2c9429b8fe23eb43fa8867036a0f2c122834302061ccc350864b0c2e1c7204cc26900f6026c04c4269810201ec3a788a9048a040c2cc81b5010201ec3a7873307960a6c44782690d9e224c11085b7106d0a6e12281030e660a6c44982a31106219c2db8fa0854706d41e5824502061664040807b0e9e1ccc11088950b6e1c747d0865110c6210c447859f24a61eca14dc1b5079609140818599010201ec3ac873311260d0c219837d107228bc3fa85af0b7a1f64349859303de48f2122c08100f61d644524103810201ec3ac8103114906de17686970ce5040e08188a30d5a091411181b5010201ec3a78733086610c44548893111a0f2c7d0915f10d60ea43dc888f05de1b64929867311221a4c0db8446813302641da888e848b01ec3568697086610c417682298dee19ca081c5af038e228a040c09b112e01ec01080150036007c90d810300ba1c1c03d82290a0a226c219843100ba1c0c37b829b112602041be889505de19cc35786a9048a2272040c07b0dee1c0c3858080845301ec23484631112142c34a822900ba1c2c37b87070536224c1c4808181021df4934803a853701ec37b8703086610c417686730d5e1aa43da846908c6037c78c428b82ae2282139c433085e1bc438e890d0c2e3c1448f426980f62254929880e84a70d946d842298206227a0fec5ad11b224e20dac09b112d067633c85b30d41040e04d874b112d0206010801f002a006c90d807b08d210cc21887710ce622a47f6808104f9026e0fe807b036a226c114810308c6005404d846b0866008400d801f09f2486c0ce8253065a0c8c834829f111d094e0fe807b036a226c34a810300ba109418c83570ee2229439c88a883fb07f403d419d80f60054010801b003e06720e1c321065a108a081c015036a01ec2348433004210c400d801f056e070c3a8875d0076226c90d88a90d2a020437b86730d5a3fb408141c3856e01ec01d82530d2a1dc40e14253836a226a125c6950ee1))) (q (q (ReplayFast.packedGroup 6 0x3b403d409d803610c421780870aa612b403d845300f2040c04e80fd8fc623c204ec67700ae0c1c00d8431085e01ac0438553095a1d5c399869d05ea0bb402e807b08a2114c02c80790b5e040c1a38a0510c621ac43288431f5a1ee4416807d0ade171c07e84c1118e3f3404e88b3014e19ba07ec96712c2185c10c82470b3e0784799406b80ba015c183801b085e01ec2298079020603f404387c30e661d5c0358925116a23a449086c70efe1304431891b1f5a204c13983d311ad01ae02e8057060e006c217807b08a2114c02c807901fa021c3ab85af00d604f415b82cd05a623ec48488e7042e0922035c0870e661f0c081806b12fe230c363833d0eea21ec377406b810e1ccc21784510b5e01aa09ec05d00ae0c1c00d842f00f603f408181cf06f60e3c05d8fa3027a13ec46a413d827a130427d88aa827b13ec46840fd885e01ec228845300f216bc0818307039e10c44be88c512460fdc260867d12ca14a480384ad05f6260418f832b0a2a1ccc3908915059a01ac1bd842281db3f3404e8913014e238203ec09906960bec399807b08d611a488d8c430d8a1b9437583990f060b4c51b407792ca25f426088c480af01f402b805d01da01dc07e808681db040c00d407d80ae017403d8755010e01f4169890a80fb1d54043895b06ae0f6c03d807d0cc603b208bc05d00ef01dc4be40fd8eae130a076c8c5098a25aa02bc42f0036114402b809a80ef1b0c4ad405780ae01ec02e801b0206073c2358463002a007c303860d0b0a0b4c04c86f501e1015e00d807b00ee015c26140bb863e3d6202bc05d002a007c07886a900f611ac2348015003e0bb43488c430dca0e6407681c506ae01ec0108015003e4c340788691027a48ac07e805708460b54169906e80eb173c00d405d8176068c03a811703fa017208bc707013503f621985cf0b19026e00d8687022d01d603a83b100f6071407e82b70852070c0ce809b036e124a0cec7dd01fb01d41d8807b038a00ec0ce8429038603f20cec42f033a006a0dbc31900760adc21140758036005400f8103036e1aa407580750dee41f20dbc1a30036040c05d87d4836b2b546bf80611add068e00f84ff0036040c00a84f901d9067603984528253040c07540bb803610bc05d824b064e0c647d18103243213e43da4117885e114a081c07b00ef10bc03b40bb803601ec21780bb00ef01dc22940bb8d561b4c03a884881471e7400d40a18b0e16a204dc32d0646124a04cc32300ad01fe196842a80fb01ec208808c80eb10cc21881b6809719dc1a1857f0d41006e00d89330096252403d874b00ba01d43b28953079601f415f82bd11de244448181b524a60ed44948919014e1b3c100833911b61c740d18f3880fb012c4a4801b12661d2c02e80750eca1d9c3458e89086610c401d822880eb006c025894912661d2c02e846b08c610cc218807512a21da403e807f0bea181c2f4868d11de3ddc1a08929070217b43f9882d080501fe03e801b00962524499874b00ba01d43b48951086610c403f85e90d1a163445d88ef1eee16bc2e281ef068224a44a685ed043248843fa407f80fa01d400d804b129224cc3a5805d0ed225442198021002a10c4217894b0bf201fc47783410b7e000c04c894d1e0e24441e386f312523ddc34886b7033902664a588ef0b7e01ec2cc85db12060b1c327891080ff01d44a885f900fa006c025894912661d2c02e876900f602ec4a685b100060b2c488924b0c32210c428864680fb01d400d804b129224cc3a5805d0ed2118c23582b7057e23bc2f48607000501d603e803b056e01d203ec01b1266012c4a4874b00ba1d344a78e89086610c43b884930e0a1a5c03f891901323e844368f8506fa146441c40758096252400d89330e9601743a6894f086610bc17682ef06320c9432f803b123224a415f82bd06fa23bc488890303723c1c7c581ef04de028c2eb401b8096252403d8021002a006c00f8075013602841ed875100ba01f41778319007624a421584250c8a06fc0e281171752236c09482ae8143254c04d80750096252403d873b00ba1d6c4a780a102060c8c38084c91171040e03a89530096252439d805d0eb6253c08181c71222186c15d88ef120606e411183b5129a246410d8fa110c6210c7d6859f0ca21bc20e3c0750136012c4a4873b00ba02843ad81c6814301ec231801507620ebc3848419014207aa081c07512a6012c4a4809b020606d439d805d0eb610cc21881c7183e1c120e3c07b0e1e0f7a081c07512a6012c4a4873b00ba026c488861b183e03f6249800280fb1d443b8805d0d161d1c4a7407592a2021c03e8755009625241ef80750096118c234842f250a142204dc3d900f50266430892880eb2544043807d0eaa012c03a407d809611a40828533128e01f44a689531292145c03d86171dba12fc2a688b90392388a03ec953129204144a3851708d214cc4a8807b08d6118c03a81c70b8a252c30385f91db612fc2a688b90392388203ac4451291012e03e809b129e01d404c834306920cfc49988b91232039c025894501fa12e44a34099929e254c39b805d037201ec04c893305aa073c3ae835312a219dc35088631f5a3f3448883d70846240c37a839b0c6d02664a789530e6e01740dc843308620fa43b1809910ca1f5c081837b040224a417786d90406) (ReplayFast.packedGroup 6 0x2663148df6810f3d5401480b3265a330a037c16b018100a6037809b010e00a404c8bc315a9021e043809b00de026407480f1022a36f471340f19a8203b631a8d3e81d3021c04d806f0132032423b8e291a8618fc5ed8e31090a038629e8076810f01bc04c80c90136021c037802b0132038408a8d4281c32f0c6a04087810e026c03780990192161c0378a0f054e056417a86e70056350c7039227135e0cc2043c06f010e37aa04dd15b00df000c04c809b01c203a46fd8029008a11dc316800101da15bc21c90870ff61ffc403882300de45f2076cbc108ee009486a846d266e121429e846681c3026c04c8f2b1f26208c3bd87fd005211dc31884850c8a14f421c84370ade12547418e308137026404d80e101d334d401384771bf6029631680a5000103864c58de28137026404d802b015311dc32286311a8638c4052c0a500ed026e31886451c621c1c6f5829523b6026a051c1df0bca443c975409d981e350a04dcdfb0c8638a204cc08d010e3842046ce110c6237c2043c087016e0232043cad5010e3fc43c487ff0131021e06480871fe241ac41087890ffe009c23d8437090a18b424a853d1d06384a04cc02721e9023606486231c1a383a043c6231c1d02060398add199d01f605c80a880f70ba4175876a80f306043e540778e0e11c436684e908da24aa03ac69920a901ae399855a80bb0fd40a68a8880af00540b084e3019a20ac2399138809711c493581c08043138c89d401f89c2017400f837b009628cc36c850f08e211cc010401f80ba007c270806b0dee143c238847300ae01d43be405789c201ac37b850f08e22934399801f0d8a015c2fc8a4b143e292453e82c3040a2864515833b0d063eba03ac98903d6106405381d480d70174270806b0dfe0c44287406b99f220740b4405d803e287c163898880430a7c50f401f9442138400f8a4b00ba143c23884e1149601742878473149a1cfc33b8a130d8a015c375887910e61f643f38fad0de2293c36f8a3300960f342e084050efa285c50f806b0f9a1da414e802103de48f4515406b8e7e364c0a583fd1c5e14c451a81bf24c9017636986d90dfe1bdc5278a330e6e012c67c40579426199c373873f0bf2143450f8a491ec629f42d781ef040a4cec515401f9442199c50984e10d8a007c527861b00ae28cc36c8a4d0a1a143c7e684711102220c41687b700ba17e450f8a491ec629f42d785d103de081450c8a2b042e0aec19d824280bb293c526873508061bac77c837b071e19fc3b28a1f145629241ab8a92803f288450984e10d8a1b4c36f8a4d0a1a143c519838708e211cc1e6805d146a0af43a2806b08061df4439887b077a1f9c7c28fb1003e0c3450c814b13120b446ae406b8e8a1b1433385f9143e29247b18a7d040a17445158a190d061dda02ec65906ae1d5435f405780960d8433486610cce19ac19484e10e2e1b9437f86f719f21cf491b8a3480970d84509837b06fe0e1c1c18a35149a287c91d83b506962a4c36986fb03de28645248a4f00960a7c1628a2100ae48dc52540578e6e111c7c6924880971b4c52783b514321bdc1a5923b050e0a4483e8a210576292c39b800080430e9c50f401f878e0d0437e401b875a0a6200ac05d08c611ac00a86070135005621980150d3210c400f8f77014616bc02e8021011a10bc00d810308a6174c2e785c700b21da4294804b00d6015c07e88f480d700841894057857e0c52025c05d00ed007e051805d0042023403a8762802b0174010808d10d2028c21984310036174c2e785c70ed21d8c08185290d4e005434d816f1eee1b1400f8117009624fc47a88c312c624bc4bb834101ee0b9c30583c504322912025c1570bea028c02e801b0ba616bc010808d0e66015c47688eb0702012a02bc67702ae17d402e80a30b5e00840468733248e0204432401f80ba0054219869b08d608b4182843300ba008404680a30036173c3b18431002a1a6c7bb801f10d205bc391842f06e61da429481030a7a15bc06a8485121220843fe88350869007e010805d0a2623fa00ac01f0036040c00a80f080430174035801b00ae005400f807d0252118c235805d00ae038434c860700d601f404e8087003602643b083db092a01ec0a48fa501d21e0c01082d5059a09543be8861099d008600a802101d2084403d81c501da104c0ba8d4d061e2424482807904da132451488b081db01ec217870101763e8c3da40e980f60b4c1d691cc81c3017402b806b013a021c04c876107b61aac03d846908c610c4217850f02f2071407081b718861c8c25687b481330274043806b00ae017403d846b08d2118c354868f0eaa0264287817902c207140db902718850276035805700ba11a4010801512d602744be868f06ae006c16e8a410c221d54360807d12f223dc08289810a66173c491820f02c6185c4b981f11cb5027602e806b12d610c421780e912ca46e404e40e980d6017425e896a813b1324462407d88d2118c074850e80d7015c02e8431085e0c1c00d810300d625f446284c112ca14a4256855305f501ae02b8307003601ac02e869d085e01ec228845300f216bc21880870eae154c256809d12fe23d44b180ed1102220c416884700fa193433f89710b8e25dc30b82190b3d01f6043875712fe1b1c399834b05da01f4377837b15262422076c0870e66)) (q (ReplayFast.packedGroup 6 0xf041ea837883d703241224081887a00a40f58081048e2e4c5c7843d048a02f44e88d871fba4a7c874915102020acc007819d08360b2a040c081048e07ac9708d9083e318d46c641eb810210f4014826903e2188c095825d101601cc123843d17160b0c59085590efa049c69686f903d507c604082470c4607c2134c081048e18a420e42278c52356a040c5f500d210f40148247010211c41138b9313a2361c12ac4dd025205b41e78ada844f04ac21e8029044e400c2fa8069048e18c43168b6d050d06362f8818c849320248f042278102011421e8029048e089c6c682491b0618b426e82551b1d089e2fa80690256091c4e886291726361c13a863f017a0a248938d9522a231747514081887a00a4113812b010209a40398247101909a61318a14810304ac1238ca9195a400c0404227848e0b5403982588257091c113812b04d2353a095c12b05a244143bd87fd25110b46168812b044e0b5612382d38c5232b2168c073044e04ac13ac24704b318a43218d5e848b01cc6564227825636f4122822704b209a6314812a84b301cc66d424b99b643dc72d4245844e04ac12286430255089e876812a839315bc269412b844e072421e82690256091c6c684dd048e05b4311862d1b1621bc6c742278392092c134824713a2360a0e4c24b087a09a4095825904ea016415b803b08ee10f422981c9017a063c94f807122a230f4159853d0a724314592841b044e0d748b242cb8aaa05b4164c0bd21450b1627081288587188c161427584960114134824704ea09246c342758496096415b843d04d204ac01d824708ee0b141648b7f266e478c13a42c993a2092a162c24b0c4609a40228247049236120f5c45303d50b0e3168d92857b18b46a842af82da090a125c26904b2092c12380731951092e21e8269025609641578247087a092c59982b7007602f40c7929f00e2454422982b3218a2c94113841b06ba15548b2424b848e0af465580bd08e2092a15ec24705450abe03982588497091c656843d194e128c29f824b10950a8e3118cac84d311dc21e826904b201cc21e8453017a3bec23b843d0f0a1e2483588070ffe20847a38c3d096e131461689f9130e00fc874811e853f0044883429b851a463a145c54b1a4109ee23b853f040e4894242425984b209ec1238d5b087a04ac123800316da078c6af862d050f09bc000427b8006096423b80f10e0e09ce000854b1f810966318843d04b204ac12380031b1a1914139427584de3622139c63d00d2091c5c98d9504df05b42c74269837a00a212cc2590c6211dc7e0853d0c8a000c03b8e6684b30964318847721b23f0429e8645000601dc69042598c6211dc21e8fc10c8a000c12c84771f8214f403b8261a6d243dc77942598a9a00a212ac16d10dd092e2ac870713fe495c25684df0a11020e11882bf2412020a124c47711bd091e4ee817721fe10f4044900f025509163148e3a84871c1c562858e84331914690418d89ce04a2046c12b04860864046407f8e260a4c179818d02f2087c182852107820f3c130807e8487279c4c58002843f0a4c940415d82ba36da02fc05f0005073e0158bb4838f05f44e3412f9b1a03240e3405f856e017a095c029039e04ac2fa91b110421ff479b822d1a9d04ae01481cf025e00c40958477038a11c42a691b11042207c3fe8817086e125412180c9048a2b1c6ac92cb043e3492122c02906da46c2121c4711b0e157410f8d2e844715442a38d88843f0364516855e825704bc2a69133236200c441088290ffa1eac21b84950f7a137410f8471044601cc0958d5f2552349475480cb02d104ae26e84710252178428e84770c6204aa065c713019504ae3de8d9503be4aa41fc87e1050204ac6974223995a032404041c5845a3642097cd4f01920712095c12f025606b210dc7950f7a002a0f5c36513d5073e0f580290c4617d497f8687039d07ae10d822303d6087a116c0c90005088e10d8e63019218c471c421f8d0e0754001421b8436087c0148031044646c42b788210ffa10dc24a870708e605dc3e442298a8e0e42111c0311f8646c2110c1bf00020fd40b4421f84324574814803108e600a4229854d236220843fe8437092a00e40bb821f0b56156c584850b094613448aa8d12843f137499385ff0421086e10c915d051e40a466d863119a508668998028842311cc0ab42038bfe17f2100c5510a8e3bca0fec4730e2605ec36b41f18c6235720f5c441005101ee03d80a283c30fc499741d58192347202fc0450056215475b805f1ee610e20e7d13319b507264118f93008a00ac8758821103e1ff440384390f22110a0e3c6311ab507163188d46837f0fc4427408d995a02063188c9e805302040148cc700e602040464015802a15a20dcc0150ad9068e00a8308833b00545ff4181802a0e8a0bac01504b105be00a92bc82d7005461b4163802a3f7a0acc0150da9055e00a9166827b00541854129802a11ba06ec01501b9008e00a8022822f0d7c88a41058c46350a078c477163e3f0427484950a7a358a054c29323b5021e3188d348103021c07880a900520202054c0a90005040e24a804b066102a601780a91bf602960178477014903c607880871a6a18c46a140fda45245bc93a833081e3021c0148073193503a600a920c81831c1c0004087a2b6021a04dc6e306ed) (q (ReplayFast.packedGroup 6 0x4de7458dd9017a20bc152805f22da3b2a075c645061e00343168e8a80df077c865400d801a18bc075800d028601bc09b807321f61fe46528d6f139634a2037c00d01d6050c0f580d5027239dc3fc85eb1b62094c26a806e82731fe403980eb01aa003431387190e66060480180d5005e11c424087190e6606640ef8b4f1972371c09c84d1034602440a4910b08a6150425182491f2a2c5458784f9023e12cc077831f1ee9068e3c687850ee6201c2459204833317ac7228da509aa0d94037c14f00dd060603984710bea11540c082f7169e18ca0c0c24f15c5050e0f5862700761c640a1813700a6035439980bd143a278c87d91a7083634a46bd872f1ece0d9483f8af50e8a1d2c57e8afb0bfe068a0a1c1eb01aa189c01d8181011211c424085eb1df61e143b68ba109a236c409481430be240bc0cc83dd051506060178481017a28744f1916d054a095c801907f005e11c44178da5030231c42688f43025217fc2044257905e37420f5c47108be0c3c389817303d6355a124c12d24c61344403840883d712040c084d1175506062f58db5103504e62f5909922aa18641244137a13e355a097c0bd143a0a3483f40eb8c5a00360068181025e03ac7298137213e35fa09bc0d507e60adc39981391a16150409b413981aa31d463980b90ff205b450a811b1baa053c6e281eb1dc504de04482b700b208dc86c8ff11d8a1e3402987d305820a9414590cd23da1eec8e88dd481d700340c0812f01aa0fcc23889ad1afe00bc06a8c7518e61fe401e816d1baa1354417814f06ca0a9404887eb0f1a1e1417a87ed1e220e4c09c81370dce031c0be82f901d601f4438850f039a2a1a097c181001a0a44729845f1afe077c14d8d0b142a08c47cb8ee304ae04ba14dc1730e2611c411b8fcb0ade181c75087c685230604149826b98ea048a0c0c645001b00ec0068e8500e6342c13580d50522394c84f8d7f08e21fe40b68dd514160d940a787850302201c96e429181aa01cc685802b017a493c1448d7f0ff205b46ea8365105e053c53182a51f7202ba135c0731a1602f463a828d05360ac4159826b1ca6077c252908b1dc509ae05e829b05660ac451190c4801b00ec2a28479062a0ca40068fc1065907ae135818b00fa0a440e8400d806218fc23884790a8a43ec1938245172636340ef87f91a5e13540f583391aea011493190b1001a202219cc16d017a11c450e916d0836047415281db2132178409481a30a5d07ae6b587f91a5e0d940b68073030235d422984a314fe2a347b481ea830302f402991a70302265a194c4790a8a0ce471d8fc106510ce623c854521f63f046a790030c7e3632196d09f1abd0ca64d68d5e864f11e456543178526048a18ac545061e117c6af84791f810c4e73f862f1db90c4631686451d150c3e3998713250605cc146841525662aec83e8170861b0c341878e810c5e3b8a17cc47108da0be2187c6270c823a12186c645010218b474742e986ea04a2171c2e9140e1cdc5014265a4ee496a097c073025d048e17181228403080413242f39e920bca16fc74505bd01d6357807483f30c940fc430b89ca44b2184cac520410c1e93b905285ff10842d341f9865e07e217dc0291c150be627084df23de181a179c8571ea6082a175c9f30e7a281a174c7470e762832173c01125b50b7616e8af915d20e1c57742df8e6a1d0c58042dd952a29fc1c28a7885af1e2c3d392c082e31b2c0b885650e7e2c1216ac9bb012e295a15dc819104a4cf2145c05322da4384062402d805a077c7f88fbf0f1a117485242878952480a13dc3c3015509ce23c81bc84c34cf4973879684bb15442a38ecc84b30c74211424788e2115a116c2990c1107ae92b84ad09be14420eac549257d071604b89e8836f0c8c0db419d88e215c4303412b9f4e4cf2078c0cd0045030606a82210f4237ca050c8191a21017e02f8f2900be00bc050812b08ee0304001811516a6075468e80bd0c52345c12e8fc10c5a14f45908d1f024e1df42108cbd0fd20b7a060c0a100be04ac23b80f10e0e03040ce8fc10516032431690031a35067602f80f10e0e0284314863f1a410306050819d018233aa0cec05f01e21c1c0508631043104660ce8680814b0a1408c40a180e6000c03981c50142029402f41c58c620282060c05f01e218c431680c0814301cc050412382f2048a097c047017202b639380ac8143000c02f80f10e0e11dc139805f01e21c1c23b843d1f8219142a682610051020632187a880ff15bc2e6405f80fe02842fa8081033e04ac0f78247045a000c6c381eb0a8e206431a805e8143091c040807f050e091c040819f038a11c409582590b0e04bc15d86310c5a3564000827b014209d469242bb8b0e04bc2388d5f1b0e35ac32287df1b2a34bc050827484b3091c12c880c825f1c4c307408d88e249aa03fc07f0102091c14392e080ff04bc0408247050e13741238081033e07142388129031a04ac2d787db004a10f4954808d00fe0ddc131911b057618c4316800105a31474165c49d0a4d0aee04082471abe34bc6b5854d236219140a68365103e48d46ca82bb0aa62ac2097c2cb0102067c123812e8597091c0408259050f067c89981ea80bf208440f88230ffa201c7c9805e84eb3fec8e390ae820f0a140bc80cf060a1c4408342698e2605e41498305077e) (ReplayFast.packedGroup 6 0x200c3fd810d0222016c119877300f503ee0a58252814b00ec080802b255203cc1988029014a0a140828d410efa195c77d882f0f1a1e1415287731e2221c40be8482814b03cc01481e900a6017c1f6803d09ba08340bc83051ce2033c8cd8b1d014a0b9c3c3858903ce46dc388867307820efc36f8355059e03ec104420da55203cc01481e900be0fb4198803d005604146a0877d0cae20bc83a82a50ade21c495c820d228d04060798101020a350458f84951c5a18b49818e2e82034aa40798331020a1df46a08de9169e38b2079c4dd017a3f740c7925d0aaa4adc0b681d322a243a408081d71f46003c10980f283a702f494f4105822a074c92e8104843b13548c5421782da0872051c57b1e6e4bb4843880308ca085c0208773014508f611e8da885230cc45ef8e068517077c8648efa84a3039422c8251237909be1278f14826b04d4656426b85a632a212bcea909aa425a129c1130a9a2792128c47109ba04a42f7852310e20b2c0f1424b88b2092a127c05326b605d2125ca1d012646f418f831d21dd09260b984150aaa0b22122c5590842014c92e8a1d234e1ae486842258ab20aba10ec5590b1e1084744420789aa05120f2c47b25bd078e26e84a70a5605ac3868508814708ec05141d380be188c6ba41bb8c46361a0dcc2c31b2106d60da862919d106d60128d8e836714fc2a68e208317017c68041359956006464d41218226350208dd02f0dc20ba2061c207028902fe3d187a50f2a3e4c3d681348173009467c4085818606ca006c04708ea02cc7fe902b034a0ad48199061044a0372005c003001643dc00640558c62190c767400ba1ee000c05f800300160154042800103c62db413740ab8b1e3652042c00b000602ac02a85f500d2046c05c90610c62011c05c8b93010902ae02a800b00062ddc6c08b7b04dd015600580551aae356c3148d5e80ab02ac001805510bd02ae0058d7f0c5635ea042c18b0155002e005805f000617d40348121010a0dcc02493691d99021602380b9089e49dc04241218006048402a80008243002c05c8059036a0dcc23d847902423bbc876824a836b000c005885f0093156403b400b8006012400081e3182a00bc23885590e0e49b46d880550b1e05cc00580d48093000c0da8047017200d408d92ab20c205b46498163089e174c2568fc918f2062c0e88049037607920dac00310ba01562ac8707158a011c05c803502364aac830816d20f6058c228886f1f92074c207841f0896172402a41a381221f44160419d80be35520ccc54325dd05ee131843e828b11f44084143891e12440a241218242216a09cc05323223fcc1f79040826f3f3c24680f2813f127424d81b880bb00cc22780b3107d009602e802506260174012831080d717fc86f405d9d7a0094006805d1c2a35e4035827d07ea027c2a781a2813f009402e8d79001a3854035827d02a2424c3c28f110f1a1dcc0178edd1b9e120c0be80c9013e3afa035c02500ba317c03e405d804a01740358733001a03ac13e855107ea18b413e81a31b0d0176012800d00b901ae012800d00ba1544035827d07ea18b46c38dd9005e46fc02f878b1d961e9c960817d013f1fa4438406b804a18b41468c83024501763168e22804b0034012809f026e01ac02e805701aa152409c8719090218bc6d88253029a060c99f821b106504e674283911ba90176399805c80d704dc04f8549004a003409c8719028605ec3178d570e66088421484e300d606620bdc06b1ce9050e012800d013e04dc09c85eb09021c642a4817b0c5e36c209cc5490e663a146bf83f90272050c6ea419996022aec7ca819c82873bec3c587a701d6066406a413984a23e1c8df41379d7a027c012800d026e03541fa84710a9204e40a181a3805e0544048878b0f4e066689292c082874ca40da4139826e035409c80c907ea152456c8143051206640d18d291a9207ae99e87931d51068e01782d7012106660be81831b8e06062fd885a828704dc06a81390e3211c42a4873300d6050a09cc3f50a9235fc0a890930f161e9c960817d0306403209bc7330a9204dc38c855b027105ee26a81830a4904e62388733051a093c38992ad1e2a142459486990e7e0b7c1a88b26826f0a34135409f804a003470d8137001a009475e87331c3604e438c855b0a8234ec06a8e1b08e21ccc04f8ae5051237945a780e90661050e1278ae482732f3c03e41378c5e37ca098d27718ad027e55d87290dba04a2012c6450049025e1e7812880bb156c0a14025864e151400687330c5a027c1868d5f22ba1ccc0128c1f026210a46fd84710ab61ccc110816913e6025c02e80e91b6d04c6238871302f60a5c20581750c11027e31684710a8a1ccc09c8137051e02dc127861f0262027c0078165030213fc30480ab238a0b8435e8170830302dc098800f0e660a3c127873305c60bac1ab922f20f2109a09bc2450056073c09b856f1ad60aec4d78d2e828711c410e41399d7a350a09bc3971e2903ae2ad8e7480fb0a34091400d801a01f4189800d00fa3b7403980bd061e43ec3fc8d0504fa35e46e7802b029e2d3c92f882f0122393400482a50f0a400c8b688071db2406c75f407d8ff21914006807d0c5a3a2c87d8d8680fb0034075864504fa00bc31681368017053c1b2882f01220a943c6878500fa1dcc788817d0015))))) (q (q (q (ReplayFast.packedGroup 6 0xec93b810182ee080c8ae40c380be00b406180c5020239ec081c03b01fd040601680c3018a017c01d80ff01da355207fc4dd08e204a42f7927710b6014c7f982cb01f7078c22640c3805a030a076cdc10aed01d626e8471025217bc0c68a25094e0f94848872b20660ad428e822b0d1e01d42ec80e481874a4c0b484dd08e22b6c0b68155092a21bc000862d1abe36dc0a78fa481470094000406388f611e4745402da2b600b202dc47309c6059489b829f0a1d00b6015803b005a11c402d806300be028c1b980c304ba1214410906b0ffa10dc21c84950ade03b484991bf02a23c540e08dba81db017c0128d7681870dcc02f80771ae235d40e788190bd615bc40f8ba1135e349a051c06300b6028c0768025018606f2076c07708f611e40768eef1cd6093472d40ed80ee11ec383847908ba283c72d828b163e0a9424a8871009605f407d8dd88147016c0318d67004a028c1118d891b2a12140e785eb103e15bc5d089af1a61028e6b3802b0e0e1534242882110521ff43d58437087212542b790d50a421f1c0a486a50301018e02d806300520dcc051805f009203b407f8ed70c7e3b3a07fc3730092017c314862d1da103b680180251c96316c76b81df00fa1fe405c925f1b99028e02d806300520dcc04e80a3036902960b680bd2312431a051c0bd0e0e156421087690ab205b49ae921717a902768018025042e36246ca8d51172e17ac03e87f919f2095c698406380b6018c051809d04960294714863f1c61029602d80630146027412580250c5238aa04ec24b0139028e01280a3018602949b48e24814b00ac05e8a1d20fe099c58f8efb1f8212543c4853d0ffe43d405240c388f611e477940a5a4ee11c461585ff21be04a42d084f717a61762051c245013b01dc23d84791c4501de076807680c7016c031824b0139018e02d802500c6359c6a28d891b2a02f44f1812f0bd645b469880b9054a0872031cd670056091469e8d430a7e17ac2428821103e1ff45d38103086d016e02d80a31b82018c954805f014a15bc83a814b1b9618b46e640a58a9a3c5402f8efb1f821e343c2847b0ee63c4474f8dcb02a22f7a051c05f00c635d45b9847109ba04a4165851d0c5a35da031c05b24ee094412780631e2a028c09d9277049e11c426e81290bde17840c692a9059604241b786730bfe19d48858b1f1df630ac20481490f1214f47888f4320ea3e4c7e0847b014a390c6e18c3b207a094c24b8573173a0dac119823b02fe47aa052cfc108f602945ef8daa814b0a2c152887102fa094a051d27708e2137409485ef0bc2063428a92a905961474084836f0ce617fc33a910b1856052429e80a3057a353a051c0a319f218b46b540a3814634bc6ca81df02260d941fa8281269606c2051c02b08f6121441087bd0ffa10dc21c857324f23aa407f87e116be1b4424484da80b71374238805b005202f47ee80e30aaa074c8a88fa30a120acc28e8f7080b749dc92e8251049e3c5402d927708e2137409485ef031a4aa4165810906de19cc2ff910b185610240a4853d1e223d0c7e0847b0521016e93b847109ba016c0944063a4ee093c23884dd0252063414481e9141e14841b790e3094e0c2c27c85ba80b7350c165851d0c5a3512016c03b005a016c02f806301463b241398d7280c700ec016805b014a018c0f28fc1033e06ca031c02b1b0a206441087fd086e12540e780630ace0c1c12f8d2d05761df2031cd85039e00ac40c88210ffa10dc3428495103e2e245c285af1b22018c24b8d4d0bce0c1c5d38d2c80c7073c2b9802b103220843fe84370d0a20a43d588231f26207c40b854708f22e245c2819f0242468403184970086010411d81ed0caa1e7c3f281850e3606a40d7933f07d6054a052c03b003204540158d87039e20642bd8821103e353c3fe85e5086e2e9c24a83071a5d016e052805b0052030c02f93691d91030e3fc8d851ae634b46c884d50185029602d8029022a1fe40dd86231aea17941038d2e80b7029402d824b26d63502052c05b014a4dac05e8a1d02da04740f2841b03b603b629e8fc0814b350412281b880b7045402d824b01d9016e08a86231a86091431c8d94805b029402f802d00b6028c6b9805f00564aa46e491bf02961e343c2878920d61dcc7888f930ffe208412f877d105e120c1b282a502fa2e740588485007e06848d040a380be01e608a80191ae9016e02d802d014a01e457392a9005632346448ddf0a9a044c8df814b0f121e2c1298f930ffe1e9c0bf928b207a097c0d880430efa0d048fe882e80f3016c01680a51b224aa42f5847b1a5a067c01581210a9a46bc8a48821105200243de87fd0f56097c3be865706ca06a482c828280b7029400c8115007600b40f881e92552006408a9277005634bc2a6811300b615bc2c0843910061fec3ff86390ee63c444118d95235e041c6b5814d17bd016e6978e711ad605341b2805b02fa06a420087a280b739c442d887105660b1c7b3820b14c6037c50d402da552029402d80a315ce398c6468ddf191246fc0a587891f264a2c81e854d04a6010c020823b00f200b2051d2a91a9a34b46c88b89033e00ac23d85eb024246bc8a488211046010c02087bd0ffa1f847c984370872135c031849900f715cc11d89ef01fd016e0528115003200ac5c88d4f171a077c79b80a3262e) (ReplayFast.packedGroup 6 0x357c0198475138602cc0d2800d1c763824745816904c2057205cc01100e6002c8148d42815740a46af40558c62015423d80a5037a012411340a5a052004202ac0110092002c02a409d813a0042040cdc1010102760058dfa813302149b48dc11c450216343801080ef01240ce407584361e8a02ac631013101260398010805b148c094401180aa1f74008804904fe017c0168011010a0154052402d80aa1f74016405580aa01d40c5807700ea015402f80ab013a328c05b861e813b02ac04e8e750a7a023424a805500ea423c7e2409d815613b402a805f00ea32dc651809d0052185467e862d1b82340a04ec631013901de318801080eb01d4276807508ea03a402a807719ee01245ab80750bea01a465f909f199e08a406c8d12815718c402440778c6201d4276804880eb015403b8075199e32b477d906b10420434042805500ee32b402a8dc1043101d604282b700ee01546568b570bea01a403a93691a2502862f5821c80ef18c40424055814201dc055802d00be191402a8ed7017215bc2c382b91c9102e662b85f500d2040486a4077815600b403b805f107902ae05c84ed01c202e40299277014201dc01682b71b0e02ac0628d4322da206441087fd23ca44ac24a808d04f502ae0b985f500d2190c32280ab1b19038605c871324ee028401682b70bea01a494980e1052e07f42a986450c863bdc1278608817300b405080b90c8a49dc23885f500d2427c0748101042203940798cf881cb11c42fa806924ee040409484df042200b432180a101ca435423c81751ddd03ce7798e3105763782070c0c501fd02e605c8077014200b432186450fb6365486a9277005a0adc2fa8069007a041416580c50a3a04e205cc077014200b415b8d4f046e11942b782990a4219146ca40a3829a07841b2813f0f4501de01686310146017c070837300ee02e2070c02d00be18c405180c39b8202e63228ed6814700b40508089056e028c062885b22da3fc48358821163e1254029927708e20adc2fa80690c8a44d405c808d048e44ac7f985ef01f609ea05cc85b02fa00ac05c827d1c46054412940b9a2da0a940298dc1068a33e44178de0814700b458f8495188215bc050927701120adc2fa806900ea19145f793691de50286318802c810b02140248011005a028405c81350172028c017811516c2344205cc0b9166601f205cc713051a02e422488211032344c23d862d090a038468a40b98e260a3466584790892208481240a1810a0124008802d0076028409a8115199a030c410906b212646fc9548590814349dc1378250810b01240088085013b00b4008809d00920924050805f1946034467f40a1851a05cc10a830f16b6048a04ec0490022021401d802d0022012492e824b025e091404e80d10545027668e862d1a3d012604e80570091027602f809d005a041c04e8011005a03cc08480a119ee02e40888048814300b4008809d009203cc0848111026a028408a8d1c81430544849906b10420064050411188e24ca2086c8191a2504262fb8c9a81e74aa4024c01122b6012206cc47309ba040409440a59946045467f4049813a00b406c8049014a32d46508cf70c2a09f2052c0f3195a32fc6898103014903ce23d854d090a2084079906b0206424a079cc990576329a024cc9b199e33141988ccb020611ec02440d980be0274008802d007603cc6628cef19ee006406c877c81e7017c04e8011005a00ec07981078052423c0de8ca281e7036409a8103212641ac410811501850366029927709ba11c41288129049e17bc165810906de05ac0c085ff03c646f422685cb0b461a7c1819146818734748d48ccc817300643be40a58256424a051c115199902763fc80110cca030c008802d007602740518b43014a156405c409d81860044016803b01b202f464c8ca709aa11e41b2809d195617948a1821d1036202415287c522da460497b8ca2813b329c23c809d04d5036608180d1005e02f406c80f3020e32f4688847909aa20bc1b28801012209e47de8784820f040c801828902da092c22a8a6681e7040c66b8cb108f213544138cda81b3040c0688dc501b232f45a78d1c81b303640794103829e1642079cd19169e32ea06cc217004a34845a78cc0818703cc00840a38ad63282024c4d5104d0046001802d0092030c0518cb302ca138c43f8713052e023473a8ceb0022003c314814100be339c4098ce1081a46f2061c02d0092028c02b8cb28147000c05184ed0091028e0518003005a330c0b48049167e00ec080821105763392051c0491eaa02d4024c003005a327c67580491986028c672854708f63f02051c02d0092017c67080c502050126001802d193e00b4675847b009215da03ac0e300ea3f72016c02d000600b406180a3020e036401680c300c611c401d84ed01d205a4072805f1cf236bc15d802881cb05dc3838471005649dc080812921aa15bc32984390ffe208c242853d0a1a027c2b180e4820f427c06cc02d0186017c06c8d5500be39ec03180770aed036601680c3020e031406c8063000218b46af82011f8103668b6805324ee030c016803b0e0e025c895827a812f11c42718161012e0362083c02d018600ec051810582da49dc23885590e0e21bc2c7935d08da039404f856321a9030e0618211005a017c01d8105181a0402082c0c30422)) (q (ReplayFast.packedGroup 6 0x1e343b987d30f0a00bc01b8471008e17ac1548f2703ba008c12b810b090209a43b680d509a20fc428882c10c56037406d82310242161c8d64257905e0a6a114d0930f1a1dcc3c285eb04ba3a941144199a052076c0cc8256853709a406a419980e640a40cc805503b61a1c00581b305361c1c28e815301520354966804b03610a6e81481db20520a6a0ccd0290d0e076c0cc81530a3a0a6a0ccd02903be484c3df87af1e4600a43438471003601cc00581b303c218bc0d787070c4a0a7c0d892cd03310a7e0258686853718bc0d741c7844e071c41742918c560382139c4dd0a6a14ec2a982730e550a1e03e80d4833305e406a4031805e00c402a40c7818e052c0878073022e03fa063c0c7021e01cc12e80fe818f00c40cc912309020dcc0638053006a008c87681e7089e0a1a146c10f01920412142c13f003204e2141c115036909f60a88fa484f319b432d85830c01082e11b820a84e7139c36d812884d311c40bc82690e2617720ccc5430306424c3c2878b102e1e9c965914b1f4903f600580d521261e343c587730f4e03f40cc9229027103f607e81ce84df05b4238818f09ba038c7e38fef10de3dc4191825588e20952135c1e9019205fa133c1b303a600640ed4263822a0592130c1db0192028a05cc073026a032405c425f839e032417d4061827e04e403080c284bb434c0864259984e484a12bc62b0051094e08a8122848b179412242518e224b1204dd341013604a2127c00b01010936005813a8497138c094424789c604a4165804a823f12b408f8c92848b1ba431d42438a86153c0a0408f9f12023a11dc15114d908ce0a5810c84571e6499e4229a42601da113c14f0905088e2ac824284273d2c10942218a2a009210ec4ed00ad07e618e81f881a713ac069421b8ece0ffc3b44219902a202210bc0d5169e041a109c8570d7603ba106c62b01f50346068818a84170fc4160420987ae0962060c23700b9003600680c0840700348274201801a2b620fec00d0f6107ce006904c83e300345a341ed801a31b20f4c00d1dcd079e0068ee283cb00345a441e3801a31ba06ac00d01a907860068b7683b700346bf41d3801a35f20e7c00d1c3507060068c76837f003463941bd801a31a20ddc00d179106e60068bcc836b003465241b3801a34ea0d8c00d1a5106be0068d808353003463c41a5801a31d20d1c00d18bd06860068bce833b0034770418b801a34220c2c00d1ca105fe0068ec282f7003476d4169801a3ba20b2c00d1c3105760068e8482ab003460a4153801a35e20a0c00d1dbd04fe0068e14827700346824139801a3b7209ac00d1a1504c60068eea825f003473f4123801a37ca090c00d1ba104760068e1c822300346e9410f801a3752086c00d1b49042e0068dce821300346eb4107801a32e2082c00d1b8d03fe0068db081f7003468340f3801a3b62076c00d1c2d03960068ee481c3003476240c3801a3afa05cc00d19f502ae0068e44814b003476040a3801a35ba04ec00d1ced02660068c48810f00347634085801a3432041c00d199102060068ce280ef00347264069801a38d2031c00d1ca9017e0068cd480bb00346f24055801a3522026c00d1ca501260068bea806700346ab4029801a35ea00dc00d16f50046006800b1be5003602a808508e2006c008800d089e46f401a80930b420ab40bd8eff09be04a42f08033009200a41318587043e042c2fa806900be04c42d1804710764ba4026854d037a4da422d827d0146376200dc00d00aa004422780930b4616848de8033005e00a4042804900be04c4023804d0bea01a426e84a702d6006c2a680351076442c8a3814902f221c484981bf054a1e2c0d187a70105006e04285f500d200a4024803300be04c40068011089e024c2d091bd094e05ac25585a301120adc00d40558066017c014805526d23b2a02ac0490066017c01480c301090136024803300220adc0058029013219147184033805202e402f808502620044023800d0bea01a4026844f00ba024c8de85a3093e153441d92e91a5e00cc6b392af1b0d00ce014808500220034026805d0bea01a402480b900be113c8de81310126168c023883b25d234bc2d0847109ba063425584a7228e04a4339810f10e20b2c88583dd07ae14740bc81bf006635aa026c02900be00448148d74809302142388029001a17d40348011009a00bc024809d183e011c02f80631cf613742278093237a04a42d184a721221c3404b883b221636dc8a3817910e21fa40b4404d8052004403980aa8037006c008800d04c6021435b8a90805301345738028809b01349b48028809b0044039800b0052021431880ed1be9006e0428471001a17d403487070aa60bf425d801b03e500a600890290c620044039802900aa1534023847b001a02142fa806916da356403b844f009a024c24f85a310764ba424293111a4901560148631010a11c426e81290bde06340088073001a17d40348b6d00ee113c02684a702d61c3488592a9059614240bc8d250a3a3eac0b48377044200ce1b28af080530044039800b001a00a402e8086801b021402a800d002201cc0528d8d1d1e2c7c9b484951dde191428e8ef6801b0154006801100e600cc040864300c7018c0de4081802201cc0428081001900ce008800b0c8637ea006c0550c8600440398085013a) (q (ReplayFast.packedGroup 6 0x1fe408390b909aa2842038c1591e69014638380a0808f01440238069031501462fa89dc808f3d5415b80b5008d013e0188082808f02040414017805642f2007c01701c6003c0c790051fba076c0d7804f008e18bc019404f81c6003c029925d1fd6000c39584710319005e07186ab002e003c027805324ba3fac39586690cb2199c0b58002809f013c03880e309ba15547ee849f008e057404e80510005011e007804680e3038c007824f1fba011e05e9151211a011a028c47104322fea027c2b704de000a00bc00f064619ac39580e2801f013c00b803b056e0c8c17782ed001e014405a81bf0092078414c829d21a6106438492c2809f005c18c8325001e43dc01d82b704da0c8c15a81bf03e202540244017809e005a028c18f00e2035a027c557031e4004391900509ba02bc0078539017a49742108249024e0b248a881d9200e4a1406a8f0b01be19b428e85f3054204a42838ac0801f09bc00787dd0075003e137800f015e013c942818f0aae14e40ec80bd0005013e01e879b24ba005e0c785570a720954001400f815e063c2ab85390172005c007805300a2013c80384dd0a3a1974334866d0ce206447f181190006317416491650be60d3c0ab91130a0e0c242c640b9a1d202f428e8002815f155c0c78534815b021c0d7806321b20002042c0850062002c08e40a9865e013c05640a19df61b343c4846d0ffe072430340478e56066c023400b80e6002a04dd0d900ed02361268073027501a601c842d213e048c01bc00d007608740548f5502ee02dc87f815502ba03fc03481011d5208443e0822b025d003684f821d006e0cc405481cf24523d0c3e787bf0f5e27dc0d0837b02ee040487f800d2052020a006c05d039e0aa415b802b015e07d4160856f21aa003201bc0a9043a00dc046810f0142262c086408d815200dc02c83f1056e427c10e837b029a0d944c5808d036e0b940e18f7f013608dc16a80b8813702a402692cd01b201da046c0a906ca0fc404d808d2669026e054821d06f611d404d40b995563dfc55640af8182048a054c4ed01a9019e1f38731008f0f94057403180ce00dc06a80a9008e00d40b18011092a01cc814849d0936006c01981db0d0e424418b803100aa484c31787bf035e1ffc64890d48153019c750801080cf00dc06a80670316020413f82828103000c033c03701aa13b4238803701aa1c4c0338eab020e02e404081b5029611c43898eab026a434c134805e80cf02e4040813500ce083202bc29300ad019e01b80d50172019c38980c70152017a063c081026a484c3178773010a1e348ab82971df606d2033c4950ade00dc06a84ed00ce06d205cc1e5006e0a1a02bc27924fa033c2c5816a806f067c02b803703e2079402f80c70102279c0da8151005e424c3c687850ee63c44065818b08e202e402980b1048e041a065c03700ae017c063808113ce0a0a063c037056e000c09a847100ae017c1bd82a9018e18bc0428521052a06d4017882f01d2041a063c1350b0e083205dc209024900de02b8687017640a40088495006e09f400d4037802211c40639029006e05bc24a80470596055c13e81db02a64b340d8802301e203347fd92f325a9026693b8098818f40a406540bba0520dec02a815100aa01cc0348011092a1a1c21d856f009a031c383822c80af015c81480470022067c01a849d0936058c343847101960fc406e801b212202ec12581fc8177067c008868700e611c424d849d008e00d40b1801b2122055c0a9854306f604a412584f509de06c454481830176096c52840dd8022125413e40db88e2011c0b192772406055c0b585a10039032e0398011092a09f401940578196062c0ef8057036a05448888361215e080a02bc0cb00ae0dec0f78e6480af032c0c581df0bca015c0838203029a0a043b9878d0c26456c0da40578196062c0f7837b02c2015c13a81b5054229f42bd823a819707940f88471048e04d423881e503e2041c0a680cb01024b34909813b0ee613743c681290202184c0da40cb820e11c41bd82030136032c0da828f016e2722065c1351d521dcc3c6814d0c25028690982a91e861f3c105408d838a2b22011c16103610046814807300460044019815d0d0e00bc2f580a1025e032c04680ff02963a9485f40cb80e6008c050812f02ba17ac8148033005e1a1c00880d502a202443c28ea50195028603980230d0e40a4019802f0022011c05080d502a202443c687850ee63c4405880cb809603fa058c82f2262089a050c4dd0d0e11c4065402381421a1c01180b101a9008e011868703323bec3c28f110f1a1dcc01781c70096043a011c0a10332008c3178efb0f1a1dcc8b7868701b6035402581f281b71a1c058c08d04d102860cc8073001602840e7811700b902860118199008e028426e80db009a04c43438efb07f211c43c6878b02521dcc3d385e121420a940588f4502fa043c2a7814b0359036e2f582a90c5e0a2c03140c7a1a618bc03140a1804640a4039800b0ab6028400684290532090c56940a18fba066404680c680471a1c025819900e6002c34387070a3a008c05080c781b60134063813881b73bec3c687730452484c11940a1839e0174198813f0902304a011c0730d0e002c01181cf066204fc154848101420a6a011c19900e61a1c011810f029609a407e40239df6) (ReplayFast.packedGroup 6 0x292021c03d000e0a2401080730b5e116400e82770086013c00c4043800e16bc00e802102da010c08f821501c204c41098b0c809f007c12f4043800e16bc00e8021017a05b408f821504262c2c4fe80868043001c0098073021604e40218021027e05b4027803d0512400c10a82f301e611640a0801d0d66030c13b859a809f001c009810b002a04e40d18077169e0a1a021c7890ffe068c003801500e6011c0128f4709a6050424a856f17de3a0c03e8061027e14f406a80418226031a003c007022a005200fc015029601cc023802709aa40ec0c180be80130054039806b008d001e0f48073008e001c0b28015002604448df87891f264a2c0208043001240f4118878d0ee6052c83a856f1f4a126424b81ed24be0354738807b0309001e03980470026044400382b70076003c50e817b02fe07a426a85eb0289001e15b803b00260c8418e831b0222001c0b2800f017a106c0b68a3f02f646245ea81d109aa14f40b4817d03d2120400f400783d201bc0398047002a044c0098111237e1e247c98ebb02fe4a2c003803f02961e2c3d387851e221e343b990750ade07b40de8337004e0adc033887102fa023c0d381330a9e0f14058804e80cf0a9416392b90bd6019c0c2406f80e6011c00a8113002604448df87891f263aec0bf928b00121e343b9916d03d20a9488f406b8226178a02fc54f00bd019e0398047002a009c037405b80e6011c00a81cf00260cc401380890bd639ac752805d0f0a1fec04584d31e8e052403f82008097005403980470256479a010d1bf0029007e38c9186802b456c00a401980260a3200ac01904c200640518073008e003c0a99263101211f400981b109aa00548a181d28033005400c80bd04cd006600a81d300360adc01d885b22da07e40ed82671fae003c20d80190c4206bc10d835d1edd00662ac8621035d005615b8069003e028c238801303620054007815309aa02f40398047004206bc210885900ce1c9400c402182a604b40ed401f856e01a400a803b143a106c007847100a6469c00c8859004a06ba00cc7310db60b1200ac2b700d2006c01d8015035e006423882d102ad006615b80690366004c0d88153002a06bc130801b03b601cc383807d01aa07ac02a803d141e07da00ac01502fa0adc03481b3002606c400d8073008e044c2a7807d040203541b283f500ea06aa00ac733056e01a4130801b007621c442d818105660b34025847102ae09cc0c685ef094e1cac1b781751e92007a009c01300b600640d7806b00e6011c02d8019005600540148013035e008406a81d30aea0912035d2a90049006602d82b700763fec0c3808d00d6032c00c406b9ff6061c046819702fa01cc023802700b6008406a82b70076032c05c80af02a213340ea405b816e30fc010c27f0041012e110815280430054025818700b6008400c405b8096061c954801301d5012e271815e804311840f48627033900563fc80150042097c0098073008e4aa42ad806100b6088403c818904cd008600980c10261007e0b8836909fa01c200cc013023a0064098401580a6023400982b7007601cc02392a90ab6016c00a91bd089a171c2d085a30b9602d439780210096025c133811502c2126c24e92e902d2059433981712392044c1aa801e8097023415b803b0a0a140404f4021a552004c397855b00b6023415b803b0e3e034c12889af01aa46ec05c808106d2150c08e4015a5523f3c009855b011a0adc01d80150566012c0668083095e2c9403580a702c200840a180c9073a0b82035c4e300d6051a041c4e303260254035c0831ed5012e7e784e32186064c04a8f6b02ce140c08d4015a5523f3c04682b70076028443884af2186065459280150b46099402580cd0cd2197400987150192474a00ac08d056e00ec0508871032a2c94336865d09c601ac0668015060e1652066c0132552156c8da406b8cba004c954855b011a0adc01d85d90d7e0d5c16c91b50cda01ac064c6690cba1c541b883e28183032404340b5856e00ec18d82b304c9006600c816880f3097c0098087044201e2009c0b5018214f4066801301aa02067fd817d0102456c133408180e6011c08a8165022605440474013819a02d427192a9056e00ec039841704fe059c38582671ff642bc41580f9022a064c1f381e302ca09ac0408013066502060238459033a0074040803d0309004e0298b250d6e1ae419a82b10b460b64226822f027a004c09b40cd816a023415b803b019711c412340c782a241d4047856f02fa0604290407980f209aa060c05b09c602d40b0926f04ce098c95480b500b6138c0b0926f0172099c03980470226150c7fd90af02fa0f8404781510af2035205cc28502f502d605e81870842056c2ac81d680b702dc13f805a815f0adc0d9825302c9028618f832b03261a0204ac19325a5023604c80c9034902164c282bf1305019615f806510ed020e1d290dc810308f4944405f87ea12c2027c78107f5011e023804f0005011e02381b5009e00c40688082809f013c09a85eb001e0234240805f008e06d406a800f011a1fe4083810304061354400405f810207940f8805f0e2605cc1498279010a21bc8cf8a650d324a92042c00f004a0212040c0810062020c007813503e2011c0da8025010a088c0b9815b042d020609a80310106003c046848101f6)))) (q (q (ReplayFast.packedGroup 5 0x5b43fc886f0e0e187427080d506ee0b7418080e700c628e202fc16d00062acc0058047201e003c21e837300be1344030802b1fe22c7c3c28789100e3e4c07a405f800611c421e800b00b6114c01e800f02da047c3fc8c650a221bec38980d506ee019c83e8741040a07fc0fd805e80cf03bc0e581cd0c09017e107907d156a00942ef80e480b710f4807805f0946002c0078373008e011402d8495002d017e007803f00be054a031c2ed245a088c35f405b887a000c0b68ab30016011c807800f004a016a030c00b008e003c0a981db025a06ba02fc00b008e003c04d402f8066000c017800d036500be01780470006073c23f81b9006606ec86c8c411fe21dbc58f805d0ade1a143c687850f1208c411f82350ee6201c7c9821f17f6478475d80d522de0d8c24380f70b3a0d9a017c011092a00bc0598b1f036500be00884950006073c23f8033034227dc2388f55059606cc0ab802f1e8e04fc40184a30ee6453c85e4007800e02ea02dc0070159013e00390328003001c000404b800e436a001c0070005010e00391908083001c062403f800e04ba019c0070245009e00382b48043001c07f401f800e027200ac00704e1004e0038032801302a4003c0070012003c04682b700760054044801300e6011c00f833102263704084801901aa080402f91e6803f001c004800f011a0adc01d801f0032035200fc009001e0054044801303fa01cc023802701221e343c287890ee63c447c980b1007e014c945825e803311c40ab82cb0729002600380150026010c00487130e0e0354012810902622d3c031400980120064003802108e200540098025021204c42f58ea5081100260048007003e0adc01d822480330024003801f08e20adc01d846d09be0064303802502ea1aa417f81a88033001c236928301aa004c00484e106ee02f401080150e0e13c427984f717a6088408481f3029e0b6a004c007003e11c415b803b011a002423686530032181a004c00708e204a4003808d056e00ec00c82cb00110066003802100261c4c38380d50442012a004c0070bc202340108471002a142429e855b00fa0354204801900123a940e7401980e6011c003801500260cc40208018803f010c00a801300e6011c00f81211cd6043200fc07308b200840038471003e013c01680bd00b603b2027c073008e010c00a804f015639ac052404f80e6011c00380150042009c931880920d61ff4269856f1e2a2fa406a4043809e010a016d1bd012645b442d844b0059013e00382890042004c15390030b0e148401280d500970424025811c8087010c01e8021002601cc023812103ce116400e85eb040e) (ReplayFast.packedGroup 4 0x5c00a801300060064019800f02da006c7508ab28037000c0128000803300540028019003d005600280150522029200ac0150033005c0cf803100b2010422c804a802b000c00c8015002e001404c84710036002c00884cb01da06cc24a849d0936091c11c8fa502d6017413c82008037006400a8047048208dc22c801a8033005c00280a305f6003c00587f90186011c08284d506e63bf40704015802a005c00c800b00223a840d9401988b2006c001801708e200b4020800f003a00f400c401b81da1284007803d0039005600b81ef0036011c00a8459137e01040b690fd0ac200a200dc017001603b487681b2802f005c00140198c56013200bc00d00d1001600b8005002601a40014005800a00bc0018037000a00bc00b801900623cac3bd87bd2426076a00cc00300b60014001802f006200ac00b898b0046006484d81528033005c0f0801b000a00bc01880590082000c21e80192552114c100899a8047005c0ed82a9000a00bc0188045029205e401180d526561de4945405b802e0014017803700a900fe7f88030802f001401782ab00610016807816d0ff2016c01e800b001e10f408f845300be12540018063000a054c0d884d500c10016007843d06e6002c02380451e8e005c401880509461dcc804803f000a04e2031c559093a)) (q (ReplayFast.packedGroup 3 0x26408980cb0042052c7d2808f20ea125429e854f0ade3a0c0004007800a0264001800b0032032c0088047001a001c0d981cf001218bc08e4011802a001404c8011006a113c24e849b0596036a004c05300b201046e0800904f5001e00180050132002c00c80cb0062044c02c804110b605f4003801b03b6015411b8258800f014c178916d00ae010c02780071452021200dc0311de200fc086878b02961e9c03281a68033132c4fb879b008e044c01c803d03c23bc4024400b8006003c012909f08e2002c0e081e10ab20142005d09f02da1fe40058047001e005400280990b1e050409881af0212120426a8efc802b) (q (ReplayFast.packedGroup 1 0x261c8db8a2901c2009c0364001802a001c01d80030012003c01282250001002600380330062016400180690082216c0be800300d2004c018803b000a) (ReplayFast.packedGroup 0 0x800500160bec0188113002e0164020801f08a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32373 : (runProg 6 (evenMask 217) (s32373,get4 s32373 0) p32373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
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
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h36 h38 h44 h56 h71 h74 h85 h98 h103 h104 h108 h110 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s32373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,(R Z4882 u8 8),Z922,Z922⟩,⟨Z1631,Z6398,Z1631,Z1631⟩,⟨Z2796,Z7439,Z2796,Z2796⟩⟩,⟨⟨Z190,Z3882,Z190,Z190⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5129,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u37 Z1972 37),(R Z6682 u119 119),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2952 57),(R Z7663 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4328 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u74 Z1347 74),Z5737,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u110 Z2372 110),(R Z6854 u119 119),(R u110 Z2372 110),(R u110 Z2372 110)⟩,Z3195⟩,⟨⟨Z727,Z4732,Z727,Z727⟩,⟨Z1504,Z6086,Z1504,Z1504⟩,⟨Z2571,(R Z7015 u104 104),Z2571,Z2571⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z970 91),Z4972,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1652,Z6490,Z1652,Z1652⟩,⟨(R u56 Z2861 56),Z7480,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4028 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1146 u85 85),Z5191,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2171 44),Z6720,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7704,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z608,Z4460,Z608,Z608⟩,⟨(R u91 Z1382 91),Z5799,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2403,(R Z6883 u119 119),Z2403,Z2403⟩,Z3236⟩,⟨⟨Z784,(R Z4761 u8 8),Z784,Z784⟩,⟨Z1534,Z6245,Z1534,Z1534⟩,⟨Z2623,(R Z7305 u119 119),Z2623,Z2623⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1008,Z5022,Z1008,Z1008⟩,⟨(R (R Z1787 u33 33) u36 36),Z6530,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u56 Z2877 56),Z7518,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z391,Z4100,Z391,Z391⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5431 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u44 Z2233 44),Z6778,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3102 u108 108),(R Z7772 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z666 u69 69),Z4548,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1399 27),Z5986,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2441 44),Z6943,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3277⟩,⟨⟨Z812,(R Z4793 u8 8),Z812,Z812⟩,⟨Z1552,Z6304,Z1552,Z1552⟩,⟨Z2662,Z7350,Z2662,Z2662⟩,Z3522⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3854,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1030,(R Z5088 u22 22),Z1030,Z1030⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z6613 u104 104),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u121 Z2935 121),Z7563,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4244,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1253 u120 120),(R (R Z5470 u22 22) u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6820,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u121 Z3149 121),(R Z7812 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u110 (R u74 Z704 74) 110),Z4632,(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨Z1447,Z6040,Z1447,Z1447⟩,⟨(R u57 Z2497 57),Z6981,(R u57 Z2497 57),(R u57 Z2497 57)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u1 Z840 1),(R Z4827 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1592 91),Z6346,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2700,(R Z7397 u119 119),Z2700,Z2700⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z930,(R Z4889 u8 8),Z930,Z930⟩,⟨Z1636,Z6452,Z1636,Z1636⟩,⟨(R Z2801 u120 120),Z7443,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z247,(R Z3980 u8 8),Z247,Z247⟩,⟨Z1134,Z5141,Z1134,Z1134⟩,⟨(R u57 Z2070 57),(R Z6701 u119 119),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2956 57),Z7679,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z560,(R Z4360 u22 22),Z560,Z560⟩,⟨(R u74 Z1353 74),(R Z5761 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u110 Z2376 110),(R Z6860 u104 104),(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3199⟩,⟨⟨Z754,(R Z4744 u8 8),Z754,Z754⟩,⟨Z1512,Z6091,Z1512,Z1512⟩,⟨Z2582,Z7030,Z2582,Z2582⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z979 91),Z4983,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,(R Z6502 u104 104),Z1656,Z1656⟩,⟨(R u56 Z2865 56),(R Z7484 u119 119),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4048 u8 8),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u21 Z1152 21),(R Z5313 u22 22),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2209,Z6727,Z2209,Z2209⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7710 u104 104) u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z621,(R Z4476 u36 36),Z621,Z621⟩,⟨(R u91 Z1387 91),Z5852,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,(R Z6924 u104 104),Z2414,Z2414⟩,(R Z3258 u119 119)⟩,⟨⟨(R Z799 u8 8),(R Z4766 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1538,(R Z6262 u104 104),Z1538,Z1538⟩,⟨Z2644,Z7317,Z2644,Z2644⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1014,Z5036,Z1014,Z1014⟩,⟨(R Z1813 u103 103),(R Z6572 u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2884 56),(R Z7537 u119 119),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4132 u22 22),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1232,(R Z5443 u22 22),Z1232,Z1232⟩,⟨(R u44 Z2242 44),(R Z6785 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3112 57),Z7788,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z671,(R Z4564 u36 36),Z671,Z671⟩,⟨(R u27 Z1404 27),(R Z6000 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2445,(R Z6951 u104 104),Z2445,Z2445⟩,(R u56 Z3282 56)⟩,⟨⟨Z820,(R (R Z4801 u8 8) u22 22),Z820,Z820⟩,⟨(R u27 Z1559 27),(R Z6317 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2677,Z7367,Z2677,Z2677⟩,Z3538⟩⟩,⟨⟨⟨Z174,Z3861,Z174,Z174⟩,⟨Z1034,(R Z5093 u22 22),Z1034,Z1034⟩,⟨(R u101 Z1898 101),(R Z6617 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2940 121),Z7634,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4264,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5588 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2317 101),Z6826,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3173,(R Z7816 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u74 Z708 74),Z4664,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u21 Z1461 21),Z6048,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u121 Z2529 121),Z6989,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u65 Z866 65),(R Z4838 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,(R Z6369 u104 104),Z1606,Z1606⟩,⟨(R u37 Z2714 37),Z7408,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R Z4911 u36 36),Z934,Z934⟩,⟨Z1643,(R Z6462 u104 104),Z1643,Z1643⟩,⟨(R Z2805 u120 120),(R Z7459 u119 119),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z3996 u8 8),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1138,(R Z5152 u36 36),Z1138,Z1138⟩,⟨(R u121 Z2106 121),Z6706,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2976 121),Z7684,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z582,(R Z4384 u36 36),Z582,Z582⟩,⟨(R u27 Z1367 27),(R Z5769 u36 36),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u110 Z2380 110),Z6875,(R u110 Z2380 110),(R u110 Z2380 110)⟩,(R u110 Z3203 110)⟩,⟨⟨Z760,(R (R Z4753 u8 8) u22 22),Z760,Z760⟩,⟨(R Z1521 u22 22),(R Z6095 u119 119),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2590 u98 98),(R Z7034 u119 119),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3403⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3750,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z989,(R Z4992 u36 36),Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6518,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2869 56),(R Z7488 u119 119),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R Z4064 u22 22),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u71 Z1180 71),Z5356,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z2220 u108 108),Z6765,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3052,(R Z7725 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z637,Z4512,Z637,Z637⟩,⟨(R u91 Z1391 91),Z5954,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,Z6931,Z2427,Z2427⟩,(R Z3263 u119 119)⟩,⟨⟨(R Z803 u8 8),(R Z4776 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1542,Z6280,Z1542,Z1542⟩,⟨(R u56 Z2648 56),(R Z7335 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3826,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1019,Z5066,Z1019,Z1019⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6593 u119 119),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u57 Z2923 57),(R Z7543 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1239,(R (R Z5454 u22 22) u36 36),Z1239,Z1239⟩,⟨Z2276,Z6792,Z2276,Z2276⟩,⟨(R u57 Z3124 57),Z7793,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z685,(R Z4584 u36 36),Z685,Z685⟩,⟨(R u91 Z1424 91),Z6018,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2455,Z6958,Z2455,Z2455⟩,Z3294⟩,⟨⟨Z824,(R (R Z4806 u8 8) u22 22),Z824,Z824⟩,⟨(R u27 Z1571 27),Z6330,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2688,(R Z7373 u104 104),Z2688,Z2688⟩,Z3546⟩⟩,⟨⟨⟨Z181,Z3868,Z181,Z181⟩,⟨Z1038,(R Z5099 u22 22),Z1038,Z1038⟩,⟨(R u110 (R u101 Z1939 101) 110),(R (R Z6621 u104 104) u119 119),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 Z2944 121),Z7640,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4284,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5653 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 Z2358 110),(R Z6831 u104 104),(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R Z3182 u46 46),(R Z7846 u119 119),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨(R u110 Z712 110),Z4684,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1494 u85 85),Z6066,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u34 Z2547 34),Z7004,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3322⟩,⟨⟨Z898,(R (R Z4849 u8 8) u36 36),Z898,Z898⟩,⟨Z1620,Z6385,Z1620,Z1620⟩,⟨(R u101 Z2734 101),Z7425,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),Z4945,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1648,Z6478,Z1648,Z1648⟩,⟨(R u56 Z2813 56),(R Z7465 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4012 u8 8) u36 36),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1142 u85 85),Z5162,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 (R u34 Z2131 34) 44),Z6715,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u121 Z2980 121),(R Z7697 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z596,(R Z4432 u36 36),Z596,Z596⟩,⟨(R u91 Z1378 91),(R Z5776 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,(R Z6879 u119 119),Z2389,Z2389⟩,Z3219⟩,⟨⟨(R u71 Z768 71),(R Z4757 u8 8),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1527,Z6233,Z1527,Z1527⟩,⟨Z2594,(R Z7299 u104 104),Z2594,Z2594⟩,Z3446⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3756,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1002,(R Z5013 u36 36),Z1002,Z1002⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z6526 u119 119),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u56 Z2873 56),Z7509,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u71 Z384 71),(R Z4084 u36 36),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1206,(R Z5379 u36 36),Z1206,Z1206⟩,⟨(R u44 Z2226 44),(R Z6771 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3096,(R Z7730 u119 119),Z3096,Z3096⟩⟩,⟨⟨(R Z643 u5 5),Z4528,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1395 27),Z5970,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2433 u103 103),Z6937,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3270⟩,⟨⟨Z808,(R Z4786 u8 8),Z808,Z808⟩,⟨Z1548,(R Z6288 u119 119),Z1548,Z1548⟩,⟨(R u56 Z2654 56),Z7342,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3512⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z1026,(R Z5078 u36 36),Z1026,Z1026⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6598,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2931 121),Z7558,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4212,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1249 u120 120),(R (R Z5465 u22 22) u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2296 37),Z6802,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3138 121),(R Z7808 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z700,Z4612,Z700,Z700⟩,⟨(R u91 Z1428 91),Z6026,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 Z2477 110),Z6977,(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3302⟩,⟨⟨Z828,(R (R Z4812 u8 8) u22 22),Z828,Z828⟩,⟨(R u91 Z1585 91),Z6340,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2695 u120 120),(R Z7390 u119 119),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3566⟩⟩,⟨⟨⟨Z186,Z3876,Z186,Z186⟩,⟨(R u21 Z1055 21),(R Z5117 u36 36),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1960 37),(R Z6628 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2948 57),Z7655,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4312,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1330 u10 10),(R Z5670 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u110 Z2367 110),Z6838,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3188,(R Z7852 u119 119),Z3188,Z3188⟩⟩,⟨⟨(R u110 (R u74 Z716 74) 110),Z4704,(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨(R Z1499 u85 85),(R Z6071 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u34 Z2558 34),(R Z7011 u104 104),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3351⟩,⟨⟨Z911,(R (R Z4860 u8 8) u36 36),Z911,Z911⟩,⟨Z1626,Z6390,Z1626,Z1626⟩,⟨(R u56 Z2764 56),Z7431,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,(R Z4886 u8 8),Z924,Z924⟩,⟨Z1632,Z6449,Z1632,Z1632⟩,⟨Z2797,Z7440,Z2797,Z2797⟩⟩,⟨⟨Z191,Z3883,Z191,Z191⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5131,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1983 u7 7),(R Z6684 u119 119),(R Z1983 u7 7),(R Z1983 u7 7)⟩,⟨(R u57 Z2953 57),(R Z7664 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4332 u22 22) u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1349 74),Z5750,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u110 Z2373 110),Z6855,(R u110 Z2373 110),(R u110 Z2373 110)⟩,(R u110 Z3196 110)⟩,⟨⟨Z728,(R Z4735 u8 8),Z728,Z728⟩,⟨Z1506,Z6088,Z1506,Z1506⟩,⟨Z2574,Z7027,Z2574,Z2574⟩,Z3359⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3691,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z971 91),Z4979,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,Z6492,Z1653,Z1653⟩,⟨(R u56 Z2862 56),(R Z7481 u119 119),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4032 u8 8),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1147,(R Z5193 u22 22),Z1147,Z1147⟩,⟨(R u44 Z2175 44),Z6722,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7707 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4464,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1383 91),Z5820,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2404,Z6917,Z2404,Z2404⟩,Z3240⟩,⟨⟨Z787,(R Z4762 u8 8),Z787,Z787⟩,⟨Z1535,Z6246,Z1535,Z1535⟩,⟨Z2630,Z7306,Z2630,Z2630⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3784,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1011,Z5026,Z1011,Z1011⟩,⟨(R (R Z1788 u33 33) u36 36),Z6531,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u56 Z2878 56),(R Z7520 u119 119),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z393,Z4112,Z393,Z393⟩,⟨Z1228,(R Z5432 u22 22),Z1228,Z1228⟩,⟨(R u44 Z2235 44),Z6781,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3103 u108 108),(R Z7773 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z668 u69 69),Z4552,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1401 27),Z5988,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2442 44),(R Z6944 u119 119),(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u56 Z3278 56)⟩,⟨⟨Z815,(R Z4794 u8 8),Z815,Z815⟩,⟨Z1553,Z6305,Z1553,Z1553⟩,⟨(R u56 Z2665 56),(R Z7351 u119 119),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3858,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1031,(R Z5090 u22 22),Z1031,Z1031⟩,⟨(R u101 Z1890 101),(R Z6614 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2936 121),(R Z7564 u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4248,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1254,(R (R Z5472 u22 22) u36 36),Z1254,Z1254⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6821 u104 104),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u121 Z3150 121),(R (R Z7813 u104 104) u119 119),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z705,Z4640,Z705,Z705⟩,⟨(R u21 Z1449 21),Z6042,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u121 Z2516 121),(R Z6984 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4828 u8 8) u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1596 91),Z6348,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2703 37),Z7399,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,(R Z4891 u8 8),Z931,Z931⟩,⟨Z1640,Z6458,Z1640,Z1640⟩,⟨(R Z2802 u120 120),(R Z7453 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z3984 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1135,Z5146,Z1135,Z1135⟩,⟨(R u57 Z2083 57),(R Z6702 u119 119),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2973 121),(R Z7680 u119 119),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z565,(R Z4364 u22 22),Z565,Z565⟩,⟨Z1355,(R Z5763 u36 36),Z1355,Z1355⟩,⟨(R u110 Z2377 110),(R (R Z6861 u104 104) u119 119),(R u110 Z2377 110),(R u110 Z2377 110)⟩,(R u110 Z3200 110)⟩,⟨⟨(R u71 Z755 71),(R Z4748 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1513,Z6092,Z1513,Z1513⟩,⟨Z2585,Z7031,Z2585,Z2585⟩,Z3376⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3727,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z980 91),Z4984,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,(R Z6503 u104 104),Z1657,Z1657⟩,⟨(R u56 Z2866 56),Z7485,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z4052,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R u21 Z1161 21),(R Z5315 u22 22),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2214,Z6728,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7711 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z628,Z4488,Z628,Z628⟩,⟨(R u91 Z1388 91),Z5854,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,Z6928,Z2415,Z2415⟩,(R Z3259 u119 119)⟩,⟨⟨Z800,(R Z4767 u8 8),Z800,Z800⟩,⟨Z1539,(R Z6263 u104 104),Z1539,Z1539⟩,⟨(R Z2645 u119 119),(R Z7318 u119 119),(R Z2645 u119 119),(R Z2645 u119 119)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1015,Z5039,Z1015,Z1015⟩,⟨(R Z1814 u103 103),Z6582,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2915 57),Z7538,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4148,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1233,(R (R Z5444 u22 22) u36 36),Z1233,Z1233⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6788,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 Z3116 57),(R Z7789 u119 119),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z673,(R Z4568 u36 36),Z673,Z673⟩,⟨(R u91 Z1421 91),Z6010,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2452 44),Z6955,(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R u56 Z3284 56)⟩,⟨⟨Z821,(R (R Z4802 u8 8) u22 22),Z821,Z821⟩,⟨(R u27 Z1560 27),(R Z6318 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2681,(R Z7368 u119 119),Z2681,Z2681⟩,Z3539⟩⟩,⟨⟨⟨Z175,Z3862,Z175,Z175⟩,⟨Z1035,(R Z5095 u22 22),Z1035,Z1035⟩,⟨(R u101 Z1899 101),(R Z6618 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2941 121),(R Z7635 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4268,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5591,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),(R Z6827 u119 119),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3179 u46 46),(R (R Z7817 u104 104) u119 119),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R u74 Z709 74),Z4668,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u21 Z1467 21),Z6054,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u121 Z2532 121),(R Z6990 u119 119),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3317⟩,⟨⟨(R u65 Z872 65),(R (R Z4839 u8 8) u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1609,(R Z6370 u104 104),Z1609,Z1609⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7409 u119 119),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4914,Z935,Z935⟩,⟨Z1645,(R Z6463 u104 104),Z1645,Z1645⟩,⟨(R u56 Z2807 56),Z7460,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z284,(R Z4000 u8 8),Z284,Z284⟩,⟨Z1139,(R Z5154 u36 36),Z1139,Z1139⟩,⟨Z2112,(R Z6709 u119 119),Z2112,Z2112⟩,⟨(R u121 Z2977 121),(R Z7685 u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4412,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1368 27),(R Z5771 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u110 Z2381 110),(R Z6876 u119 119),(R u110 Z2381 110),(R u110 Z2381 110)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u71 Z761 71),(R Z4754 u8 8),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R Z1524 u22 22),(R Z6096 u119 119),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2591 u98 98),Z7035,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z4995,Z992,Z992⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6520,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2870 56),Z7501,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u71 Z380 71),Z4068,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u71 Z1182 71),(R Z5374 u36 36),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2221 u108 108),Z6767,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u44 Z3069 44),Z7726,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4516 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1392 91),Z5956,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2429 u103 103),Z6932,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3264⟩,⟨⟨Z805,(R Z4777 u8 8),Z805,Z805⟩,⟨Z1543,Z6282,Z1543,Z1543⟩,⟨Z2649,Z7338,Z2649,Z2649⟩,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1021,Z5070,Z1021,Z1021⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6594 u119 119),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u57 Z2925 57),(R (R Z7544 u104 104) u119 119),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4164,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1241,(R Z5457 u22 22),Z1241,Z1241⟩,⟨(R u37 Z2290 37),Z6794,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3132 121),(R Z7794 u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z696 u10 10) u46 46),(R Z4588 u36 36),(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,⟨(R u91 Z1425 91),Z6020,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 Z2464 110),Z6971,(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3296⟩,⟨⟨Z825,(R (R Z4807 u8 8) u22 22),Z825,Z825⟩,⟨(R u27 Z1572 27),Z6334,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2689,(R Z7374 u104 104),Z2689,Z2689⟩,Z3550⟩⟩,⟨⟨⟨Z183,Z3873,Z183,Z183⟩,⟨Z1039,(R Z5100 u22 22),Z1039,Z1039⟩,⟨(R u110 (R u101 Z1940 101) 110),(R (R Z6622 u104 104) u119 119),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2945 121),(R Z7641 u119 119),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4296,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5656,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 Z2361 110),Z6834,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨(R Z3184 u46 46),(R Z7848 u119 119),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨(R u110 Z713 110),Z4688,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1495 u85 85),Z6068,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u34 Z2551 34),Z7006,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3326⟩,⟨⟨(R Z904 u22 22),(R Z4852 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1621,Z6386,Z1621,Z1621⟩,⟨(R (R Z2748 u85 85) u119 119),(R Z7426 u104 104),(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),(R Z4954 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,Z6482,Z1649,Z1649⟩,⟨(R u56 Z2815 56),(R (R Z7466 u104 104) u119 119),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4016 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1143 u85 85),Z5175,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u110 (R u74 Z2150 74) 110),Z6716,(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,⟨(R u121 Z2981 121),Z7700,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4440,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1379 91),(R Z5780 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,Z6880,Z2392,Z2392⟩,Z3231⟩,⟨⟨(R u71 Z770 71),(R (R Z4758 u8 8) u36 36),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1528,Z6234,Z1528,Z1528⟩,⟨Z2600,Z7302,Z2600,Z2600⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,(R Z5014 u36 36),Z1003,Z1003⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z6527 u119 119),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u56 Z2874 56),(R Z7510 u119 119),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u71 Z385 71),Z4088,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u56 Z1208 56),Z5403,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2227 44),Z6775,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3099 u108 108),Z7731,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z644 u5 5),Z4532,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1396 27),Z5974,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2434 u103 103),(R Z6938 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u56 Z3272 56)⟩,⟨⟨Z809,(R Z4787 u8 8),Z809,Z809⟩,⟨Z1549,Z6290,Z1549,Z1549⟩,⟨Z2656,Z7344,Z2656,Z2656⟩,Z3517⟩⟩,⟨⟨⟨Z149,Z3839,Z149,Z149⟩,⟨Z1027,Z5079,Z1027,Z1027⟩,⟨(R u37 Z1879 37),Z6600,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2932 121),(R Z7559 u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4216 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1250 u120 120),(R (R Z5466 u22 22) u36 36),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2299 u46 46),(R Z6804 u119 119),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R u121 Z3142 121),(R Z7809 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u110 Z701 110),Z4616,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u91 Z1429 91),Z6028,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6978,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3303⟩,⟨⟨Z829,(R (R Z4816 u8 8) u36 36),Z829,Z829⟩,⟨(R u91 Z1586 91),(R Z6341 u119 119),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2696 u120 120),Z7392,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3568⟩⟩,⟨⟨⟨Z187,Z3879,Z187,Z187⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5120,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u37 Z1961 37),Z6676,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2949 57),(R Z7658 u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4316 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1331 u10 10),Z5692,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u110 Z2368 110),(R Z6848 u104 104),(R u110 Z2368 110),(R u110 Z2368 110)⟩,(R u110 Z3192 110)⟩,⟨⟨(R u110 Z717 110),Z4708,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1500,(R Z6072 u104 104),Z1500,Z1500⟩,⟨(R u34 Z2560 34),(R Z7012 u104 104),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3352⟩,⟨⟨Z914,(R (R Z4863 u8 8) u36 36),Z914,Z914⟩,⟨Z1628,(R Z6393 u119 119),Z1628,Z1628⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7432 u119 119),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,(R Z4887 u8 8),Z927,Z927⟩,⟨Z1634,Z6450,Z1634,Z1634⟩,⟨Z2799,Z7441,Z2799,Z2799⟩⟩,⟨⟨Z192,Z3884,Z192,Z192⟩,⟨Z1132,Z5135,Z1132,Z1132⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6696 u119 119),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2954 57),(R (R Z7665 u104 104) u119 119),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4344 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1350 74),Z5751,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u110 Z2374 110),(R Z6858 u104 104),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3197⟩,⟨⟨Z734,(R Z4740 u8 8),Z734,Z734⟩,⟨Z1507,Z6089,Z1507,Z1507⟩,⟨Z2578,Z7028,Z2578,Z2578⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3692,Z35,Z35⟩,⟨(R u91 Z973 91),Z4980,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,Z6498,Z1654,Z1654⟩,⟨(R u56 Z2863 56),Z7482,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4040 u8 8),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1148,(R Z5237 u36 36),Z1148,Z1148⟩,⟨(R u44 Z2177 44),(R Z6723 u104 104),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7708 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z618,Z4468,Z618,Z618⟩,⟨(R u91 Z1384 91),Z5829,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2406,Z6920,Z2406,Z2406⟩,Z3241⟩,⟨⟨Z789,(R Z4763 u8 8),Z789,Z789⟩,⟨Z1536,Z6258,Z1536,Z1536⟩,⟨(R Z2641 u119 119),(R Z7312 u104 104),(R Z2641 u119 119),(R Z2641 u119 119)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3786,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1012,Z5029,Z1012,Z1012⟩,⟨(R (R Z1789 u33 33) u36 36),Z6532,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u56 Z2879 56),(R Z7531 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z405 u104 104),Z4116,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1229,(R Z5436 u22 22),Z1229,Z1229⟩,⟨(R u44 Z2236 44),Z6782,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3105,(R (R Z7774 u104 104) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R Z669 u69 69),(R Z4556 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1402 27),Z5994,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2443,Z6945,Z2443,Z2443⟩,(R u56 Z3279 56)⟩,⟨⟨Z817,(R (R Z4799 u8 8) u22 22),Z817,Z817⟩,⟨(R u27 Z1554 27),Z6306,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2675,Z7352,Z2675,Z2675⟩,Z3525⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3859,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1032,(R Z5091 u22 22),Z1032,Z1032⟩,⟨(R u101 Z1891 101),(R Z6615 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2938 121),Z7565,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4252,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5493 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),Z6824,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3155,(R Z7814 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u110 Z706 110),Z4644,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u21 Z1455 21),Z6044,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2523 121),Z6987,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4831 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1597 91),Z6358,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7403 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3647,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z932,(R Z4902 u8 8),Z932,Z932⟩,⟨Z1641,Z6460,Z1641,Z1641⟩,⟨(R Z2803 u120 120),Z7457,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z3988 u8 8),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1136,(R Z5149 u36 36),Z1136,Z1136⟩,⟨(R u121 Z2093 121),(R Z6703 u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2974 121),Z7681,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z570,Z4372,Z570,Z570⟩,⟨(R u27 Z1363 27),(R Z5765 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u110 Z2378 110),(R Z6862 u104 104),(R u110 Z2378 110),(R u110 Z2378 110)⟩,(R u110 Z3201 110)⟩,⟨⟨(R u71 Z758 71),(R Z4751 u8 8),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1516,(R Z6093 u119 119),Z1516,Z1516⟩,⟨(R Z2588 u98 98),(R Z7032 u119 119),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z982 91),Z4988,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1658,(R Z6504 u104 104),Z1658,Z1658⟩,⟨(R u56 Z2867 56),(R Z7486 u119 119),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z4056,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R u21 Z1163 21),(R Z5316 u22 22),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2217 u108 108),(R Z6729 u119 119),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7723,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z630,Z4496,Z630,Z630⟩,⟨(R u91 Z1389 91),Z5872,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,Z6929,Z2418,Z2418⟩,Z3260⟩,⟨⟨(R Z801 u8 8),(R Z4771 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1540,(R Z6264 u104 104),Z1540,Z1540⟩,⟨(R Z2646 u119 119),Z7332,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,Z5040,Z1016,Z1016⟩,⟨(R Z1817 u103 103),Z6586,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2916 57),(R Z7541 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4152 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1235,(R Z5447 u22 22),Z1235,Z1235⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6790,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z3117 57),Z7790,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z674,(R Z4572 u36 36),Z674,Z674⟩,⟨(R u91 Z1422 91),Z6014,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2453 44),Z6956,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3291⟩,⟨⟨Z822,(R (R (R Z4803 u8 8) u22 22) u36 36),Z822,Z822⟩,⟨(R u27 Z1564 27),(R Z6319 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2682,Z7369,Z2682,Z2682⟩,Z3540⟩⟩,⟨⟨⟨Z176,Z3864,Z176,Z176⟩,⟨Z1036,(R Z5096 u22 22),Z1036,Z1036⟩,⟨(R u101 Z1901 101),(R Z6619 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2942 121),Z7638,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4272,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5601,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),Z6828,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3180,Z7843,Z3180,Z3180⟩⟩,⟨⟨(R u110 (R u74 Z710 74) 110),Z4672,(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨Z1470,Z6056,Z1470,Z1470⟩,⟨Z2537,Z6991,Z2537,Z2537⟩,Z3319⟩,⟨⟨(R Z878 u85 85),(R Z4842 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1614,(R Z6371 u104 104),Z1614,Z1614⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7410,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z4924,Z936,Z936⟩,⟨Z1646,(R Z6464 u104 104),Z1646,Z1646⟩,⟨(R u56 Z2808 56),(R Z7463 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z285,(R Z4004 u8 8),Z285,Z285⟩,⟨Z1140,(R Z5155 u36 36),Z1140,Z1140⟩,⟨Z2117,(R Z6710 u119 119),Z2117,Z2117⟩,⟨(R u121 Z2978 121),Z7686,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z592 74),Z4416,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1371 27),(R Z5773 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2382,Z6877,Z2382,Z2382⟩,Z3206⟩,⟨⟨(R u71 Z764 71),(R Z4755 u8 8),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R Z1525 u22 22),Z6098,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2592 u98 98),(R Z7036 u119 119),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3443⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3753,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z995,Z5005,Z995,Z995⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6522,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u56 Z2871 56),(R Z7504 u104 104),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u71 Z381 71),Z4072,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z5376 u36 36),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2222,Z6768,Z2222,Z2222⟩,⟨Z3074,(R Z7728 u119 119),Z3074,Z3074⟩⟩,⟨⟨(R Z640 u5 5),Z4520,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1393 91),Z5966,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2430 u103 103),Z6934,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u56 Z3266 56)⟩,⟨⟨Z806,(R Z4783 u8 8),Z806,Z806⟩,⟨Z1544,(R Z6285 u119 119),Z1544,Z1544⟩,⟨Z2651,Z7340,Z2651,Z2651⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1022,(R Z5073 u22 22),Z1022,Z1022⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6595 u119 119),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u57 Z2929 57),(R Z7545 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z486 74),Z4180,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1244,(R Z5462 u22 22),Z1244,Z1244⟩,⟨(R u37 Z2291 37),(R Z6798 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),Z7795,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4592,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1426 91),(R Z6022 u119 119),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u110 Z2465 110),Z6973,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3297⟩,⟨⟨Z826,(R (R Z4810 u8 8) u22 22),Z826,Z826⟩,⟨(R u91 Z1580 91),Z6336,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2693,(R (R Z7375 u104 104) u119 119),Z2693,Z2693⟩,Z3563⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,⟨Z1040,(R Z5101 u22 22),Z1040,Z1040⟩,⟨(R u101 Z1941 101),(R (R Z6624 u104 104) u119 119),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2946,Z7642,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z511 74),Z4304,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1307,Z5662,Z1307,Z1307⟩,⟨(R u110 Z2362 110),Z6836,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨Z3186,(R Z7849 u119 119),Z3186,Z3186⟩⟩,⟨⟨(R u74 Z714 74),Z4692,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1496,(R Z6069 u104 104),Z1496,Z1496⟩,⟨(R u34 Z2553 34),(R Z7007 u119 119),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3339⟩,⟨⟨(R Z906 u22 22),(R Z4853 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1622,Z6387,Z1622,Z1622⟩,⟨Z2753,Z7429,Z2753,Z2753⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),(R (R Z4956 u22 22) u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1650,(R Z6486 u119 119),Z1650,Z1650⟩,⟨Z2824,(R Z7467 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R Z296 u69 69),(R Z4020 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1144 u85 85),Z5180,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u110 (R u74 Z2162 74) 110),Z6717,(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,⟨(R u121 Z2982 121),Z7702,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4444,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1380 91),Z5789,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2394,(R Z6881 u119 119),Z2394,Z2394⟩,Z3233⟩,⟨⟨Z773,(R Z4759 u8 8),Z773,Z773⟩,⟨Z1530,Z6237,Z1530,Z1530⟩,⟨Z2606,Z7303,Z2606,Z2606⟩,Z3449⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3775,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1005,(R Z5018 u36 36),Z1005,Z1005⟩,⟨Z1765,(R Z6528 u119 119),Z1765,Z1765⟩,⟨(R u56 Z2875 56),(R Z7514 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u71 Z387 71),Z4092,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u56 Z1210 56),Z5405,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2229 44),Z6776,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3100,(R Z7732 u119 119),Z3100,Z3100⟩⟩,⟨⟨Z647,Z4536,Z647,Z647⟩,⟨(R u27 Z1397 27),Z5982,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,Z6941,Z2435,Z2435⟩,(R u56 Z3273 56)⟩,⟨⟨Z810,(R Z4788 u8 8),Z810,Z810⟩,⟨Z1550,Z6294,Z1550,Z1550⟩,⟨(R u56 Z2658 56),(R Z7345 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3840,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1028,Z5083,Z1028,Z1028⟩,⟨(R u37 Z1880 37),(R Z6611 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2933 121),Z7561,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4224,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1251 u120 120),(R (R Z5467 u22 22) u36 36),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6805,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u121 Z3143 121),(R (R Z7810 u104 104) u119 119),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4624,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1430 91),Z6038,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),Z6979,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3306⟩,⟨⟨Z830,(R Z4818 u8 8),Z830,Z830⟩,⟨(R u91 Z1590 91),(R Z6342 u119 119),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2698 u120 120),(R Z7393 u119 119),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3570⟩⟩,⟨⟨⟨Z188,Z3880,Z188,Z188⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5127,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u37 Z1969 37),Z6678,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2950 57),Z7659,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4320 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1344,Z5707,Z1344,Z1344⟩,⟨(R u110 Z2369 110),Z6851,(R u110 Z2369 110),(R u110 Z2369 110)⟩,Z3193⟩,⟨⟨Z724,Z4724,Z724,Z724⟩,⟨Z1501,Z6082,Z1501,Z1501⟩,⟨Z2563,(R Z7013 u104 104),Z2563,Z2563⟩,Z3353⟩,⟨⟨Z918,(R (R Z4865 u8 8) u36 36),Z918,Z918⟩,⟨Z1629,(R Z6394 u119 119),Z1629,Z1629⟩,⟨Z2784,Z7433,Z2784,Z2784⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,(R Z4888 u8 8),Z929,Z929⟩,⟨Z1635,Z6451,Z1635,Z1635⟩,⟨(R Z2800 u120 120),(R Z7442 u119 119),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z193,(R Z3976 u8 8),Z193,Z193⟩,⟨Z1133,(R Z5138 u36 36),Z1133,Z1133⟩,⟨(R u57 Z2067 57),Z6700,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2955 57),(R Z7666 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4348 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u74 Z1352 74),Z5752,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u110 Z2375 110),(R Z6859 u104 104),(R u110 Z2375 110),(R u110 Z2375 110)⟩,(R u110 Z3198 110)⟩,⟨⟨(R u71 Z752 71),(R (R Z4741 u8 8) u36 36),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1510,Z6090,Z1510,Z1510⟩,⟨Z2580,(R Z7029 u119 119),Z2580,Z2580⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z977 91),Z4982,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1655,(R Z6501 u104 104),Z1655,Z1655⟩,⟨(R u56 Z2864 56),Z7483,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u71 Z334 71),(R Z4044 u8 8),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u21 Z1150 21),(R Z5269 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2207,Z6726,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7709 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z619,Z4472,Z619,Z619⟩,⟨(R u91 Z1385 91),Z5851,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2407,Z6923,Z2407,Z2407⟩,Z3247⟩,⟨⟨(R Z798 u8 8),(R Z4765 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1537,(R Z6261 u104 104),Z1537,Z1537⟩,⟨(R Z2642 u119 119),Z7316,(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1013,Z5033,Z1013,Z1013⟩,⟨Z1801,(R Z6570 u104 104),Z1801,Z1801⟩,⟨(R u56 Z2881 56),Z7535,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,⟨Z1230,(R Z5441 u22 22),Z1230,Z1230⟩,⟨(R u44 Z2239 44),Z6784,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3106 57),(R Z7775 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4560 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1403 27),(R Z5998 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2444,Z6947,Z2444,Z2444⟩,(R u56 Z3281 56)⟩,⟨⟨Z819,(R (R Z4800 u8 8) u22 22),Z819,Z819⟩,⟨(R u27 Z1558 27),Z6316,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2676,(R Z7362 u104 104),Z2676,Z2676⟩,Z3536⟩⟩,⟨⟨⟨Z172,Z3860,Z172,Z172⟩,⟨Z1033,(R (R Z5092 u22 22) u36 36),Z1033,Z1033⟩,⟨(R u101 Z1892 101),(R Z6616 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2939 121),(R Z7566 u119 119),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4256 u22 22),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5545 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),Z6825,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,(R (R Z7815 u104 104) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u110 Z707 110),Z4648,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u21 Z1456 21),Z6046,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u121 Z2525 121),Z6988,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u65 Z859 65),(R Z4835 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),Z6366,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2712 37),Z7407,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,Z4910,Z933,Z933⟩,⟨Z1642,(R Z6461 u104 104),Z1642,Z1642⟩,⟨Z2804,Z7458,Z2804,Z2804⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z3992 u8 8) u22 22),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1137,(R Z5150 u36 36),Z1137,Z1137⟩,⟨(R u121 Z2102 121),(R Z6704 u119 119),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2975 121),(R Z7683 u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4380,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1364 27),(R Z5767 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u110 Z2379 110),Z6874,(R u110 Z2379 110),(R u110 Z2379 110)⟩,Z3202⟩,⟨⟨(R u71 Z759 71),(R Z4752 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1519,(R Z6094 u119 119),Z1519,Z1519⟩,⟨Z2589,Z7033,Z2589,Z2589⟩,Z3380⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3739,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z985,Z4991,Z985,Z985⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6514,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2868 56),Z7487,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z4060,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R Z1173 u7 7),Z5350,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z2219 u108 108),Z6730,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7724,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z634,Z4504,Z634,Z634⟩,⟨(R u91 Z1390 91),Z5879,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2421,(R Z6930 u119 119),Z2421,Z2421⟩,(R Z3262 u119 119)⟩,⟨⟨(R Z802 u8 8),(R (R Z4774 u8 8) u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1541,Z6278,Z1541,Z1541⟩,⟨Z2647,Z7334,Z2647,Z2647⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1018,Z5041,Z1018,Z1018⟩,⟨Z1854,Z6590,Z1854,Z1854⟩,⟨(R u57 Z2918 57),(R Z7542 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4156,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1238,(R Z5452 u22 22),Z1238,Z1238⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6791 u119 119),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z3118 57),(R Z7792 u119 119),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z679,(R Z4580 u36 36),Z679,Z679⟩,⟨(R u91 Z1423 91),Z6016,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2454 44),(R Z6957 u119 119),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3293⟩,⟨⟨Z823,(R (R Z4805 u8 8) u22 22),Z823,Z823⟩,⟨(R u27 Z1565 27),(R Z6320 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2687,(R Z7372 u104 104),Z2687,Z2687⟩,Z3545⟩⟩,⟨⟨⟨Z180,Z3866,Z180,Z180⟩,⟨Z1037,(R Z5097 u22 22),Z1037,Z1037⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R Z6620 u104 104),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R u121 Z2943 121),Z7639,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4276 u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5615 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 Z2356 110),Z6830,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R Z3181 u46 46),(R Z7844 u119 119),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z711,Z4676,Z711,Z711⟩,⟨Z1483,Z6058,Z1483,Z1483⟩,⟨Z2541,(R Z7001 u104 104),Z2541,Z2541⟩,Z3321⟩,⟨⟨Z883,(R Z4847 u8 8),Z883,Z883⟩,⟨Z1618,(R Z6372 u104 104),Z1618,Z1618⟩,⟨(R u101 Z2732 101),Z7423,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z4930,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,Z6474,Z1647,Z1647⟩,⟨(R u56 Z2811 56),(R Z7464 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z287,(R Z4008 u8 8),Z287,Z287⟩,⟨Z1141,Z5159,Z1141,Z1141⟩,⟨(R u44 (R u34 Z2119 34) 44),(R Z6712 u119 119),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 Z2979 121),(R Z7687 u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4428,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1377 27),(R Z5774 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,Z6878,Z2388,Z2388⟩,Z3211⟩,⟨⟨(R u71 Z765 71),(R Z4756 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R Z1526 u22 22),Z6100,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2593 u98 98),Z7295,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,Z5010,Z1001,Z1001⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z6525 u119 119),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u56 Z2872 56),Z7508,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u71 Z382 71),Z4080,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1201,(R Z5377 u36 36),Z1201,Z1201⟩,⟨(R u44 Z2224 44),Z6770,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3089,Z7729,Z3089,Z3089⟩⟩,⟨⟨(R Z642 u5 5),Z4524,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1394,Z5968,Z1394,Z1394⟩,⟨(R Z2432 u103 103),Z6935,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u56 Z3269 56)⟩,⟨⟨Z807,(R (R Z4784 u8 8) u22 22),Z807,Z807⟩,⟨Z1547,(R Z6286 u119 119),Z1547,Z1547⟩,⟨(R u56 Z2652 56),(R Z7341 u119 119),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3833,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z5076,Z1025,Z1025⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6596 u119 119),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),Z7557,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4204,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1248,(R (R Z5464 u22 22) u36 36),Z1248,Z1248⟩,⟨(R u37 Z2294 37),Z6801,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3137 121),(R Z7796 u119 119),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z699,Z4596,Z699,Z699⟩,⟨(R u91 Z1427 91),(R Z6024 u119 119),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2471,(R Z6974 u104 104),Z2471,Z2471⟩,Z3300⟩,⟨⟨Z827,(R (R Z4811 u8 8) u22 22),Z827,Z827⟩,⟨(R u91 Z1584 91),Z6338,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2694 u120 120),(R Z7376 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3564⟩⟩,⟨⟨⟨Z185,Z3875,Z185,Z185⟩,⟨Z1041,Z5112,Z1041,Z1041⟩,⟨(R u37 Z1959 37),(R Z6626 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2947 57),(R Z7652 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4308,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1329,(R Z5665 u36 36),Z1329,Z1329⟩,⟨(R u110 Z2365 110),(R Z6837 u119 119),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨(R u110 Z3187 110),(R Z7851 u119 119),(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨(R u110 (R u74 Z715 74) 110),Z4700,(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨(R Z1498 u85 85),(R Z6070 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u34 Z2557 34),Z7008,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3341⟩,⟨⟨(R Z908 u22 22),(R Z4857 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1623,Z6388,Z1623,Z1623⟩,⟨(R u56 Z2754 56),Z7430,(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z967 91),(R Z4959 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,(R Z6488 u119 119),Z1651,Z1651⟩,⟨(R u56 Z2860 56),Z7479,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4024 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1145 u85 85),Z5184,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2170,Z6719,Z2170,Z2170⟩,⟨Z2998,(R Z7703 u119 119),Z2998,Z2998⟩⟩,⟨⟨(R u74 Z605 74),Z4452,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1381 91),Z5793,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,Z6882,Z2401,Z2401⟩,Z3234⟩,⟨⟨Z777,(R Z4760 u8 8),Z777,Z777⟩,⟨Z1531,Z6238,Z1531,Z1531⟩,⟨Z2616,Z7304,Z2616,Z2616⟩,Z3458⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨Z1006,Z5021,Z1006,Z1006⟩,⟨(R (R Z1786 u33 33) u36 36),Z6529,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u56 Z2876 56),Z7517,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z390,Z4096,Z390,Z390⟩,⟨(R u56 Z1219 56),Z5409,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2230 44),(R Z6777 u119 119),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3101 u108 108),(R Z7771 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z665 u69 69),Z4544,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1398 27),Z5984,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2440 44),Z6942,(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u56 Z3275 56)⟩,⟨⟨Z811,(R (R Z4789 u8 8) u36 36),Z811,Z811⟩,⟨Z1551,Z6302,Z1551,Z1551⟩,⟨(R u56 Z2660 56),Z7349,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3841,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1029,Z5085,Z1029,Z1029⟩,⟨(R u37 Z1885 37),(R Z6612 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),(R Z7562 u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4228,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1252 u120 120),(R (R Z5468 u22 22) u36 36),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6818,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u121 Z3144 121),(R Z7811 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4628,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1446,Z6039,Z1446,Z1446⟩,⟨(R u57 Z2493 57),(R Z6980 u119 119),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3309⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4825 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1591 91),(R Z6344 u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2699 u120 120),(R Z7395 u119 119),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3572⟩⟩,⟨⟨⟨Z189,Z3881,Z189,Z189⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5128 u36 36),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u37 Z1970 37),(R Z6681 u119 119),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2951 57),(R Z7662 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4324 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u74 Z1345 74),Z5735,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u110 Z2371 110),Z6853,(R u110 Z2371 110),(R u110 Z2371 110)⟩,(R u110 Z3194 110)⟩,⟨⟨Z725,Z4728,Z725,Z725⟩,⟨Z1503,Z6084,Z1503,Z1503⟩,⟨Z2568,(R (R Z7014 u104 104) u119 119),Z2568,Z2568⟩,Z3355⟩,⟨⟨Z920,(R Z4876 u8 8),Z920,Z920⟩,⟨Z1630,(R Z6396 u119 119),Z1630,Z1630⟩,⟨Z2788,(R Z7436 u104 104),Z2788,Z2788⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32373 ok32373)
