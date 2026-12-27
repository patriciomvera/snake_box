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
private def s33788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 57349) (lf 57349)) (node (lf 125905692565667) (lf 7822230218754297856024) (lf 125905692565667) (lf 125905692565667)) (node (lf 96718788228421268288241712) (lf 98417297195044) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315742821) (lf 8191246169420499304480) (lf 7315742821) (lf 7315742821))) (node (node (lf 6198790635083801870468) (lf 138551552508028) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 9150593952646429409308) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906480269) (lf 127551335628880) (lf 15906480269) (lf 15906480269)) (node (lf 16712114357) (lf 9445624781828193304636) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 109964250529850) (lf 14429659287) (lf 14429659287)) (node (lf 1482805) (lf 9150593965840568942644) (lf 1482805) (lf 1482805)) (node (lf 16980385997) (lf 7305757404690416893960) (lf 16980385997) (lf 16980385997)) (lf 16980484285)) (node (node (lf 52231030448159) (lf 1026906486611935260) (lf 52231030448159) (lf 52231030448159)) (node (lf 1126003273486450842) (lf 806232303625043980) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7047258149) (lf 1152998479011381260) (lf 7047258149) (lf 7047258149)) (lf 3277083))) (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 8265105198911463276568) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695665) (lf 98418102501424) (lf 141300197695665) (lf 141300197695665)) (node (lf 17047568614) (lf 8191147092427720228900) (lf 17047568614) (lf 17047568614))) (node (node (lf 918828891648401540) (lf 1135014318682636312) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304812884109) (lf 900818892795314216) (lf 130304812884109) (lf 130304812884109)) (node (lf 1745107) (lf 1153057309863182440) (lf 1745107) (lf 1745107)) (node (lf 8658034793) (lf 8707863110767084290118) (lf 8658034793) (lf 8658034793))) (node (node (lf 101715631349897) (lf 123158725681248) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515699) (lf 9371954901322555981888) (lf 1515699) (lf 1515699)) (node (lf 69825364418639) (lf 8707863076682223829000) (lf 69825364418639) (lf 69825364418639)) (lf 70927023841345)) (node (node (lf 53328528793625) (lf 1026913083681701928) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187757) (lf 999897532962947084) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008066820260004) (lf 7305649328194964455450) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162411))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (node (lf 31339370061861) (lf 837764099160358940) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 103362079621180) (lf 1630279) (lf 1630279)) (node (lf 1657395038596497456) (lf 1062939679261327396) (lf 1657395038596497456) (lf 1657395038596497456))) (node (node (lf 11879456905) (lf 107213927809064) (lf 11879456905) (lf 11879456905)) (node (lf 1433767) (lf 837765199745728558) (lf 1433767) (lf 1433767)) (node (lf 9076798001593970114710) (lf 5903651732698609958920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114833147)) (node (node (lf 981886983952629915) (lf 1117015865977405536) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543157) (lf 140749501890679) (lf 4362543157) (lf 4362543157)) (node (lf 1008928926708973726) (lf 8191075021639542636556) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304359002305)) (node (node (lf 123708011454623) (lf 864790094165835828) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298010295745849426076) (lf 135800021450778) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8121032807) (lf 8560181047596826542106) (lf 8121032807) (lf 8121032807)) (lf 3424567))) (node (node (node (lf 1188963496369373188) (lf 107212585435160) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128104984289447) (lf 8264979100320919928860) (lf 128104984289447) (lf 128104984289447)) (node (lf 127556839325832) (lf 1153024867290767420) (lf 127556839325832) (lf 127556839325832)) (node (lf 1728691) (lf 8707755012281399296048) (lf 1728691) (lf 1728691))) (node (node (lf 12147990681) (lf 125357413204068) (lf 12147990681) (lf 12147990681)) (node (lf 106114751766673) (lf 123158725492832) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087579) (lf 8707583853505326350344) (lf 6376087579) (lf 6376087579)) (lf 14020102025498824900668)) (node (node (lf 10537361549) (lf 864774701003046936) (lf 10537361549) (lf 10537361549)) (node (lf 16711688377) (lf 891811141637423112) (lf 16711688377) (lf 16711688377)) (node (lf 15101321377) (lf 8707655913298387664908) (lf 15101321377) (lf 15101321377)) (lf 3547567)) (node (node (lf 319523) (lf 139651399680126) (lf 319523) (lf 319523)) (node (lf 12819325087) (lf 135800424103968) (lf 12819325087) (lf 12819325087)) (node (lf 1117020816129425608) (lf 8707601881097975398432) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260741)))) (node (node (node (node (lf 286727) (lf 3227993) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 7084387477402337886232) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421857) (lf 1044925280483172388) (lf 106115691421857) (lf 106115691421857)) (node (lf 139104127590605) (lf 999887084515360800) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 878294296514854936) (lf 1155085) (lf 1155085)) (node (lf 163834346455074) (lf 864785697058848798) (lf 163834346455074) (lf 163834346455074)) (node (lf 1504253957957607494) (lf 129750358917200) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 16443547861) (lf 1153024867290447932) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429708439) (lf 1144021520219095098) (lf 14429708439) (lf 14429708439)) (node (lf 11363716797751741530148) (lf 963880283903017018) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1135030266031145164) (lf 8707709954294892953608) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 115457138711704186634616894)) (node (node (lf 10805829783) (lf 1144000076923781148) (lf 10805829783) (lf 10805829783)) (node (lf 35738222026781) (lf 806241099718197260) (lf 35738222026781) (lf 35738222026781)) (node (lf 107598678076773038304280612) (lf 8707908114877520871436) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178785))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 11342766215) (lf 7084261378811794538524) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545776) (lf 1044933531652653104) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139653682086062) (lf 846766895268331556) (lf 139653682086062) (lf 139653682086062))) (node (node (lf 11745239175) (lf 109964250284060) (lf 11745239175) (lf 11745239175)) (node (lf 1062952877965025420) (lf 8412553059507934543912) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376054855) (lf 1153057310131617900) (lf 6376054855) (lf 6376054855)) (node (lf 141303956185273) (lf 1044957166320730192) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 50029725442067) (lf 138551888470140) (lf 50029725442067) (lf 50029725442067)) (node (lf 2023609) (lf 1008923977697722454) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664186958) (lf 5903651734897633214476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8658083937)) (node (node (lf 10625612834976808796184) (lf 102266125287482) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021037) (lf 1062926485121556492) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638257891) (lf 6936768489915630878746) (lf 15638257891) (lf 15638257891)) (lf 3309867))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (node (lf 57727112224777) (lf 1008900885000749084) (lf 57727112224777) (lf 57727112224777)) (node (lf 1468229559387742214) (lf 999902479355985980) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 2023669) (lf 8707908128071660404772) (lf 2023669) (lf 2023669))) (node (node (lf 97317584773261) (lf 963877533915988008) (lf 97317584773261) (lf 97317584773261)) (node (lf 3288719401) (lf 1116991675178090548) (lf 3288719401) (lf 3288719401)) (node (lf 8120967255) (lf 7305604282303086018568) (lf 8120967255) (lf 8120967255)) (lf 17114816747)) (node (node (lf 18143888236557) (lf 1117018065000661092) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543145) (lf 1112473779482869768) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 6493992581253686394892) (lf 1843297) (lf 1843297)) (lf 141304224751841)) (node (node (lf 106113677861009) (lf 109963646206010) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592303) (lf 1062934182441615386) (lf 4362592303) (lf 4362592303)) (node (lf 66527500738601) (lf 1062934181703188506) (lf 66527500738601) (lf 66527500738601)) (lf 3195197))) (node (node (node (lf 84122371432583) (lf 13087637648) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289445) (lf 9150449837458353291292) (lf 128104984289445) (lf 128104984289445)) (node (lf 876623) (lf 999907980940656710) (lf 876623) (lf 876623)) (node (lf 8121131109) (lf 1062946276331094064) (lf 8121131109) (lf 8121131109))) (node (node (lf 14295670941) (lf 109964250431534) (lf 14295670941) (lf 14295670941)) (node (lf 864788446912544912) (lf 1117015864433901664) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794259) (lf 738665111048454152) (lf 1794259) (lf 1794259)) (lf 16980599021)) (node (node (lf 1319069) (lf 1116976280136253464) (lf 1319069) (lf 1319069)) (node (lf 9150449853405299277976) (lf 135798813491208) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6913040483) (lf 8191201122429109239820) (lf 6913040483) (lf 6913040483)) (lf 3227913)) (node (node (lf 15235080355) (lf 1117015862554853472) (lf 15235080355) (lf 15235080355)) (node (lf 17114325151) (lf 1062937480237834272) (lf 17114325151) (lf 17114325151)) (node (lf 1117020815994978472) (lf 792721500716531744) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 963880281621315608) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744801) (lf 1062947929356861476) (lf 141300197744801) (lf 141300197744801)) (node (lf 1135037413930598572) (lf 8560289137286418513952) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 147336437276676) (lf 878307490654584856) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318390243469) (lf 1008916278297755678) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1044957171353976926) (lf 6107603027) (lf 6107603027)) (node (lf 1040503) (lf 8707908141265799938108) (lf 1040503) (lf 1040503))) (node (node (lf 31338296188937) (lf 1008913531800387648) (lf 31338296188937) (lf 31338296188937)) (node (lf 134702591025317) (lf 1008916280579457088) (lf 134702591025317) (lf 134702591025317)) (node (lf 1135026967093543068) (lf 8560181037701221892104) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 17249067231)) (node (node (lf 12819095707) (lf 1008893187614048286) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860061) (lf 891789696731340812) (lf 68723570860061) (lf 68723570860061)) (node (lf 134706081112293) (lf 6493974574551758274586) (lf 134706081112293) (lf 134706081112293)) (lf 3326241))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (node (lf 11745419399) (lf 774711505353768988) (lf 11745419399) (lf 11745419399)) (node (lf 9445602263833815416992) (lf 1062946277069520944) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8657936465) (lf 9445579732637779984420) (lf 8657936465) (lf 8657936465))) (node (node (lf 10604380294) (lf 1116999920441557020) (lf 10604380294) (lf 10604380294)) (node (lf 3288719399) (lf 1026930677478359080) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631495) (lf 6493884492663606050824) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531563521933496) (lf 1153049056546455632) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404368998033204142098) (lf 1117009268907638868) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564839) (lf 1035953272043389028) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 8559982881516640485388) (lf 140202833862871) (lf 140202833862871)) (lf 8658067553)) (node (node (lf 10625756967207516209176) (lf 117659288076374) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557073053) (lf 1153019920293822476) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108608413863) (lf 8560081968405024210970) (lf 128108608413863) (lf 128108608413863)) (lf 3457327))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 89464347790445215167578120) (lf 1135001674567352348) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1035945575462789314) (lf 1044938475629772860) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2007219) (lf 846773492338098224) (lf 2007219) (lf 2007219))) (node (node (lf 1269907) (lf 1135014319756378152) (lf 1269907) (lf 1269907)) (node (lf 97318524526761) (lf 109964049088576) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510256153) (lf 8707556831907562078216) (lf 6510256153) (lf 6510256153)) (lf 16846119099)) (node (node (lf 10805813403) (lf 1135033563021803622) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 1112477078017802248) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329681) (lf 8560027917512914272268) (lf 70925010329681) (lf 70925010329681)) (lf 1157564759124410592)) (node (node (lf 7084274890716363292816) (lf 1008911879311720512) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4228341791) (lf 792721498770374688) (lf 4228341791) (lf 4228341791)) (node (lf 128108608659625) (lf 8707908122574102265882) (lf 128108608659625) (lf 128108608659625)) (lf 3375425))) (node (node (node (lf 84122371432581) (lf 107215269789760) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716705222793) (lf 1035937875927810076) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794253) (lf 1153030368271532102) (lf 1794253) (lf 1794253)) (node (lf 8389566549) (lf 9445732861622180626480) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250788484) (lf 878307492533633076) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 434227) (lf 1144024268192858158) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 9445471630853560107016) (lf 16846151899) (lf 16846151899)) (lf 17249050869)) (node (node (lf 12684861581) (lf 783712106733486108) (lf 12684861581) (lf 12684861581)) (node (lf 8254890043) (lf 1062924286098300936) (lf 8254890043) (lf 8254890043)) (node (lf 15504007331) (lf 891789697402585100) (lf 15504007331) (lf 15504007331)) (lf 3178765)) (node (node (lf 55528894275619) (lf 1117018061578109028) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356162593) (lf 1153019921635999776) (lf 35738356162593) (lf 35738356162593)) (node (lf 876643) (lf 9445525687243228184608) (lf 876643) (lf 876643)) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1144024266716463128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557105825) (lf 1112492473865175088) (lf 106115557105825) (lf 106115557105825)) (node (lf 1135037413527748780) (lf 9445795903220870905888) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95118293049477) (lf 1008913529116033048) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 864785697729937448) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 1153043562411065438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2089207) (lf 1044943972181082182) (lf 2089207) (lf 2089207))) (node (node (lf 10268893321) (lf 1135014321366990912) (lf 10268893321) (lf 10268893321)) (node (lf 9002857885867424759972) (lf 8265096213702441074752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 1044909887320621064) (lf 69825498701911) (lf 69825498701911)) (lf 17114587327)) (node (node (lf 8191210140627843104918) (lf 837761899331797032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11658630518499585720348) (lf 76971183071244) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1099008067021611234) (lf 8560009910810986151962) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3375401))) (node (node (node (lf 1155205) (lf 3473779) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 7822176177757792567324) (lf 1384489) (lf 1384489)) (node (lf 21744091220) (lf 891816085010481203) (lf 21744091220) (lf 21744091220)) (node (lf 8657903665) (lf 8707755005684329529380) (lf 8657903665) (lf 8657903665))) (node (node (lf 9731940489) (lf 963877533244899358) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 9150593959243499175976) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951430) (lf 8190984947447971807240) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 9445795937305731367006) (lf 8389615675) (lf 8389615675))) (node (node (lf 102815008792731) (lf 1035945575126450262) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 9298276029010826690656) (lf 2023591) (lf 2023591)) (node (lf 122610245099679) (lf 6493974566855176880140) (lf 122610245099679) (lf 122610245099679)) (lf 70926620958785)) (node (node (lf 88521357598865) (lf 138550009004156) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100905971885) (lf 806234503587856410) (lf 139100905971885) (lf 139100905971885)) (node (lf 1908841) (lf 8560136011600552755226) (lf 1908841) (lf 1908841)) (lf 3473717))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 900818891990007836) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 1062952874139287612) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056419) (lf 9445579739234849751088) (lf 2056419) (lf 2056419))) (node (node (lf 10537345171) (lf 107214867365946) (lf 10537345171) (lf 10537345171)) (node (lf 97318524493969) (lf 1135012670757371968) (lf 97318524493969) (lf 97318524493969)) (node (lf 1549304248956272664) (lf 7305631303900850290696) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 14020102025499227619436)) (node (node (lf 10537361549) (lf 1144052856904466556) (lf 10537361549) (lf 10537361549)) (node (lf 12416622745) (lf 806241099449761800) (lf 12416622745) (lf 12416622745)) (node (lf 6510223393) (lf 7305703363693911605260) (lf 6510223393) (lf 6510223393)) (lf 1157563659344150720)) (node (node (lf 8265006124671490523280) (lf 117661167124566) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575599) (lf 846775146974248992) (lf 12953575599) (lf 12953575599)) (node (lf 136904835899593) (lf 7305649331493499338784) (lf 136904835899593) (lf 136904835899593)) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 123158389719136) (lf 92919001391241) (lf 92919001391241)) (node (lf 6789194545579406164104) (lf 8412670146501176623132) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925339) (lf 122053777408080) (lf 1925339) (lf 1925339)) (node (lf 7852433461) (lf 891816085681651772) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838659603) (lf 1116999922052169780) (lf 5838659603) (lf 5838659603)) (node (lf 1482931) (lf 1026930678283665460) (lf 1482931) (lf 1482931)) (node (lf 14698586269) (lf 8191147077034557440008) (lf 14698586269) (lf 14698586269)) (lf 17249050813)) (node (node (lf 1302559) (lf 109961632940060) (lf 1302559) (lf 1302559)) (node (lf 138001394393243) (lf 1153019920025387016) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315693667) (lf 9445624755439914237964) (lf 7315693667) (lf 7315693667)) (lf 3293453)) (node (node (lf 10773348927598900822020) (lf 900805697581842456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 70922862567473) (lf 846775147242684452) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846266603) (lf 8560136014899087638560) (lf 16846266603) (lf 16846266603)) (lf 3342667))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 7896017195049270280216) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241696) (lf 90167940087844) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389501029) (lf 8560181050895361425440) (lf 8389501029) (lf 8389501029))) (node (node (lf 7379382255801213173892) (lf 139651064135806) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 9150611967044938924060) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465223) (lf 135805256138832) (lf 5436465223) (lf 5436465223)) (node (lf 16980549861) (lf 999902477678149692) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546515) (lf 1008913531397734458) (lf 10671546515) (lf 10671546515)) (node (lf 33538930286629) (lf 900825491073138746) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980385949) (lf 846751502105542664) (lf 16980385949) (lf 16980385949)) (lf 9445872513900345131196)) (node (node (lf 10551960982613844549654) (lf 1035913685866692636) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1126004372998078618) (lf 1112477078286237708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 8560289126291302236172) (lf 7852630117) (lf 7852630117)) (lf 3293467))) (node (node (node (lf 873787397950718084) (lf 3457383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912598055) (lf 9150548914451132366872) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695649) (lf 96765009854512) (lf 141300197695649) (lf 141300197695649)) (node (lf 15705358510) (lf 8560081973902582349860) (lf 15705358510) (lf 15705358510))) (node (node (lf 918828892453732493) (lf 1144021517937393688) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 846773498580074636) (lf 9297969753449839362088) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 2007253) (lf 1153051255569743923) (lf 2007253) (lf 2007253)) (node (lf 113643749955258445950943288) (lf 8707908146763358076998) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828750302635278472) (lf 125357748936804) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564857) (lf 9298276011418640646208) (lf 1564857) (lf 1564857)) (node (lf 52232641437727) (lf 8707908112678497615880) (lf 52232641437727) (lf 52232641437727)) (lf 8658083961)) (node (node (lf 53330676293663) (lf 1035920282936459304) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472891) (lf 1112511163147206668) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008067021611172) (lf 738675006653104154) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3195179))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 864785696924631068) (lf 26940786647049) (lf 26940786647049)) (node (lf 1468229559387799623) (lf 135802303152188) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1007733) (lf 1153011673150914596) (lf 1007733) (lf 1007733))) (node (node (lf 11879587985) (lf 878300894658461736) (lf 11879587985) (lf 11879587985)) (node (lf 1564847) (lf 864786797510000686) (lf 1564847) (lf 1564847)) (node (lf 6510272597) (lf 6051225685288554807304) (lf 6510272597) (lf 6510272597)) (lf 16980599019)) (node (node (lf 981886983818403986) (lf 1135030264486920288) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639465) (lf 806221308240166920) (lf 3825639465) (lf 3825639465)) (node (lf 1144037465621479582) (lf 8560009903114404757516) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304358969569)) (node (node (lf 106113677893785) (lf 1008905282241953844) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808193998979228) (lf 1044919783932100634) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7047274537) (lf 8707755000186771390490) (lf 7047274537) (lf 7047274537)) (lf 3522871))) (node (node (node (lf 1188972292462395396) (lf 107212853870620) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128104447402121) (lf 900825489059872796) (lf 128104447402121) (lf 128104447402121)) (node (lf 127556839325832) (lf 1153057306910392380) (lf 127556839325832) (lf 127556839325832)) (node (lf 9224480056518695862450) (lf 9445624775231123537968) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295474329) (lf 136352529481848) (lf 14295474329) (lf 14295474329)) (node (lf 106114751733905) (lf 125357748748388) (lf 106114751733905) (lf 106114751733905)) (node (lf 6107586587) (lf 9445453616455050592264) (lf 6107586587) (lf 6107586587)) (lf 141304224768237)) (node (node (lf 12684861595) (lf 109961364504600) (lf 12684861595) (lf 12684861595)) (node (lf 12416524441) (lf 74772159815688) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490593) (lf 9445525676248111906828) (lf 141302345490593) (lf 141302345490593)) (lf 3383707)) (node (node (lf 811043) (lf 1008923973939626070) (lf 811043) (lf 811043)) (node (lf 17114325179) (lf 999897534305124384) (lf 17114325179) (lf 17114325179)) (node (lf 1117020816129425576) (lf 9445471644047699640352) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293509)))) (node (node (node (node (lf 286739) (lf 3277145) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 900822190256504856) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744829) (lf 1044933530847346724) (lf 141300197744829) (lf 141300197744829)) (node (lf 139104127590573) (lf 1044923081460154400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 147336437276676) (lf 107213927677976) (lf 147336437276676) (lf 147336437276676)) (node (lf 163834346553390) (lf 900818892124225566) (lf 163834346553390) (lf 163834346553390)) (node (lf 6510223439) (lf 135805524607056) (lf 6510223439) (lf 6510223439)) (node (lf 16443547829) (lf 8560289152679581302844) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 109964250579008) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 1008916280176803898) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008926177527169180) (lf 9445579717244617195528) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 14093889002893308837950)) (node (node (lf 12819112095) (lf 94568604368926) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311931) (lf 1112485874379390988) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307766132963) (lf 9445777877827245113356) (lf 130307766132963) (lf 130307766132963)) (lf 3211553))) (node (node (node (lf 73733) (lf 3375473) (lf 73733) (lf 73733)) (node (lf 15503532199) (lf 7895918118056491204636) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545760) (lf 1112516663121346608) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8657936489) (lf 8191201135623248773156) (lf 8657936489) (lf 8657936489))) (node (node (lf 11745353873) (lf 954870333855924252) (lf 11745353873) (lf 11745353873)) (node (lf 1062952877763625100) (lf 900825489865179176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376054807) (lf 5682227753418909384712) (lf 6376054807) (lf 6376054807)) (node (lf 1153058410315284712) (lf 1062971565098647632) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 50031738724379) (lf 139651400097918) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564851) (lf 1117010368754810966) (lf 1564851) (lf 1564851)) (node (lf 105784551419033653416149022) (lf 6493947545257412608012) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8658083905)) (node (node (lf 10625756950164884652056) (lf 105564660170816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138605) (lf 1062947927746248716) (lf 106115557138605) (lf 106115557138605)) (node (lf 128108608643271) (lf 7305703371390492999706) (lf 128108608643271) (lf 128108608643271)) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061833) (lf 1026915283510263836) (lf 31339370061833) (lf 31339370061833)) (node (lf 127008023060679) (lf 1112511166368432188) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056437) (lf 9445777891021384646692) (lf 2056437) (lf 2056437))) (node (node (lf 792721505079361672) (lf 1026927928699289640) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4362477615) (lf 864793394579767354) (lf 4362477615) (lf 4362477615)) (node (lf 6510272537) (lf 693629114774667272) (lf 6510272537) (lf 6510272537)) (lf 17114816731)) (node (node (lf 33537319477275) (lf 1135032463510175844) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543129) (lf 720650710592782344) (lf 4362543129) (lf 4362543129)) (node (lf 6510338129) (lf 7305649320498383061004) (lf 6510338129) (lf 6510338129)) (lf 141304224751809)) (node (node (lf 123705863905425) (lf 1008908580776837178) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362592287) (lf 1112518860668239898) (lf 4362592287) (lf 4362592287)) (node (lf 8121032745) (lf 1153006175592775706) (lf 8121032745) (lf 8121032745)) (lf 3277117))) (node (node (node (lf 110510650499207) (lf 107214061830190) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168319113) (lf 9298023790048298139676) (lf 101716168319113) (lf 101716168319113)) (node (lf 876635) (lf 1044943977214443590) (lf 876635) (lf 876635)) (node (lf 8121131093) (lf 1153018270220681264) (lf 8121131093) (lf 8121131093))) (node (node (lf 810733705035399300) (lf 1116999921649516590) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 864788446912512144) (lf 1144037462198173792) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 2056411) (lf 8191093033839028895752) (lf 2056411) (lf 2056411)) (lf 139105067180221)) (node (node (lf 103914654638221) (lf 711654512695427100) (lf 103914654638221) (lf 103914654638221)) (node (lf 1531963) (lf 999897532694511624) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 8560136003903971360780) (lf 7181475939) (lf 7181475939)) (lf 3260681)) (node (node (lf 1017911383462019235) (lf 1135030261064368224) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1581121) (lf 1062947929088426016) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 8191147090228696973344) (lf 1925227) (lf 1925227)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855906) (lf 1008916277895102488) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171377) (lf 1153019921904435236) (lf 106115557171377) (lf 106115557171377)) (node (lf 1067481769849749676) (lf 8707863089876363362336) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86321394720901) (lf 109964250251288) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577765) (lf 1144024267119116318) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 1112516666208354398) (lf 14430150867) (lf 14430150867)) (node (lf 974951) (lf 9445777904215524180028) (lf 974951) (lf 974951))) (node (node (lf 2214797321) (lf 1026927930309902400) (lf 2214797321) (lf 2214797321)) (node (lf 12685058213) (lf 1026930679088971840) (lf 12685058213) (lf 12685058213)) (node (lf 1135030265628426396) (lf 8707754990291166740488) (lf 1135030265628426396) (lf 1135030265628426396)) (lf 17249067199)) (node (node (lf 14966579355) (lf 1144001176435408926) (lf 14966579355) (lf 14966579355)) (node (lf 35738221977629) (lf 891811141905858572) (lf 35738221977629) (lf 35738221977629)) (node (lf 130307766132901) (lf 6936696432321592819738) (lf 130307766132901) (lf 130307766132901)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 6862945485923151052828) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 1112518862144634928) (lf 1630403) (lf 1630403)) (node (lf 8657936433) (lf 891802891542118436) (lf 8657936433) (lf 8657936433))) (node (node (lf 11678122118) (lf 878300893987373086) (lf 11678122118) (lf 11678122118)) (node (lf 4228259887) (lf 1035937876733116456) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631447) (lf 6936606350433440595976) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153058410315186360) (lf 1153051255569743952) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10404369013426501156891) (lf 1135023667417153620) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564823) (lf 1117018065336205412) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 8707556834106585333772) (lf 123710025162911) (lf 123710025162911)) (lf 8658067521)) (node (node (lf 88521357631633) (lf 123156846215264) (lf 88521357631633) (lf 88521357631633)) (node (lf 139101174472877) (lf 1153057303689166860) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007367) (lf 8707655920994969059354) (lf 15504007367) (lf 15504007367)) (lf 3309873))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 89464347826474012186542088) (lf 1144008873822109724) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 963880284776317062) (lf 1112516663926652988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056439) (lf 8191201142220318539824) (lf 2056439) (lf 2056439))) (node (node (lf 1728659) (lf 1144021519011135528) (lf 1728659) (lf 1728659)) (node (lf 106114751783085) (lf 963875884916981824) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120868889) (lf 9445426594857286320136) (lf 8120868889) (lf 8120868889)) (lf 9372081034554964132026)) (node (node (lf 88521223397517) (lf 1144040762276560998) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639513) (lf 806234502379896840) (lf 8120639513) (lf 8120639513)) (node (lf 53332689952801) (lf 8707601870102859120652) (lf 53332689952801) (lf 53332689952801)) (lf 1157564759124410560)) (node (node (lf 8264866511433774596240) (lf 1026926277821235264) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8523341871) (lf 806241101060374560) (lf 8523341871) (lf 8523341871)) (node (lf 136904835915977) (lf 9445777885523826507802) (lf 136904835915977) (lf 136904835915977)) (lf 3408193))) (node (node (node (lf 110510650499205) (lf 13423370384) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521225897) (lf 1117002669220626460) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925325) (lf 1153057307581481030) (lf 1925325) (lf 1925325)) (node (lf 8389566517) (lf 8707908134668730171440) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087519223940) (lf 109964250480692) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 483379) (lf 8264979113515059462196) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 6936768480020026228744) (lf 14967070875) (lf 14967070875)) (lf 141304224719037)) (node (node (lf 1286285) (lf 810733704497758236) (lf 1286285) (lf 1286285)) (node (lf 4228341787) (lf 1062947927477813256) (lf 4228341787) (lf 4228341787)) (node (lf 8634112179769926238370) (lf 8191246158425383026700) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195149)) (node (node (lf 55528894308389) (lf 5829873772398985314328) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222010401) (lf 1153057305031344160) (lf 35738222010401) (lf 35738222010401)) (node (lf 1007723) (lf 7305757417884556427296) (lf 1007723) (lf 1007723)) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 7896161310237346398232) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728433) (lf 891811144321777712) (lf 141300197728433) (lf 141300197728433)) (node (lf 15772475567) (lf 6936768495413189017636) (lf 15772475567) (lf 15772475567))) (node (node (lf 112711552966797) (lf 1026927927625547800) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 1116987276863143976) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1062977067421630568) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 1062958370958999622) (lf 2023655) (lf 2023655))) (node (node (lf 10805780617) (lf 1144021520621748288) (lf 10805780617) (lf 10805780617)) (node (lf 466983) (lf 8265105220901695832128) (lf 466983) (lf 466983)) (node (lf 53332690001951) (lf 1062924286098538504) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099733975230)) (node (node (lf 1318945) (lf 864783497096069160) (lf 1318945) (lf 1318945)) (node (lf 11658900736126696767516) (lf 98415686582284) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 9003074085041039229092) (lf 8707583863400931000346) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408169))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 8486258964412544385052) (lf 26940786663461) (lf 26940786663461)) (node (lf 21743960068) (lf 891816092325429308) (lf 21743960068) (lf 21743960068)) (node (lf 7047094321) (lf 9445624768634053771300) (lf 7047094321) (lf 7047094321))) (node (node (lf 10805715085) (lf 1008913529518686238) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 8486529186987256873000) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 8559919828922833928200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523833451) (lf 9445795942803289505896) (lf 8523833451) (lf 8523833451))) (node (node (lf 102815008776339) (lf 1117010368419266646) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023575) (lf 9372063005305799114848) (lf 2023575) (lf 2023575)) (node (lf 140202699612319) (lf 6936696424625011425292) (lf 140202699612319) (lf 140202699612319)) (lf 8657838145)) (node (node (lf 106113677910169) (lf 139649520631934) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084401006900703232156) (lf 806241100657721370) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7047274597) (lf 8707709964190497603610) (lf 7047274597) (lf 7047274597)) (lf 3522869))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 8264952078723155656732) (lf 92919941079177) (lf 92919941079177)) (node (lf 15570903238) (lf 1112518862949941308) (lf 15570903238) (lf 15570903238)) (node (lf 2056403) (lf 891809488611885104) (lf 2056403) (lf 2056403))) (node (node (lf 12147957907) (lf 107215270019136) (lf 12147957907) (lf 12147957907)) (node (lf 106114751783057) (lf 1144019870012129344) (lf 106114751783057) (lf 106114751783057)) (node (lf 1794139) (lf 720650712538939400) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419772)) (node (node (lf 12684861595) (lf 756688309945958424) (lf 12684861595) (lf 12684861595)) (node (lf 16711622837) (lf 792708309194244104) (lf 16711622837) (lf 16711622837)) (node (lf 8657838113) (lf 792710505600253964) (lf 8657838113) (lf 8657838113)) (lf 3162371)) (node (node (lf 1335331) (lf 123158725263456) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 891811143248035872) (lf 12953575583) (lf 12953575583)) (node (lf 136904835899561) (lf 738678305187987488) (lf 136904835899561) (lf 136904835899561)) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 125357412974692) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118009301034123428) (lf 9150539909450900865052) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128657491853506) (lf 135804584968272) (lf 128657491853506) (lf 128657491853506)) (node (lf 16980582645) (lf 8191246184813662093372) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893331) (lf 1135014320561684532) (lf 10268893331) (lf 10268893331)) (node (lf 1532083) (lf 1144024268595511348) (lf 1532083) (lf 1532083)) (node (lf 16980336797) (lf 8560081958509419560968) (lf 16980336797) (lf 16980336797)) (lf 16980549869)) (node (node (lf 18144022454295) (lf 954848892573876252) (lf 18144022454295) (lf 18144022454295)) (node (lf 855787295844221082) (lf 1153057303420731400) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6778806309) (lf 999876089399083020) (lf 6778806309) (lf 6778806309)) (lf 3326221)) (node (node (lf 95119098552483) (lf 6641539518842936737816) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567457) (lf 891811143516471332) (lf 70922862567457) (lf 70922862567457)) (node (lf 1925347) (lf 8707709967489032486944) (lf 1925347) (lf 1925347)) (lf 3539279))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 8264952076524132401176) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268019740704) (lf 135800692539428) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1639378441399517284) (lf 8707755003485306273824) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7379454313395251101828) (lf 878287699444989976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7181033507) (lf 9150620974244193681436) (lf 7181033507) (lf 7181033507)) (node (lf 6376005711) (lf 129749620490291) (lf 6376005711) (lf 6376005711)) (node (lf 16980549845) (lf 1044938474622943292) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642899) (lf 1035935129162006586) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 8265006138411358617658) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16980287645) (lf 8191201120230085984264) (lf 16980287645) (lf 16980287645)) (lf 2089087)) (node (node (lf 10805829787) (lf 1116978479159509020) (lf 10805829787) (lf 10805829787)) (node (lf 1548349) (lf 806234502648332300) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 8707863078881247084556) (lf 7315693605) (lf 7315693605)) (lf 3326235))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 9150593950447406153752) (lf 11342766243) (lf 11342766243)) (node (lf 141300197630113) (lf 135801497845808) (lf 141300197630113) (lf 141300197630113)) (node (lf 17047568558) (lf 8707655926492527198244) (lf 17047568558) (lf 17047568558))) (node (node (lf 918828892453707908) (lf 107213927710748) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062952877965025444) (lf 7084387486198430908456) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1761367) (lf 1153051258992459884) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 9445777909713082318918) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 126457260564582) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 9372062987713613070400) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 9445777875628221857800) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808609)) (node (node (lf 35736342732825) (lf 95669055520814) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399665325) (lf 1044933529236733964) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 8560027925209495666714) (lf 1892455) (lf 1892455)) (lf 3244331))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 109962706780188) (lf 57727649128485) (lf 57727649128485)) (node (lf 1468220762757849094) (lf 999902477677985843) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 958563) (lf 8560289139485441769508) (lf 958563) (lf 958563))) (node (node (lf 88520417976457) (lf 878307491728326696) (lf 88520417976457) (lf 88520417976457)) (node (lf 1450033) (lf 1135002775152721966) (lf 1450033) (lf 1450033)) (node (lf 8120885333) (lf 6493947543058389352456) (lf 8120885333) (lf 8120885333)) (lf 16980599003)) (node (node (lf 981886983952621714) (lf 1144037463741677664) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639449) (lf 1112466082901360648) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621446814) (lf 8707583855704349605900) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304358969537)) (node (node (lf 106113677893777) (lf 1116991673299042356) (lf 106113677893777) (lf 106113677893777)) (node (lf 1564735) (lf 1112516661644951578) (lf 1564735) (lf 1564735)) (node (lf 8121032805) (lf 999883785980477466) (lf 8121032805) (lf 8121032805)) (lf 3359035))) (node (node (node (lf 1188972293469052934) (lf 107212988088350) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 101716705222821) (lf 8265006121918684200988) (lf 101716705222821) (lf 101716705222821)) (node (lf 15570903176) (lf 108863664291910) (lf 15570903176) (lf 15570903176)) (node (lf 2007157) (lf 999895880608383024) (lf 2007157) (lf 2007157))) (node (node (lf 12147957893) (lf 138551552737404) (lf 12147957893) (lf 12147957893)) (node (lf 864788446912544936) (lf 136352865026168) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8255135771) (lf 6493992579054663139336) (lf 8255135771) (lf 8255135771)) (lf 17249050875)) (node (node (lf 10805813389) (lf 1008889889079164952) (lf 10805813389) (lf 10805813389)) (node (lf 16711622825) (lf 98415418146824) (lf 16711622825) (lf 16711622825)) (node (lf 17248821409) (lf 7305757406889440149516) (lf 17248821409) (lf 17248821409)) (lf 3178761)) (node (node (lf 11208532131) (lf 1144031962760986710) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 1044933530578911264) (lf 12819226783) (lf 12819226783)) (node (lf 1049465172316979368) (lf 6936768493214165762080) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342661)))) (node (node (node (node (lf 1161947396767268868) (lf 3162463) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 125906229502117) (lf 8265006119719660945432) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691323553) (lf 1044925281490239524) (lf 106115691323553) (lf 106115691323553)) (node (lf 139104127393965) (lf 1062937480238071840) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 17985282052) (lf 878297595049787416) (lf 17985282052) (lf 17985282052)) (node (lf 163834346553378) (lf 9150449838557864919070) (lf 163834346553378) (lf 163834346553378)) (node (lf 184724396580942) (lf 140749501890640) (lf 184724396580942) (lf 184724396580942)) (node (lf 16443416757) (lf 8707863105269526151228) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143619768329) (lf 954870336271843392) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685090997) (lf 1026930678686318650) (lf 12685090997) (lf 12685090997)) (node (lf 1135030266031145116) (lf 891787498379329544) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 17249067259)) (node (node (lf 14966595743) (lf 810734804009386014) (lf 14966595743) (lf 14966595743)) (node (lf 33539064504349) (lf 846775145632071692) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108474425509) (lf 9445795892225754628108) (lf 128108474425509) (lf 128108474425509)) (lf 3244321))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 11745419427) (lf 9150296715071022415900) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595480224) (lf 1062946276330856496) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7315726417) (lf 8560136017098110894116) (lf 7315726417) (lf 7315726417))) (node (node (lf 11745353863) (lf 963877533110681628) (lf 11745353863) (lf 11745353863)) (node (lf 8707709976289488437388) (lf 963880282695057448) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641470535) (lf 5903588682303826657288) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812360888) (lf 1153043558988234832) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738740763) (lf 963886881576763476) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466535) (lf 1117015866312949856) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664121374) (lf 7305604284502109274124) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8658067577)) (node (node (lf 10625756967207516225564) (lf 13423181968) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138589) (lf 1062926485860220940) (lf 106115557138589) (lf 106115557138589)) (node (lf 15638257863) (lf 792718202181648410) (lf 15638257863) (lf 15638257863)) (lf 3359023))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 1035922482765021212) (lf 57727649128457) (lf 57727649128457)) (node (lf 118210990497927) (lf 1044938474622779443) (lf 118210990497927) (lf 118210990497927)) (node (lf 2007267) (lf 9445795905419894161444) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 1035935127954047016) (lf 1204243) (lf 1204243)) (node (lf 4362477609) (lf 1008908582655885370) (lf 4362477609) (lf 4362477609)) (node (lf 8120885273) (lf 8191047997842755108872) (lf 8120885273) (lf 8120885273)) (lf 17114816699)) (node (node (lf 33537051025421) (lf 1144039662764933220) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120705081) (lf 806232303356608520) (lf 8120705081) (lf 8120705081)) (node (lf 8657838175) (lf 738667310071709708) (lf 8657838175) (lf 8657838175)) (lf 141304224555201)) (node (node (lf 123708011454617) (lf 1026922979286351930) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523358271) (lf 806234503990509600) (lf 8523358271) (lf 8523358271)) (node (lf 136904835916005) (lf 8560289133987883630618) (lf 136904835916005) (lf 136904835916005)) (lf 3309885))) (node (node (node (lf 92919001325703) (lf 107214464483380) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160357) (lf 1008916278163537948) (lf 128105521160357) (lf 128105521160357)) (node (lf 181426532859982) (lf 1062958375723958342) (lf 181426532859982) (lf 181426532859982)) (node (lf 8121131061) (lf 8560289146082511536176) (lf 8121131061) (lf 8121131061))) (node (node (lf 954848893111255172) (lf 1135014320159031342) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 864788446778294416) (lf 1008916279371497518) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1794203) (lf 8560027915313891016712) (lf 1794203) (lf 1794203)) (lf 16980598973)) (node (node (lf 10805813389) (lf 756690508969213980) (lf 10805813389) (lf 10805813389)) (node (lf 4228358203) (lf 1044933528968298504) (lf 4228358203) (lf 4228358203)) (node (lf 15504023779) (lf 8707709956493916209164) (lf 15504023779) (lf 15504023779)) (lf 3293449)) (node (node (lf 1351717) (lf 1144037460319125600) (lf 1351717) (lf 1351717)) (node (lf 35738356260897) (lf 1062937480976498720) (lf 35738356260897) (lf 35738356260897)) (node (lf 8255283307) (lf 8560081971703559094304) (lf 8255283307) (lf 8255283307)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 1026930676404617240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171361) (lf 846775148047990832) (lf 106115557171361) (lf 106115557171361)) (node (lf 1135037413930401964) (lf 8707908125872637149216) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 95117487743109) (lf 954870333587488792) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511117) (lf 783720904437121064) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 1062971569863491678) (lf 14698602707) (lf 14698602707)) (node (lf 974935) (lf 9445795918614033694780) (lf 974935) (lf 974935))) (node (node (lf 3825410057) (lf 1035935129564659776) (lf 3825410057) (lf 3825410057)) (node (lf 16443220149) (lf 1117002671636545600) (lf 16443220149) (lf 16443220149)) (node (lf 1826911) (lf 9445624753240890982408) (lf 1826911) (lf 1826911)) (lf 141304358756543)) (node (node (lf 14966579351) (lf 94569275457576) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311925) (lf 891789700019830796) (lf 68723839311925) (lf 68723839311925)) (node (lf 134705812644005) (lf 7305631313796454940698) (lf 134705812644005) (lf 134705812644005)) (lf 3227941))) (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (node (lf 15503515783) (lf 7084306414808068325404) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 1153019922709741616) (lf 1728707) (lf 1728707)) (node (lf 7315529777) (lf 8191246171619522560036) (lf 7315529777) (lf 7315529777))) (node (node (lf 11678236816) (lf 878307491057238046) (lf 11678236816) (lf 11678236816)) (node (lf 1360121175547961382) (lf 1117002670025932840) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 118211661586583) (lf 7305541231908302716936) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 8707908159957497610334) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426366930962) (lf 1008923977362178134) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 2023615) (lf 1117019164847833190) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 9445426597056309575692) (lf 140202833862815) (lf 140202833862815)) (lf 8658034785)) (node (node (lf 106113677910173) (lf 125355869470820) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472861) (lf 806232304564568090) (lf 139101174472861) (lf 139101174472861)) (node (lf 15503777959) (lf 9445525683944693301274) (lf 15503777959) (lf 15503777959)) (lf 3375413))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582280) (lf 9150368772665060474908) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035937878814244998) (lf 1062952873400696883) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023651) (lf 8560136023695180660784) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 107214062059566) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 1008911881190768704) (lf 97318524526737) (lf 97318524526737)) (node (lf 8120967193) (lf 6051252706886319079432) (lf 8120967193) (lf 8120967193)) (lf 2072701)) (node (node (lf 103914654638235) (lf 1135043458626453624) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 1112479277041090568) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329633) (lf 9445471633052583362572) (lf 70925010329633) (lf 70925010329633)) (lf 1157564759124213952)) (node (node (lf 8265006124671624773784) (lf 1135012668878323776) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341855) (lf 792721503333777440) (lf 8523341855) (lf 8523341855)) (node (lf 136904835915945) (lf 9445795899922336022554) (lf 136904835915945) (lf 136904835915945)) (lf 3440961))) (node (node (node (lf 92919001325701) (lf 116561319952468) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289417) (lf 1144024266984898588) (lf 128104984289417) (lf 128104984289417)) (node (lf 1794243) (lf 122052099571763) (lf 1794243) (lf 1794243)) (node (lf 7852564565) (lf 9445777897618454413360) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087519273092) (lf 963877534721294388) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 417827) (lf 8265006135112823734324) (lf 417827) (lf 417827)) (node (lf 16846119067) (lf 7305703361494888349704) (lf 16846119067) (lf 16846119067)) (lf 17249050861)) (node (node (lf 1548445) (lf 837755302262030364) (lf 1548445) (lf 1548445)) (node (lf 8254873627) (lf 1062924286836965384) (lf 8254873627) (lf 8254873627)) (node (lf 1876069) (lf 8560181039900245147660) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 10773132748219717271556) (lf 6862891440528599253016) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 70922862567481) (lf 806241101328810020) (lf 70922862567481) (lf 70922862567481)) (node (lf 1941739) (lf 846764696245076000) (lf 1941739) (lf 1941739)) (lf 3260747)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8265096191712208519192) (lf 1368103) (lf 1368103)) (node (lf 141300197728417) (lf 1112497971423395888) (lf 141300197728417) (lf 141300197728417)) (node (lf 17114685615) (lf 7305703376888051138596) (lf 17114685615) (lf 17114685615))) (node (node (lf 774704907479523460) (lf 1035935126880305176) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130304812884133) (lf 1135001675372658728) (lf 130304812884133) (lf 130304812884133)) (node (lf 696403) (lf 1112518865902731368) (lf 696403) (lf 696403)) (node (lf 2023639) (lf 1153030364848586822) (lf 2023639) (lf 2023639))) (node (node (lf 12416458905) (lf 116561655914580) (lf 12416458905) (lf 12416458905)) (node (lf 516135) (lf 9150593972437638709312) (lf 516135) (lf 516135)) (node (lf 53332689936415) (lf 1152996279988125704) (lf 53332689936415) (lf 53332689936415)) (lf 2105473)) (node (node (lf 53328528793629) (lf 109962438246440) (lf 53328528793629) (lf 53328528793629)) (node (lf 11658900736126696718364) (lf 76973800554508) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1062977070778040484) (lf 9445453626350655242266) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3424553))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 9150341751067296202780) (lf 22542605918217) (lf 22542605918217)) (node (lf 21744091140) (lf 103359462211635) (lf 21744091140) (lf 21744091140)) (node (lf 8657707057) (lf 999889283538616356) (lf 8657707057) (lf 8657707057))) (node (node (lf 11879456909) (lf 1116999920575774750) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 9150611973642008690728) (lf 12819243183) (lf 12819243183)) (node (lf 1108003719927611542) (lf 8707493781512778776584) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8523833435)) (node (node (lf 837756402579759250) (lf 1135024766928781398) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361316282518) (lf 9150621013826612281444) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 7305631306099873546252) (lf 140202699579551) (lf 140202699579551)) (lf 141304359002361)) (node (node (lf 106113677910161) (lf 109962840899630) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401697964) (lf 891811142845382682) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66527500755045) (lf 9445579727140221845530) (lf 66527500755045) (lf 66527500755045)) (lf 3359031))) (node (node (node (lf 22541666164743) (lf 3441023) (lf 22541666164743) (lf 22541666164743)) (node (lf 128104447402149) (lf 7084387479601361141788) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490503816) (lf 1153024867290284083) (lf 13490503816) (lf 13490503816)) (node (lf 2056371) (lf 8191246178216592326704) (lf 2056371) (lf 2056371))) (node (node (lf 12147990675) (lf 13423370412) (lf 12147990675) (lf 12147990675)) (node (lf 106114751766697) (lf 116561655726164) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376087635) (lf 8191075019440519381000) (lf 6376087635) (lf 6376087635)) (lf 14020102025499227619388)) (node (node (lf 1286299) (lf 94568201715736) (lf 1286299) (lf 1286299)) (node (lf 12953526441) (lf 1112485874110955528) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 8191147079233580695564) (lf 70925010214945) (lf 70925010214945)) (lf 3252619)) (node (node (lf 303139) (lf 126457260146790) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 1112497970349654048) (lf 17114341567) (lf 17114341567)) (node (lf 128108474212521) (lf 8191093047033168429088) (lf 128108474212521) (lf 128108474212521)) (lf 3195205))) (node (node (node (lf 110512261177481) (lf 126456924602470) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560081976655523119240) (lf 8265105201110486532124) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1941709) (lf 127550328799283) (lf 1941709) (lf 1941709)) (node (lf 16712114405) (lf 8560181066288524214332) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671562903) (lf 1144021519816441908) (lf 10671562903) (lf 10671562903)) (node (lf 1466531) (lf 8265096207105371308084) (lf 1466531) (lf 1466531)) (node (lf 16980386005) (lf 8707655911099364409352) (lf 16980386005) (lf 16980386005)) (lf 139104664527037)) (node (node (lf 34636831121435) (lf 963856091828633628) (lf 34636831121435) (lf 34636831121435)) (node (lf 1126004373065261234) (lf 806229005090111500) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7315726437) (lf 1044912086343876620) (lf 7315726437) (lf 7315726437)) (lf 3162395)) (node (node (lf 99517145063587) (lf 1008900884732313624) (lf 99517145063587) (lf 99517145063587)) (node (lf 35737953509409) (lf 1112497970618089508) (lf 35737953509409) (lf 35737953509409)) (node (lf 2056427) (lf 9445579730438756728864) (lf 2056427) (lf 2056427)) (lf 3178833))))) (node (node (node (node (node (lf 155655) (lf 3211609) (lf 155655) (lf 155655)) (node (lf 95119098552453) (lf 9150395792063801491480) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691421873) (lf 999897534573559844) (lf 106115691421873) (lf 106115691421873)) (node (lf 139104127639725) (lf 9445624766435030515744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7379454317793297612932) (lf 878288798956634136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 163831125229602) (lf 9372062967922403770396) (lf 163831125229602) (lf 163831125229602)) (node (lf 6375989319) (lf 129754385449040) (lf 6375989319) (lf 6375989319)) (node (lf 16980549813) (lf 1062952873400860732) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546503) (lf 1116999922454822970) (lf 10671546503) (lf 10671546503)) (node (lf 11363716799950966136882) (lf 9150449853951027707962) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16980222109) (lf 8560136001704948105224) (lf 16980222109) (lf 16980222109)) (lf 14093889002893577470014)) (node (node (lf 122606352326811) (lf 1134992877669023772) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026805) (lf 1112479277309526028) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564517) (lf 9445732841830971326476) (lf 7852564517) (lf 7852564517)) (lf 3440927))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 11745435815) (lf 774706007795548188) (lf 11745435815) (lf 11745435815)) (node (lf 7121298999747529801888) (lf 999897535378866224) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17047535790) (lf 9445525689442251440164) (lf 17047535790) (lf 17047535790))) (node (node (lf 10671497351) (lf 878307490923020316) (lf 10671497351) (lf 10671497351)) (node (lf 1062946280693858444) (lf 900822191330246696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376054867) (lf 1153051255569834092) (lf 6376054867) (lf 6376054867)) (node (lf 136905641238713) (lf 9445795924111591833670) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 32437673631771) (lf 136352865214584) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 1144030867007455316) (lf 1515671) (lf 1515671)) (node (lf 69825364353055) (lf 9445795890026731372552) (lf 69825364353055) (lf 69825364353055)) (lf 70927023808577)) (node (node (lf 53330676293661) (lf 98967590404148) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399599773) (lf 1112516660705427468) (lf 103916399599773) (lf 103916399599773)) (node (lf 13208400238713586335782) (lf 8707601877799440515098) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3260715))) (node (node (node (lf 4765048839) (lf 3473785) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 954857689472204828) (lf 31338833158153) (lf 31338833158153)) (node (lf 1468229558850871302) (lf 999902483382517820) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 111830139851395718072385586) (lf 8707863092075386617892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 97316510998665) (lf 109964250382376) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622121) (lf 1008905284121002036) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167513) (lf 6936669400828223897608) (lf 5839167513) (lf 5839167513)) (lf 16980598971)) (node (node (lf 1286173) (lf 1035953271707844708) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 806229004821676040) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915530088606) (lf 9445453618654073847820) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304358772929)) (node (node (lf 123708011454621) (lf 864793392700719162) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592315) (lf 1062934181702950938) (lf 4362592315) (lf 4362592315)) (node (lf 7047258153) (lf 1044919782925271066) (lf 7047258153) (lf 7047258153)) (lf 3178813))) (node (node (node (lf 1188972293469052932) (lf 107213659177000) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 97318121808009) (lf 8412580074508629049372) (lf 97318121808009) (lf 97318121808009)) (node (lf 745551) (lf 135802974240838) (lf 745551) (lf 745551)) (node (lf 8389599349) (lf 1044931877553176624) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295670937) (lf 878307492130979886) (lf 14295670937) (lf 14295670937)) (node (lf 797232803100295312) (lf 1008922876307046484) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1827035) (lf 7305649318299359805448) (lf 1827035) (lf 1827035)) (lf 141304224768189)) (node (node (lf 12684894365) (lf 1026904287588679704) (lf 12684894365) (lf 12684894365)) (node (lf 16711622809) (lf 74774777298952) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668512) (lf 846753701128798220) (lf 140752589668512) (lf 140752589668512)) (lf 3211529)) (node (node (lf 15235063971) (lf 1035951069262037088) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 1112516662047604768) (lf 17114325167) (lf 17114325167)) (node (lf 1117020816129196200) (lf 7305703374689027883040) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 9298023787849274884120) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744817) (lf 1112516662316040228) (lf 141300197744817) (lf 141300197744817)) (node (lf 1135037413930598604) (lf 1153009474127659040) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 17985404941) (lf 878300893584719896) (lf 17985404941) (lf 17985404941)) (node (lf 103915728511141) (lf 963880282023968798) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 140754065293392) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 9445732868219250393148) (lf 991351) (lf 991351))) (node (node (lf 1677910025) (lf 963877535526600768) (lf 1677910025) (lf 1677910025)) (node (lf 12416622757) (lf 963880284305670208) (lf 12416622757) (lf 12416622757)) (node (lf 1135030266031079580) (lf 8191246156226359771144) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 141304358985951)) (node (node (lf 10671579287) (lf 963857191340261406) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860085) (lf 1112492471449255948) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497681061) (lf 6051252716781923729434) (lf 130307497681061) (lf 130307497681061)) (lf 3277089))) (node (node (node (lf 106501) (lf 3457393) (lf 106501) (lf 106501)) (node (lf 15503515811) (lf 9371657643955939688476) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933327044768) (lf 1062947930162167856) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315726385) (lf 8707709969688055742500) (lf 7315726385) (lf 7315726385))) (node (node (lf 95668115996806) (lf 1008913529384468508) (lf 95668115996806) (lf 95668115996806)) (node (lf 1433647) (lf 1008916278968844328) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 6051162634893771505672) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315284664) (lf 1062977062656868432) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404224882845128286226) (lf 1008922877850550356) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466519) (lf 1144037464077221984) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424395685918) (lf 693631313797922828) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926889590849)) (node (node (lf 10625756967207516225560) (lf 116559776448596) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472885) (lf 1112518859728715788) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638257831) (lf 8191147086930162090010) (lf 15638257831) (lf 15638257831)) (lf 3440943))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826477860678582308) (lf 1116987276057837596) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127007083520135) (lf 1044938479656304700) (lf 127007083520135) (lf 127007083520135)) (node (lf 2007251) (lf 7305757426680649449520) (lf 2007251) (lf 2007251))) (node (node (lf 1237139) (lf 1116999921246863400) (lf 1237139) (lf 1237139)) (node (lf 1369129474381430824) (lf 1116994973712973882) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8120967253) (lf 8559982879317617229832) (lf 8120967253) (lf 8120967253)) (lf 16846250171)) (node (node (lf 33537319477261) (lf 1117019164512288870) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825541145) (lf 720650715156185096) (lf 3825541145) (lf 3825541145)) (node (lf 6510338081) (lf 8191093036038052151308) (lf 6510338081) (lf 6510338081)) (lf 141303956119745)) (node (node (lf 123708011454609) (lf 1135009370343440442) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228341807) (lf 1112479278651703328) (lf 4228341807) (lf 4228341807)) (node (lf 128108608659657) (lf 8707863086577828479002) (lf 128108608659657) (lf 128108608659657)) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 107214867136570) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 1026930676673052700) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679555) (lf 1112518863621029958) (lf 1679555) (lf 1679555)) (node (lf 8389566565) (lf 8707863098672456384560) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087519273106) (lf 878304193998700596) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1466419) (lf 1026930677881012270) (lf 1466419) (lf 1466419)) (node (lf 14967070931) (lf 8707601867903835865096) (lf 14967070931) (lf 14967070931)) (lf 141304224719085)) (node (node (lf 12684894365) (lf 94568470151196) (lf 12684894365) (lf 12684894365)) (node (lf 4094124059) (lf 1112516660436992008) (lf 4094124059) (lf 4094124059)) (node (lf 15369789603) (lf 9445579719443640451084) (lf 15369789603) (lf 15369789603)) (lf 3326217)) (node (node (lf 55528088969251) (lf 1035953268285292644) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862583869) (lf 1112518861070893088) (lf 70922862583869) (lf 70922862583869)) (node (lf 893035) (lf 8707655924293503942688) (lf 893035) (lf 893035)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1117002668952191000) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728441) (lf 846773494955343920) (lf 141300197728441) (lf 141300197728441)) (node (lf 9298226494919463764140) (lf 9445777888822361391136) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95118293082253) (lf 963877532842246168) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812916909) (lf 837764099965665320) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 1112518865231642718) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 999907975236288582) (lf 2040055) (lf 2040055))) (node (node (lf 10805780631) (lf 1116999922857476160) (lf 10805780631) (lf 10805780631)) (node (lf 16443154597) (lf 1144024269400817728) (lf 16443154597) (lf 16443154597)) (node (lf 53332690034775) (lf 999873890375827464) (lf 53332690034775) (lf 53332690034775)) (lf 17114816735)) (node (node (lf 14966841503) (lf 810740301567524904) (lf 14966841503) (lf 14966841503)) (node (lf 68723570810909) (lf 1112497969007476748) (lf 68723570810909) (lf 68723570810909)) (node (lf 134706081079461) (lf 720660608143589402) (lf 134706081079461) (lf 134706081079461)) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 900812294920142876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1859779) (lf 1153057306105086000) (lf 1859779) (lf 1859779)) (node (lf 8657903697) (lf 8560181053094384680996) (lf 8657903697) (lf 8657903697))) (node (node (lf 11678236806) (lf 109964250300446) (lf 11678236806) (lf 11678236806)) (node (lf 11879702695) (lf 1135017068535447592) (lf 11879702695) (lf 11879702695)) (node (lf 122609976533143) (lf 630578719991365640) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523849851) (lf 9445777922907221852254) (lf 8523849851) (lf 8523849851))) (node (node (lf 10404369013426501148690) (lf 1026938375871692886) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1368215) (lf 1144050658216755320) (lf 1368215) (lf 1368215)) (node (lf 140202699612375) (lf 6051252709085342334988) (lf 140202699612375) (lf 140202699612375)) (lf 8658034753)) (node (node (lf 123705863954589) (lf 136350985748600) (lf 123705863954589) (lf 123705863954589)) (node (lf 103915996946589) (lf 1112477079225761818) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076843046387410583718) (lf 846761397710192666) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826477860678565896) (lf 7084360458003596869660) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1035945575395639430) (lf 1062952878165819452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023603) (lf 8707709976285125509168) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 107214464712756) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783081) (lf 1116998272247857216) (lf 106114751783081) (lf 106114751783081)) (node (lf 1549291054145634328) (lf 6493974564656153624584) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 70926889492541)) (node (node (lf 10805813403) (lf 1144050657881211000) (lf 10805813403) (lf 10805813403)) (node (lf 12416622761) (lf 792708304630841352) (lf 12416622761) (lf 12416622761)) (node (lf 8657838161) (lf 6936768482219049484300) (lf 8657838161) (lf 8657838161)) (lf 1157564758855778496)) (node (node (lf 8265006124671624773776) (lf 1144019868133081152) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575611) (lf 1112485875721568288) (lf 12953575611) (lf 12953575611)) (node (lf 128108608430249) (lf 6493992592248802672672) (lf 128108608430249) (lf 128108608430249)) (lf 3522881))) (node (node (node (lf 110511187370117) (lf 117660831580246) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160329) (lf 8265096193911231774748) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925315) (lf 122057803939920) (lf 1925315) (lf 1925315)) (node (lf 7852564533) (lf 9445795912016963928112) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080563219) (lf 1008913530995081268) (lf 2080563219) (lf 2080563219)) (node (lf 417811) (lf 9150449850652492824628) (lf 417811) (lf 417811)) (node (lf 16980386011) (lf 792708306576998408) (lf 16980386011) (lf 16980386011)) (lf 141304224653501)) (node (node (lf 12684861581) (lf 864776900026302492) (lf 12684861581) (lf 12684861581)) (node (lf 94905178124558541550665754) (lf 1112518859460280328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258211) (lf 8707754992490189996044) (lf 7047258211) (lf 7047258211)) (lf 3260685)) (node (node (lf 10773348921001831055364) (lf 7084252369413516525592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738221944865) (lf 1112485875990003748) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906726115) (lf 8191201133424225517600) (lf 15906726115) (lf 15906726115)) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 9150539907251877609496) (lf 3154452519) (lf 3154452519)) (node (lf 106115288670369) (lf 96762392371248) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114652847) (lf 792723699739787300) (lf 17114652847) (lf 17114652847))) (node (node (lf 918820095555379332) (lf 1116999920173121560) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130303739076749) (lf 7084360464600666636328) (lf 130303739076749) (lf 130303739076749)) (node (lf 958549) (lf 1153049059969204328) (lf 958549) (lf 958549)) (node (lf 2039929) (lf 8560289158177139441734) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 117661167542358) (lf 12416393353) (lf 12416393353)) (node (lf 93696104730989123072213014) (lf 9298167925027583557696) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 8560289124092278980616) (lf 69825498701855) (lf 69825498701855)) (lf 8658083965)) (node (node (lf 35736342749209) (lf 1008898685172187176) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187765) (lf 135799081926668) (lf 106115557187765) (lf 106115557187765)) (node (lf 1099005867797004452) (lf 6493992588950267789338) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3457321))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 783720903631814684) (lf 26940786663433) (lf 26940786663433)) (node (lf 178127595274244) (lf 103366106153020) (lf 178127595274244) (lf 178127595274244)) (node (lf 1657395038865129520) (lf 1044925280483409956) (lf 1657395038865129520) (lf 1657395038865129520))) (node (node (lf 10805715081) (lf 1144021518340046878) (lf 10805715081) (lf 10805715081)) (node (lf 1450159) (lf 9150620980841263448104) (lf 1450159) (lf 1450159)) (node (lf 1108007568553853078) (lf 9445363544462503018504) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8523833403)) (node (node (lf 981871590655615122) (lf 1144031966183538774) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 98417029079072) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 720652911562194956) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304359002337)) (node (node (lf 123705863954577) (lf 837768496401563700) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808194401697948) (lf 98416626106394) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 57731273498665) (lf 891797393983979546) (lf 57731273498665) (lf 57731273498665)) (lf 3408183))) (node (node (node (lf 9740061028098481635332) (lf 3473791) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 900822190524940316) (lf 97318121824393) (lf 97318121824393)) (node (lf 127556839325832) (lf 1153024870713393212) (lf 127556839325832) (lf 127556839325832)) (node (lf 1859763) (lf 8560181059691454447664) (lf 1859763) (lf 1859763))) (node (node (lf 10537345157) (lf 123158389948512) (lf 10537345157) (lf 10537345157)) (node (lf 97318390276241) (lf 117661167353942) (lf 97318390276241) (lf 97318390276241)) (node (lf 8255168603) (lf 8560009900915381501960) (lf 8255168603) (lf 8255168603)) (lf 14020102025499227553852)) (node (node (lf 103914386186381) (lf 810731505474502680) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 846775145363636232) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 8560081960708442816524) (lf 17248821471) (lf 17248821471)) (lf 3318163)) (node (node (lf 6644080675) (lf 136352864796792) (lf 6644080675) (lf 6644080675)) (node (lf 12819325103) (lf 98417028759584) (lf 12819325103) (lf 12819325103)) (node (lf 136904835670185) (lf 8560027928508030550048) (lf 136904835670185) (lf 136904835670185)) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 136352529252472) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 8412724189696705167388) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679501) (lf 127555362160720) (lf 1679501) (lf 1679501)) (node (lf 16712114389) (lf 8707755018878469062716) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893319) (lf 878307492936286266) (lf 10268893319) (lf 10268893319)) (node (lf 1466515) (lf 8265105214304626065460) (lf 1466515) (lf 1466515)) (node (lf 15101239453) (lf 9445525674049088651272) (lf 15101239453) (lf 15101239453)) (lf 16980549821)) (node (node (lf 52229017165851) (lf 1008892088102420508) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150620029082) (lf 1112473779751305228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930430971941) (lf 1062926485121794060) (lf 59930430971941) (lf 59930430971941)) (lf 3195163)) (node (node (lf 99517413499043) (lf 7084360455804573614104) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862469153) (lf 90165322604580) (lf 70922862469153) (lf 70922862469153)) (node (lf 1941613) (lf 891800692518862880) (lf 1941613) (lf 1941613)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p33788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6410a5033860203aa818cfb71b9540be005828ca05b052c697502b855e05e47df5029873604cc3ca87c69ff711fc36a8ffaa04f1c447dd853f032a1a747e45025890e120c6bd8fb31c11408e23f8ffaa02f1c4480b5021805e15f4777501f849a40760898064a03705fc2a79019822606aa7d8c1931f61405e3aa875106c2109c0cb82c30a8611e4312476985522b52033c83d0ed20196033800100c9405619984269e0303f47804f4f8d3a3d3a809c69d021212f2808c9ff071e2822807cf550f15403600b814520170bec1be4fd788fe05b47eb500988ba153c53650078efa212c3c44fd3824a05847e95005809202e40594fd79f5a02ec7eb4f7389ce3dca801c0b91df51e463e78790a0033ff423d4f4d8d3a3d327ffca1d0da53ff62fe85fb0cc52b2e565809714b93fee0b9850e9ff306343794ff787ee06b27facf93067a1aa43ac4ff3855e0a2a7f8cfbb085a3fbe15489aa9fdb0c3c19e4feb82d2142a7f4c10b01d91bce2b186f28e331c642a14fe78e2218927f2c6c706f93f8e21b86629fb7054c7ed809e8f9321343e44fe186be109a7efc4691f813f7605d8efa9fb711c409f4fd98236020a7ebc0a300760a927eacdff029636fa7e9cfb71b7d3f4605c8d0c8a8b3f440c985451b2a053469e4fd1828e3f4469e8fb10a893f460a3814f029a3edc6ca4fcf86de0e6a7e6c7cf0ef53e5e2338f969f97046c0764fc98e22139c23f81730abe142c7a6853e9f8f1c343124fc590521e3a2a2c14f029634b2277c54509de3f0e34e84bc9f830dbc1454fbf816a02dc02480ca9f77139c3888fba9f7b139c7ddc55f0a853ee602480b901613ede0688f129f6b012405f80b09f67053c0474fb181a213cc09f4faf8a062b6404b89d49f5b11fc05d816d013d3eae013808c9f531a7434c85469f4f1a7434c853e9f4b065c1f380b69f4711cc7d0c5ad0c453e7e13580869f3b022c3b88773109621343be87670262001c0314f9b8d4e198a3c3c02700c51e06414878081ef04cc09a80f703071e1c0c14f99811e1dc4425877d1f2f0dbc09946f38e22150a373c6e70de6198a7cac4730b5a18827c9c41108460cf27c8c46f1f1f0bfc17e80229f1b3e0405b4f8b86de26a27c4c8150f653e1e0c685409f0b12040524f8384ee047c0434f818312062c19e4f7f8442081a7bec36302453dee08284ba9e3f1a641f18f1e8e371a6438d4f7987521b1c3814f778d6e1a4438f870686f70bec1bd4f7583ba037a7b9c5610a1d1fe63fc846c9ee300bc246843b1edf3d543ff4f6d805e3dae0468f69891a3d9e3bd87cf10093d961ad80ea86f70f841bd4f6387ba10a2357c6970d5d3bde34b8ef69ec302343ba80631e7720f43b448579e76215a76cc6971db13c8679083069ebf0d9c76c437785e6049c1bb4f5d85e60dda7adc7d11eb3216442b4f579e8e02327aac84d0fb93d4e3ca87709ea300bc7a4cf4901153bde2ef8ef69e9f04247a6c49309793d2e0468f4988763d1e3bd87cf0fc93d16406884b0ff91f5e3eb87d910a91f1642c87c49e8708ac2db4f418b16198a79fcf33060d3cf62d486628d5b1a5c2ed86ac9d9f0f9c31147c181ce142a3ddc24f063e3b3c3cc4787863e1f043c347618ec21eea183c2f1060d3cee42c883e8f3f20c43cf4f39842e0a8a79bc7d5108721144214f2785f63c9a79ac79f1062211a799c7b710813cc60d58f2f8ee621343c54f2d8ec21f5a795c3dd085d3ca62b685989e4f0f5c1bd48239062208a792c6970cfa3c8c19286ac90671a5c340835b0d591d8e3b188330c8d3c8e2b685b69e431f4c3dbc8530f6d3c7e366871a8f7b1d8c3de831e8f3b21143ce481d90b22072417c831105d3c7632e833c9e371b043314f1985f61a64366866286330be418c4f17903a21643cc4f1583ca08da789c4ed027d2a7e51a8a9f071a2a92788c2fb0d8e0e02787c69d0202124c25d4a1d85f60dea2d1c31f1d9e1f422cec697143910c62ce864d0b4510b6218832308593c36068813e9e171a242cc4aeb95aa1c9c5754f098e8e0f7438d4f0786c60a02782c1651e0700e404f4f0186be06ec0914eff8842103c19e4efd853e120401d80a0904b20943efc83d0fbd3bee23f80391df305cc04f46b386c21aca403c7dd109a201a3d7c2b5063e1ebc3e0c8450f81115621984549def0d943594ef585220282511c69107a61c2c15a885f0f6320c43d84a1f86c60a0e080812284fb09f419282829437286c50f8a2309862892510c3670d6528761b386b09437286c51084c51439286e26484cf14353bce084853d07d212ec32d871a8f43212c3d04ef18afa00ac21e4eef811a1d763ba875d0fbe10f2776c35508553bae2c2843c9dd31614018843c9dcf00a412480628ebf1d7c3d44ee58bea11ea0fcc031087a07e4771c7e30f2f20543cb4ee189de198a3d1c84d0f453b7e279847a81bf00b406f808c9dbb00c41218edb808a018a76cc67b0d5d3b5e01882450b0207da76ac019002609d40424ed386be10ba768c85310691f9e42587e69d9f21643de4ecd8f42212c3b8479590961df206fc1f70eea20f43ca40d981b2037c0114ecb8d3608ac19e4ec987c61b341bf4ec786be07240914abf8b76171c55f4ec58b7615a42c44ec3820212ea760c27304c20cf275fc05708ad3af61a083870801081e2b485a683f711dc0fd82070045) (ReplayFast.packedGroup 6 0x126c08981af0f1621343ee802b087d017e234828b051a0b24002800900bd1f666ff83f708ce3f546df81732012152484d45219bfe3a5c0bc8d711f66053c3b9884d0f16153c7fb44f98daa026c2a28521090e31dc3ec847f09f227ce27681611e26050400b801f016e11ec16185fd06f913e624380b91a2e011470483f718ee0b142338dc5029613e41b789d7159627cc2a4811303621e2c3c7884d10521dfc3b58003026927ce811875108f20d84832842693af28741c085fd20c913e62438e091b8a052c05c8d1707ee31ec63b82c50e263b241b78acb0e8e1d14213832706be408c27484c10226286c27c89f48fb3121c1628469204a3efc3bc82af102a1ea41458fdf06d6371427690928a43026c2a28e970a4602e47e88fd31bfe0fdc7ea8dbf02fe05cc8048a290e8e28bc089852113e628ac0808ec68a47026c2a28dff07ee319c6328e97058a11a46b88fbf1f660abc16082c30ef20aa440a87b30f520b3c1458fdf051208e41b58dbf03b6077427681451c66004406b80d50422130419e835515a6148c54445458906121431a8ea08137026c0c687d90a8a02d416180b100360b142738fd70ac2150c154904f0c3a11ec28389b90a8a026c0c687d9210a120c1628fd7055215847da904d158226ca3ecc09b097b06347dd409b8a8a1f64842848315b6026c0a78efb2121026e3ec90850906151404d84bd15b60fdc162842d13ae064c83881611fe1275e1fb84e7058a26ac4bb82a91f5e150c0bc9026897b120c56d83f7213a05e40c9902681371f64842848315b60b14216854509ce3fbc04d8193016a02c42a38fa90586014425e865b2019026e24184e707ee0b144d5887112ee275c154809b08f61c7c2fe8c8d206e0e044e34fef8906139c56d83f7058a10b484e85351ff63fba84ec4e7058a02d4058861d003611ec23f8ff0a1370dbc099877d10961e240d6509984ee0cf282ac38f05151f662a282c509ce157c84c87111f76405c29f81930dca1f640a39055205a11fc04f801508f540b684d814f2059426e69f814d1b2d1f6684c8fbb058a157c80b81930a8a065c77d87d88f071d7c3c147d9943a0b1415487d9135f25bc4d589b30a0a109c1af89af09a225723ecc3f713520dbc6cb47c3863e1f643e150879faa421a84cc55f0a8a120c31a848b1f76065c0c98a1d1b860dbc4e55097909a1dfa84ac4f3212703440a2508d803a03c2828c4cf149d15162738545031a02ec05f85610a8242348428483209a35fc8288eb31a36023c31c80270ef61dcc75787cf109a1f943f787670906424c68d504da10a120c27385410c6618bc6c08d1d209a3ac4013808f0ef61dcc3e7884d0fca1fbc3b384831a3a424e02284a5087a112403185750b4a08e43b4508d89ce3fe42a250318d4a1d623b4c45d0bc915162738769210a120c56d8545028e052c8188193211940c681886331e1a37222a2c5450ed2421424180b915b60fdc162842d02e61174531508d9b9240a63198dcaa04f409c319908ca04f372c81b902895831cc475947698a8a139c2af90268a8b15142418ac115b61da40a790919afe42063198d808ed315142418ac115b60fdc162842d0ed2152484086331afe023c3bc8773102a21343d4878b1fee05e47df82af0552290c7ef815d1b9142061fb82c5085a360404787790ee6205442687a90f163fdc0bc8fbf055e0aa45218fdf02ba372a56dce0d15af18cc7074769858a2b042168545090642047068eb307ee1da439487310e6a0aa456c8adb15ae1c5c33d87028ed30fdc1628768a1030b145608545090618cc3178e0f1d620fdc2418d81011e1de440a87cd019642442ba86030b0a0e747218301210142462418d81211f00bc845c75d011d2b062a2848309ce0b142af87111f76405c841853f02f2064c05586d50dca0dfc15490551582422c1fb908da086372282ac69d08e6051c82a850aa11718bc24182c501962b041fb908b1f66410c697508b88e6120c23487790ee21dcc40a884b109a209c3e6877d0f1618141ce81a90aea0c04085908b1b8e16146d1803704de086a845c69d08ce04c4066803520aa03c2560cd9706de40a41658ac08a8b0b142a290850552157c8428fbb032605e416290170daa1b941bf90870c6a122c6e1908986de2b32843cdff1b7e0fdc8215085a10a3a6c31e8ea6a10b18cc31a8e9ca1071c447dd80ab0c49420601b826f0552086a838c4f3032641c283fc76720fb21343b9507b98be318c19e5079841209f283bc43508f541d60139044a0bf417c045507385f63b22838c13f20df005c058506d830a3eda365c6cb0e353e760138f9ca0d715d410b506985522b42833c049006a0202832c71305861892831cfe50a1d41861fb905a86ff0bec1f0837ea0bf1dcc426876720bb044c030505b86de271a82cc2fb06fd415e7e1853ea0ab124c25184bd065e198c7fe843708f513be0c680b100a2158c38884ef1ff1414e3548756904321144104f99829a119c7cc5051828e35fc0a68fb71b91413e0eb81d306be10a2826c1471b020534818504b822606ba824c26b023e0202823c5af0d520cf2822c24d1db5000e0018060906b20d4323504386de40a623390288f970e6c3e587c71052212c3d3877d205f40bc09a50418072056481fc0d101e540f61b78ccaa07715d481cc5a50bc540de1b78dcaa06b)) (q (ReplayFast.packedGroup 6 0x1fc63f9846c8f7f1fdc236475b8fe211b218fc7bf063d00363ad800c95b71a5c7af4ad987a63dda569c69b1e852b2e24b8f7a8d5b0d943564ac58b9a3c92560c69b1e452a7634c8f0895131a647794a218d2e2882359c6970d65115e219845688a310cc2284a4388663afa1c1c2fb07050e0617d8380893310d424c46b18d2e1ac2355c6970d5516de34d85b688a710cc2294573886e15ca0f5c2fd03d528be34e8ec289731a7425c44c18d3a130225dc69d097512fe34e84be9457126c28548139052204a514c33d023a27d618780ea93e73d543b349d784d20852413c4eb104d1ea6061811b20ce09c412f8f810f5207424d7c4a908da11143f9884d0fd11f7615b8f148fb30adc19e47cb89ce15847c347b3857e188a3d4cf810186103416b833d00a202ba3b7c84d0edd1df63ba808c8ef700f410a4773805e1614777476f8ee60232025c04b0edd14862d285e4818b0314290476f809a0cf2350c78700c20d3c3dd45458ffe149e4268773011d148e78b824e8a4311fc0b6851d8066027a27cc4c700c113be3e7876e86fb1a8459640f7808a1e1a02fc04520b9000e001805f1cf23a1c24386331d063a241be84ef0006017c74386331d1239e41be84871d0603dc0ca84f91bea1e3c74386331d123a0c388862f1d0a310c61f82c51ace0aa47dd8197032606546db833d02921aa42af9017135e0fac3ab437d8006017c7438e790c663a242438e83097a000c02f8e871cf218cc74484871d061c443178e85188630fc16280f702f2065c0c98195015636dc31385af067a0df4001805f1d0e18cc74484f99cf2121c7418c431f910df66fa84671ace032c0a4808f006a047c3bd87710f9e212c3f2877d005e3d4421e81310936161406680f1061e38a207bce870c663a242438fbb1d05026e18f86471da21efa02fc4830c6a39fa001c09b0a8a000c84284871d5618cc756400380063f7404d8545000603dc02f837d090e13e40c28dbf18ca275c16282a91f1513e604d8545000603dc02f837d1fba0b14154898b1372147429389b30e7e26ea1bec78f058a31dc63d852102f206147c08fd718ee275c6e282c51af60aa40a684f906f9148663d8c770f1e0b1405a80b1058601447c9833d1fae31dc16282a9137226ac7f284f9859a26a44ca838706ae269a02fc0030136151416280bb00be121c6b884f9015606cc0c281bd1b7e0aa429044f9890e02ec6b880bf1a1a009c0468779102a1dc4425877d0f52148c27c443f84da0cf202fc0030176026c2a2805f02f2061421f405f817635ec05f8d17004e02343bc88150f52066c291805e84370c04109c2a90027086c00982128a4711a40ab84ed1e26050400b836b1fe602da02fc027011a1de440a87a91b8a017c1658fde81ef000c04d85450daa159407b878f0f66121c74d8c6518ce18bc2918e988f671e3c63b8c7b1d5618bc75485238a46062c0c48ff48f1f014c16080b28a4702d405882c1058601447fa4521829a290c1658a3e887f35ec7cc8dc481ef000c05f82c5013615147eb85650daa10fc2438e9b1ae234343018027011a1de43bd8771102a1f3c42587a90fca1df407b84f988d2119c6df814d06de40ba21fc003017e0b1404d85451fae159436a819b1d2e3aac6bd8d170c06009c046877b0ee61f3c42687e50ece13e402f80f782ae13b4286849b087d017e013808d0ee621343b3877110961df43bc88150f9a1ea463c8c7508ce37140a68fdf06de0acc158839900be0d1407b44f9808a0b34031437da08637120f8c18f0679000e04d8545000607c427c837d1df6121c70483f702f20b146bd9025029e1dcc426878b1fee152415489b913560f6c4d744f98006026c2a2837d090e3aac3018efb14510df60f880030136151477d852083e3000c04d85450162005c1be84f9090e38241fb878f03e20584789437d800602c4028809b0a8a02d416182c1055e0df42438c7718f6382419e83f71df60b14234902505521de44d5881506aa1ea482a89a686fb02c4024800f0136151474b8dff0a4611fc04f81611b7e05fc3ec40038136151400187b302f202ac3e5848718ee31ec70487dd08fe0df41fb84871b8a052c821482789d2198a3eec4871d5618bc7548e0907ee31ec63b80ab02f20b140658d7b204a053c3b8884b0efa3e5c6e282a90322209c0ae87dd148611cc3a08624904f0b145628ad90592109c13b8a9c8f971ecc0558003013615146328c670a4211fc3e5837d89da06440b087dd0a22034425084a302863ff47e3837c8fbb13b437886e50fba0df40a147dd803e035c80047cb82f2421a3d9c0030136151427c848718ee38241fb81f108fe27cc3c7c46908ce37140a5836f0f951dfe005813483e3121c70483f71d560b142348d7b204a3efc0a78779055e205415488270f661ea43e682890c0a0b3c1ce81db03e215d411c8301042638f227cc09b0a8a3a5c632852308fe27cc6ff8dbf02fe421a001c09b0a8a1b5427c8179015627d42438e091d560fdc31786031d5228a405c847f1a2e000c3ee8dc4800701141fb8467029628ac2a481ad0f161e3c089884d10521dfc3b58003026128ae0b9847f090e31ec63b90230a2611e427584e909463cf43114a29890e35ec50dc02f1ddd27d60bc86d50a8a3a5c6ff8e9b07ee180c29080b908fe3f443ec87dd89da058428785110a92) (ReplayFast.packedGroup 6 0x1de43af8f51093a127c24d80550866044c61f8c3d1882310c23d85eb01ba43f474384b302f206ac2a4855b1f2e1422259c03d0866015401181e5107202dc06582bb0526004c1878317067a42ec2598498a1fb05242bc90df21960a241a482af21f706a487cc179016d0376273803d003a034c10b831701ba42ec28585110abe1b0c38150f78882117287ac203004543ce0668fe8a1e30c8c0cc50ef82fe138409850ed80a2014c19e41f1832207c2875d0211acd43a606890d31e19439e85d847aa1cb0884871c5230d25438600c8216a1bf17bc1468ecd011d43762198ee4a1b7016419e50d987c2402a86bc43720d9435623e86fb09461442869c511028643461f087f4a19f092476d508b86b2048a0e9c02f0afa422a06ac1d31e7a0352866c0390149432e1b9837501353cf62408f3ca193120414f803b0149431e76b87970fc63eba051c48101920a6405150a98d0242a20e9c34b02360d2c0e98c3f1886431c3d4c27704c61ea2863c34b017e419a7c3c0371f0d4316075868d01d9430e0c68fb4a17b02fc3c787a99f023ed20e9c34b0236359c01787a906963a140b48c3f1886074c85e8e2883a702fc024803703a60202860c5650a1d074e05f804904b609ac7c080af03a2074c1ec856508511ea61a58169187e310c3d450bf805e42f62c08eeea17717e42fb8662a17311f430950b381d603b43468318a14712a422250a181a6198a1a5cd671a060d2c8598e51214238a40b490a2a16f209c33190b58bf211ea859cc43187e4242852c575087940263f8880e86973a148528d031ace03540cd8c3d188211f48048e51216639e4219805508a63eac3bc87750bea3e243af8f3b08f613a4273834b09760abc0c480b6a167359c68190091ca2413c742500990b2340c742802701aa39e402290b31c523ebc3ed87e70bea4022859c0c301aa11f42fa82bf0f1e4134858cac10c4542be11c8062a15b111c2e180f6a1570abc7d0c5f51f4142a61ad86aea14f409c07b50a59ace340c0b4845d08ca216472890a3214238a2851c02704863eac3bc87750f2e3cec3ef878700ca10ec004810b093603d60fa830101df03d400880eea143035461f8c43213f164c2fa858d20d9427627584ed20b141fe7d5907f0f0d426e83e8faaa12741fc0465091818620c415f878f031606247c08ec1210f107c1755085808a009c3b887750fce3cec3ef844701ee10f421d90778ad208842d38675103e202c2c4506d88fa183c832c6fb0dd2209c83b8662a0c709a4173505587be1fd2827d02720e941362fa82930c25410e76e9027a0fe3eaa812c4a91559408e3778662a02f11f42d1c6f50c1d0d2e1268065059e1e1c31c834b001201040218287078e168a806c4c70891402641882bf031a188c74185a5090e111a7fdc6230b4a111a7f9c0b3036602da7a0c5911e813fc62c488190fe53fbe413847a9fcb0aec19e4fdf8162014419e4fd7892612ea7eac5750c253f4e2fa86129fa31dc40454fb38fce1f6a7d7c58108793e6608d80809027164c30947ed8a56204c3f64f978dea3a227c5c03b052202727c3c26f01013e0e3ef843a8de71bcc3888ed09eff1c4429f40d581aa3f746b3437f8da20dfa081c103020e008a7bdc49b08753dde2d685e09ebf07741444f4387d60752228c5ad08a13cf605d8f049e4b013c0114f2393e610f278bc7650fce1112784c2890f561fe2779c02f01213b4623c86208b1b079c2c64ec9902a207a761c1511e193afe0f280229d7b10941754a4189e61bca2d1c5a3080528a601e8a28944f0dac1464845804e022a06ace87187e310c0b480d5108a289c72886330c5e3a247428565031a062400180550b5a115c25d84950942142c2868a1b0ee611cc7ca873d0aea38a431185e3058209b47c04a27908a03540c68e83090e39e442cc05510a5211606a84691d0e310c4188e510c6618bc7448e851f7620d47418779090e1d7c73c843300aa16b405b8457055e2b2c3b98289108a38a2429c0c310a30afc059484583b600f4011483b805e10ea06ac83501aa3a1c3b8818d030a3a0c6db84e11075035606a8835805e02320a0c117023a0cf206ace8701aa15947448633108903563b887790ebe3f340b48e87187e310c42286330c5e3a2474288351e2613b40a0801701aa02dc16182c10fea3fd22c6c58d0b5215ca422c8311ca120d63f382c51d0e36dc41a82af0586287442285ef051604ac3fc48359b6e3a1c05b803f00aa39e441a8e8309c217bc3fc483589ce20d2426c055016d212e19e82378b5e08da1f1c6cd07c6402a422ce8701120aa42f78a41144e04b43ad483d8b5a115241dc5ef0eb509c612f8271067920e602a80b0906f002414448358a821294222483181860afc05a46a1804e1a82385c2fb20c51c262fe8fc68d4700d47c146938d263dfa103c693040d169e34985a68d1f1a3c35146918d221c22383c6910e150c16348870685e30bc4182430985e20c22414c3c71d79206e0a8906c8feb0bec7f247cf908a1fd23d5c7cf0f551e163e787848fe321343f84793909a1e4a40cc831103520564298834901b214c428480b90a620623d6c8590f591f3640a87cc901320a440547fb907a20223f5c83d0fd51d6e425875a801b212c00647f790962032323c83b0c8d1fd641b86468fe720e432344898ff61222236c7f508d9))) (q (q (ReplayFast.packedGroup 6 0x157c3038e890c663a1a88ec20d0631446e2f787f0a2331c4431051179f720f9480251158bde0a22868c14321a204fa889c26f042d444623f8161013d44361a3868ea1fb064487e51058a1e142c34286c30cc543de1f08142a173203436d5099818e3e0e14c80a09acf1c442a349f589861112408cf171d0512ce117857103d5074e6b381d3005a03546fa84b3028e05246db80d109da3c4c0a1819303221dcc743847d0e16159c37a808d0a221dd424d8f828967074c6b3802d0966022c3ba87df03da0a8c3b9843d1d0e15d42fa90b8900f0c040fa44b38966135e02480c110a10ff621d880709ad098e131909883a712cc0248c3f188638a401b83fd08662044068802303ca074c0a38f13031e064419e811f13e9074e25983fd102201240e9845301a213b40ae81431e1a064c0c7819121ed074e6b384b307fa204422c8e8503a63a1c880c4ed216b11f486e48119ace03546fa8db7029200bc04587771f8a204408590b51d0605fc2a781aaa16b0ff485a8e8721d711f427390dc902342d4743847d1ace2044259804907fa114c06a8df5188638a46db8149086600dc0438f51093643742738acb004607f407850b59ace03546fa84b307fa36dc0a488110092074c41e8e849023359c06a8df5096638a41fe8db7029210cc22c8e85005e074c0458f511d0e1dc43ba849b0f2a1f7c21e847d0aea42d403d8810a16b359c1fe84b308b23a1406a8df51b6e05246218c3f1c52074c7438f5108fa00bc04587771f8a126c2198049107202cc0bc83e5216a042c08f81190356066419e854909ce079406c850aa16b0ff42598d67005e03546fa8db7029238a404587750fbe10f42ba843308b23a140e98e871ea211f43b887950936204688684db21b91f660a484e102fe14ac4078811212e1fac098800708891af605887d901650ff673c84b31c5200dc0248c3f18860ff435e80d1216a3a1413786a3010e042c08c90eb028e3c4c0c981911d0612fc19e84a903ca247c01150eb81a2359c017808b0eee3f140ae91011e2542d60688e79220a051c2768f130286064c0c781911d0612fc254891f21d63a1c805847d216944166b381d31d0e13b40ae88a92209442e05b84f507be402a882c47d1dc91af671483fd0d7a30fc621909f1ace00bc06a8df51b6e052404587750fbe10f42ba8f5109361af425980372216047c08c91052222008445480e110e601e410b5111896600dc0248c3f1886008c0f381e50b6e0cf42fa82c3016e0fa43145105896600dc00e80db220a085a885c4b3006e0124043910501e208140fe88dd00454416259825b04d61dc43ca8d6701aa37d46db8149009230fc62180cd019e43bc19e8e831f2f065c16180b68d7b359c06a8df51b6e0524885452f85820b0c19e43fd9c52359c06a8df5187e310c7cb8147029236dc2768f0d01a2064c0c881431d060ff4743847d21aa1c2c22d85670b261bd4288860f094242ea1fece79090e05e46b3802f096600dc06a8df5187e30f46208c43220a394450d9021011a160c2bc87710eea1ddc3fb87df0ff63f1421d849d0a9e12a424d852f0a5603b435e810b0ec606bc26c883f07fe0ff43474f979c523e5c61f8c43213e116a886cdb708fa12cc01b8049187e310c886802301e2079c18b910f904e3b92886c4b3009203546fa8c3f1886033487781311d0605e427380b108f601f406e5105a20a116a7cbcd67005e022c3bb8fc51ea2126c2598037221613b47cb510b9ace12cc74381d31d0a09bc017808b0eea1f7c21e85750ee21de43af8c3f188636dc8828e5100063a1c2598037009230fc62182a90bde0854009875b03b6079418784e105123a0c15780b722130654883c1970679441602480c11f0e02c4059811f02321f661f287d8892f125c7e14f9782ba034478680ed021644022fcc15d0b5703440a144b39ace340c01380d51bea12cc71487731d0e11f42d58147029236dc27680d11e1a050c0c981911d063c5c73c843308f617e480545ab9ace12cc71480d51bea340c3b98e871f2e044c0138c3f187a31046218f510116127c24e87790eea1ddc3af8f3b0fbe3f1402f905d00ca10f47d78e79001200fc0208043048e090c2ba857b1d0a115472885ab057e41b405b85eb220236dc881d0cb0519440606a8df502f2064c0d5854f1d0512ce7cb8d671a06009c06a8df50966051c0a48db709da034478681430326063c0c88e831e2e39e402a845321ef12ec32d900a9e2f017c022848709523c5a259cf9701aa37d468181131ace009c7a8808b09361dd401e8f3b00be39e42598db709da05740688f0d13f203cc0c7908a9f2f03546fa8d671f2e117421987731d0e11f487b8147029236dc27680d11e1a064487fc47b028643f6367900aa1ef359c7cb80d51bea340c3b98e8708fa117402a8113004e3d44045849b0eea1ddc79d8fc500ca090c72882bf016e05e40d585490ab6153c7448e830dea139c2844f979ace340c0138c3f188638a487b8e790866015401e84b31b6e13b40ae80d11e1a008c0c7819103ca0cf418780f309363d2a259c0d51bea359c68180550226009c61e8c4102923d44045849f093a1de43b887750eee1d7c3ca8f3b0fbe3f1482e8065087a00240038041008643bc74184b308fa3a1c2f790fc8967139c2ba82391ace340c01380d51bea052404587771f8a) (ReplayFast.packedGroup 6 0x45942a98db68c5338fc23e8e490c5218c4725462988fe354471f847308e245ac24284831c8a38dc7fc855f1f763dfc3888ddf032636940a4855912fe29b4055844b0c5145ae23f8d51005e11f47248e3f011a41f431a87ff1c4612348b5854b1c8945ae2398711057e1892841ce3f08e612142418e451c6e015415f9083016545a604691678eea41f43ef87ff0876123424d85138a92143628684710a254596017876ea2c715646ef5161820e03f40414619806618628afc36f0ff21eac145515d890e12a43ec515b823a107c0ec515989023c0a8abc11f061a03aa7b8c54b1ee145562f7828ca2a73db46a85099808a111230cc4812131184630884730c31454636085311539453e2988a9d0cb628ba116c0231f1e08b419e514d86ce048a8a5c2c3031602d28a4c459009e20f28a3c47f02da142a8a2c3d720b1450e02a80b2a2831adc182513f872a0c1a1e5c3cb080544f62fa86149dd71b0438d434f8eea41f43ef8eeb069e10f289dc4e708f544e6016808ca26f1c443135135893242ea77ac03b1de943960f0822305110d3e02287670fd201840318447069e4392899c5f521ae11ea898c79f0f7143de87b8f0ca25f139c2a0512b88f2184a88fc4ed0a15202e762880b0f35447623c850aa217014477f4f378d1e3cdc20050fd8abe3dfa858c03902e60292856c1591e1940062ac8c4320b93e7e34f85e29beb009c6fa4f678906156476dc05f1887310c24640a382da028a76bc4ed0285289e3d1907d0bde1fc404684db000a289c0a1415182a2061c7864e878d2e178a742c18d01613a0e0c681d69cf31bd42b2850f08f2183a728c2af016938a60bc8fba9beb0234681d07d1a0636de3ff848c9a0701143b887750fce3cec03084cb0889310e277880498831c44273853e858f0b1c2234c3f8492037a0fbc1dd03ed204624180270ede20423f5c7eb100130f62fa82bf0f1e42c43094811808a1d9c3f490ac8d873d9c04644e3831a20c2163c5bf1db507ee08f8f9e83a7157c28741298866400206ac5b10679026e0e9809b1a0600cc1638147017211fc04f409b83a611fc094805508660b1c0a3809b1b6e034487e819109da43fa04dc12903a60b1c0a38f03017a394401c80a50056026c71482a50486077406a80650ece1e4c76b81f71d0a15d42d690dd0bea183c311862109d6139c37a82c30e35035606a81131be903762fa8624813703546fa82c70252015421981d3028e3c0c05e8e51005630f462090c91d0e17bc3178e85022607ec82e806500120104021824b01ba1e2c3d18f55222a0a3421e843b05660dd42bc8583093a026a06ec0d51bea03742738e8302fe153c36140dd84720b1c0a381d3219203546fa8039187e310c23d84e30a1603742a48e8302fe1b0e16681ae89c730fc62184a309423ff206ec50b0a22157c36187030d061a1c06e80f283f70b1c0a381d30072029461f8c430ece3d5421e843b0aea126c0fd847909ce13a42d6858d08ae209c5178acb218907ee163814703a643247438433188611ec28585110c663a242d6855f0e92115c2f18acb03f504a673c82c7028e00ac06a8df5025236dc7d88810825339e402281d3058e051c78180bd1ca200e40158129225e38a2094ce79008a074c16381471e0602f4728802b01aa37d461e8c4121923a1c001862f00be17bc3b387651eaa1fc43f3843d0252138c27284470af2160c00687f303c2208c10350fd81a23c34885813c94e71a2c88e42c7858e340c80181d2858f44ac0e982c71d0e432471480390902077404f80bd1ca2090c5398055005603546fa811300ca1d9c3c98ed703ee3a142ba90dd0bea16b430784570c46188436282c30a6e1bd438d42c783a611fc16350fb887a12263f187e50f2e13bc0fb800900c50b1e0e9912b0072027c05e8e51014a17fc5398055086600ac06a8df5054a12246db80d10046076c0ff80f301d6126c085843b0fc61f843f2875f1f8a13bc88a8065055e0b1c87d4489805603546fa811309123a0c2a7817f03561e2c3c690971e761e0e877800720b912260e9912b0072027c05e8e510056139c24487671eaa10ec24d850b0abe18cc74444898a2a03546fa90fd022617bc0e9912b0072027c05e8e5114e611040158c3d1882417403280410086092c3c183730f86447c3ed84890eb5447e539843309ce44c423d4783800e00241468783026943f653984332256136c23d911f1b6e034478690fd0285447e539843303a6136c23d912b0072027c05e8e510056138474191330ece3d5488f513389c23a0c06a8df5022629cc21981d309b611ec2f7912b0072027c05e8e5100564174032800922621f8c3f0875f1f8a445414682c7025a06a2898c1d3225600e404f80bd1ca200ac88fc43b0936447a539c02b2256074c01c8e79008a29cc74384812192027c71480bd1ca244be1218edd03ba1d9c3b2800d0f263d5406681f506023dec0794a7394e611fc0e94a739cf244bc72880d51bea17fc00180450056016c89585ef08ba044c82e8f1713f21d9c3b28e831eaa1fc43f3843b09b6111424d89f5098a29b453985110abe2b6a897c1d3225b02f477d512b82e6074a863c031218d3b8e77181f6a2530f3c3d751278aea3f4a892c1950161448e00b80f0a24342ec3094fe9805610ec030849b1fd1447e0e9803902e60294273850b0a22)) (q (ReplayFast.packedGroup 6 0x120c70a8f771c09257e0e5807900f6257c4b3c5e922da38524afc07b00e201e40e5810b0a92259c4f4895f013528d62f4916d1d2127a604d814f0296295c8208dc892cf01c44f48967029e052c51a8a57a07e34ca51ac07100f2031c05280f3003a085c152496792ce28160a4903f1b7527a603d807100f2072c085854912be27a40d883ff0182395a4f4c78b20fa3bcc4b3cd6d018e259631e8e5692bf0fec0d8878b20fa1f2451b895f14ce256c525495f8606257c4ad8a6292bf02940098ef31aa50c0e0f9839c819b1a1c37d86850d061bc437f8e9512ca0c0c066850312ce349c502807b00e2072c70c80f313d2007410b8a6f14b2257c51b4a058df61bc475989671a4e033428085030606042c4b286ff1d2a1a1c34286830cf614746c6811b1c3227a44c2898112e625b404783470b9244340f98777108e3f143cf919f04ad27a60a791a31b19259e066830312ca1bfc37d86f10d0e1a14341867b0c96259c4f48d8c92fb26144bd84c512f927a6015810b011a1dd479d87df00c20114753843d00ca171c75d89db8b5a178a4b3c02b0a02140c36a8eb30216259c70c81cb1e09259e6518ca71d2a066c8d18967017a39dc21683f7233e295c5348a67146a1e2c3c683430b9208fc3e48f3b221a018441f80410f7a0db41cd499f988601824b3c967130225cc4b6895f83e63932066c30312ca1bfc37d86f10d0e1a14341899f019a276c37d86f1133e349c75986830d0a1a1c37f8e9512ca0c0c08580cd12be3864013814f01221dd43bb8f3b1f8a01840228ea713d220e24afcefb1b1a009c04687710eea1e5479d8061000e01147538839030a37540a6895e8f13003c87040cd9a4e042c06687891d2a363470c814f1a4e009c04887751e761ddc7e28eb31c32363469380cb004e018401f82bf016e27a60bc855903551e266c680270216030c73b808d0eea3cec032824304263932066d1a502163a548d1847f007205cc820850b01e6375427380cd1d7243bc0bf87950f1206ac2a98eb2933f0c0c4b286fb0de21a0c33d899f00f628124cfc6fb0de20c0c08d8e1912ca1bfc74a86870cf63bec6c6814f005e02443ba87df005e046c70c8665087a43644cf89c313d20d0c0f985c9221a3ccc18450d98ab23aca7e7c985099e25fa4b3ce9512ce3bd41fb8e76940b17a48b68eba86070c0c0b486870d0a03ba181c6870d0a0c0c077495b85c210b209fc14321b204fa181c6fb0de238644ad86ff1d2a1a1c342867b0daa051c281919b1c9a05cc0ae8d8d1baa00c404887790ee21dd43e687951e761f7c50283031f9d46862418ec38ab21232181c3030062328c653838707ee0fb473b80c11a4e3ebc82e80070082010c761812f0f7a068c41f910d1449281601880910ef21f3436a839d07ee39dc50280c11a4d28167a88ec3140e133c502519b92ca1a1c3428683232700f40789123803a085a82dc5530919256e37d86f112b6276e77d8d8c92cf11fc74a8ef50076027c0b68161085a37541c0905a92bf0114753883902f2063409884e11d71256e37886850df61a1c37f919312ca1a0c077815d1baa00bc04587710f2a276c693912301e200f47268ec312b6257c0f98966a2473a5400b80cd016205e41b7812ea0d3119c09849db806a448c04049658dfe1bec37886870d0a1a0c33d89db20d23bec37886fb1b1a1bc434286fb0d0e1bfc4ed91930cf61a0c83480ef0a0605a470c8eb30ab23d444b284d313d141a68cd8d27234241a28c9c14701dd41a683480bf1c3141a60cd807d1d2a464c73b842d07ee41a28c9c07d04ea0b7c8c98ebaa34305cc077519b805646843b3907d23354686761919ca33703bc0a3817301163632761c0ef02d2044c70c49db8dfe1bec37886870d0a276c761919a80cf019c3ba4ec39d2a46848d38d8d029e053470c8dd5037213b476151a7a346469605d8e18a347052c8208dd4a343042c693919d0ed63f143b3907d00563a540458d8d01763acc05e8e1908fe042c73b8173233f0fdc0d885490aa6142c2738eb8a33b08e4032519b8df61bc44ed8d270472042c032876720fa00ac77d808d1b19276e37f86fb0de23a5433d807f00f2046c70c8efb1b1a00bc0a78ef30eea1f7c21d89df12f2133c28189daa33305d4077519788fe05dc05251798c6a18c472c404d83ca11d401b804d00452ace8bc8ab50b822aca8cac2932279464e57185c515c94646242918f8a9612328c6c5ad00aa12ec22b518585f60be48c2516ba2d63562818c6f120612c5658a8b130b922aaa791c02b1e4646228c5cf6f0919462601580609343172c4d0518782de1be4286518582de107437c83bea3071e044014f479e8e02428c0c58b104d2ca62a584a9165145fe2d98456936326cc4d884c9136d45f66a885851b112cae37886890a19285e35b91410dba203442d4a1194222cac50984c9142d2cae26684cb165928465948a1109aa2caa8bdc5b314854436336910c905b210c416484f8f8a213a8bcc5cb0b862cd27a5c02f1e9545de23c91758d361a643105173807a03aa548ca6d1522049c58551718ba61ac28b7cdb10c6a371a8b6d16d0b8e172c599516d956a1714558516b89523572841c6351c4518a671f862908fa392431a86311c46420c7254ff98c7a388a314c629028e3fe43ff907d1de611fc6a84ff98c5212340b491629b6f) (ReplayFast.packedGroup 6 0x1bb42508fe295ff16d419e4af780762bda57ec19101a243fa57bc29b01492bae2ae8a6483f700dc0fd4ae986de0a32573c2bf22852b3e007809c9593003c81a4ab98052433a548c75f051929fe23f81610a3929f6189821094df015441e4a6d8b2e163c33141bf816e06fc0594a6988e244aa515c0550b661152163c02b0ffe1ff44008f550fce3cec163843c944b17d423e913b0d9611ea50fc59309020a7c7e947bf8bde0dbc23687bf0f021d7c09a800b22a91fb602284a90fda1112506c7950f4204cc14381791ca127f6015843a93b7155c24649658ad215f42f68ec9040d2576872820692b7011422348038486018a3dec1471455156e08484ba8a83164c308444d81760fd60c6883887df044c4ae437f9ea6022a1a5d129051904fe2348289051a0abc16483cf016e1ebc0bc8349035d015e02b90da81f7058488f40c19ce6276c73040718dfe1bec34380cd00e2193c34280fb02d203bc1a5837f022e04740dc81c90aae030427385410a86295c328864900aa04fa1bfc0c312c90d2e03886850d0e05a4077811b0dfe0fbc044834b00e21a14343816901de045c0dc81c90cf61bfc37d80cd01f60fbc1bf80c109ce05442a18dc920e605345308a65070e296a1bfc0c302d20dfc73484e702a20fe46e48f4b029a133c53443ef8df603341f783f50aae35fa1fac6fb00e205a4342868701f603bc1f786ff1ada06e40e48117023a194432786490182139c0a88d330a82150c52b90731522113409fcfa5016e0b0419e40c18d0e1a1433d864f097604fc060839316022bf42628afe87df02ec038437f8aae153475540c1963a2c642628b1a80e31bec06680c100e1067602280608307010c3de40c18ab6155c706407180e203ec06686870df61a1434186f10dfe19ec0c1819d06fe05cc0608e2f0f1a464c4ad82df162a200a060cdfb03da0fbc0608b1487df37ec1f780c18182044c68443ef885a0ab456a419d8cf61bfc34186850df61a1c06680fb00e21bc40c183ef033a0fd44ad8803963a134c58c43f58cf61bfc34186850df6033407d80710de2060c1fa819c8f1b00f4846821887eb2ba42698ae687df051c1fd8a6d02e605746a283f507de423a1fac3eb158e2ba4575838720e62b321f7c2df232637841f781f30e6e2c021f7c73715710676512819d0e6e28320cec95b13f9060e0ae81730306042c1bf8147033a0fbc1fd8e131a8a3bcc83e87ff07e90fbe0a383ef1de61ddc83e8fc50ffe06c470983f594de38321f7c1471a8a361469981b10f161e3484b8f3b21de001c0609189197906762168a6d162201ec065418382160dfc0a38183033a06c43c58fc520fa200c77983ef07e9257e04b82a887df0fbc31e81731ac10fd60b98d7e87df12342418637017a03046bb8d890b5a01542f18a1f08ad067608581471b3605cc6a28ef30ee21dd483e87951e761ffc70683ef018233848c4803f000e1234233813102f206721f7c63d1bdd060e28a814707ea0fec1fc83ef1b3637bc0b98d451de641f43ff87751e761dc43ca810b1c1a03040c18ce12312001c834848c83072fa45f680c119c24624020804303050dfe0a38dfb02e635b477987750eee3cec7e281b103562c540bc80c11a12462401f819d857e02da038c0fb019a1a1c37d86850de21bfc077810b00e2142c27384ed033a37ec7468dbb0aaa05fc09f81491ada0dfc0d78fc5100629bc04d437f92be37ea0cec6870cf629f40ce837f14fe1cdc57a895b158d29fe3258393071a29fc582905916220ccc1918a8d80f6048a53fc95b228a2b321bfcb0107262c744ad8ae8833b1a1c33d864b0e6a06741bf873b15ed0dfe4ad8ac8833b0e4c1c6819d12b64514567419d960e0dfc78f8a8d164a067428f8e1294fb04fc2ad854d1c2529de531895b148929b61fd8c42827f1a1433d864f150229dc51784c514f901c637f86f10d061a1437d8687019a03ec33d80ef08fe11c4085864b0cca01c406582c5027e29b47bb903f0f161e3483e8f3b1de632f46bf91890aba010c53f8ca700c940fe1fd810b0ab606c27bbcce11c1a3514779908f0eea3cec03291890086155c653ca8114b60d1c2e481f3049e44c41844a6d94da35140a68d9b1e1a03446534a6d87f6052c0a78d7f1a6615747868fb102f236140d78485140b3f14401848c827f37ec04d8d6d14da05245028dbb002204fa653c143194706448054a6d8aba3bcc54087771f8a1cdc0d8407180f601c407980d1194637ec04d8d6d0aba28145364ca380f6328c6538e0d1a8a366c2ab814d14d9329e1fd8a630296053c6994ca3818210b207dc6870d0a140c07d80ee98870fe46f74b159bf60ffc72b4a6f890a12324f4c43308f5257e1ff80bd1cad03ee33d86ff0de21a0c37d8687019a140c28086d50d0a257c0e589e901f5299e3da8306946b0524779496780aa114a07dc67b0dfe1bc434186fb0d0e033428185010daa1a144af81cb12ce03ec5218a59146a298c533814f02962c542f48d8920823742533cb150bd23a4251ac3fb146929661af842a94af04047e14a4386660c8c09140fb83961b5433d86ff0de21a0c34286fb0d0e0334281850112be0d8c7be833701fa03fc07d80f3007a09e416c80b692cf072c70681cb19c2259c4f4c45d08ca276c2eb8f7d143e290a4b3c1cb021615244b3823900ca3cec400848d0c6e)))) (q (q (q (ReplayFast.packedGroup 6 0x48560b1850ca4270dbc8aa516588fe45928e3c5f5238d2bf62768afc8bf313b42fc50f587f606b215dc049006e3e3a05ac2bb016a0f6c174420f841e43d2908c2f905fa0862857c265061e004a4f8c03f215e2b224f7c9ef0b8227c2892c0512249483e05b801702894836219845f10e5482e23884790c291af602986bca4131a6c34e920780aa115a901c2930b2609a4743801305f2030c90182b705763f7c902c41f04e60bb2901c0c3016602d4173805103163b02833c11b20cd480624184851a1d041e06182bf239e452c2fa8625020e0ba432e84250e3545e614b9178a3ff16040ee8ee2a3fb1a6c22b51fb88b6021285bc47d216d47e623e860f08f214228fbc483058f011416351f5857e17d47f351f381a243428f8cf6f1b7947be24291ed89c21d6a8f5c3130f1a004c8cec10b233916fe3ba8f3b0ee21f9c24380f70b7e256a8e6c265239947a6270817f0265479e17c82fb0781479617f82fb028527ce01e8013043208e400e917301e6042c24d806513e627f28f1c57520d947860c280b0a3bf09ac04051db81a2056c8ed51dd81a2476e01e831301e5476605f8d6ea3af20046de51d58aea286a8e9c1931f6d2bf67db815d15f947462328454a39f063405a51cd8616004a8e5c68b06313f7e7c08fde820f0afc2fa87b310a2189417382e9016a041c1f4835d1d95472634e810906793a1e34d8e86a38f16b43d951c58232419a771c0311dc51f6624387d89e6f0b3479b47ed890e1fb273cc47d1cf1470e015905c9e670d1c79951458e5a45128abc03522ad47060188faea33f00a47d748138526204a744c4811d1141561ed9054a30f16ec8cf4e2f817638ba390c3cd0e4145c633f9170a29b15948c34a41820245320c3c18714811a4e2df8692a16311fc8584af788fe2bda894c3af22512b6e3a48adaa37f04047a6458d8bf61632565c69d15951ab633e86aca3671c0423e82970c2946ae1898012a2f31c043084fa588fa3e928b2c4ed13d13dbe7b7843ca0f70bcc17a828ca0b71c6c3124ecf9d9e18827ecc5610a1529f601e8a7c9f6f05747db4e95808a4622749c48312b53a3e27681630a213a2615080a09d0317d43114e598b02423a6fec54f0952121c2954d6f806a3f623bec77d1d11342e1b386ae8efb35bc6fe81051a161df43ff80bf00923a1482d4e3185463f4a6b7cd6f1cb2041426b8d0a9adf1df43ff8559020a342c31d848d1d26120c8a48e808efb1df48b28d6e8efb04148018d0a820b04146b7877d1bfa38c479e8e949c6304146b7877d1bfa026c8d9800f10a645e227cc4f90889318e246911b0ffd04160828e8898bf036c01141ef89ee11ea082c02b0d86416c08280451d0210cc01f80090efa37f4015818d1d0a02dc06182af1cb20b0c04687790ebe0a2488a85eb1d2a18ec74985ad144a1882082d0270aea1df46fe802b18be11a424284831d1e3a040c6843300aa20c405b8e59055e0b0c160808d0ef21dd43af8f3b0512018c0ed81ef047209347188e93007a085c18785ad004641ec082845698bf409c3be8dfd18c6317c8d5857d22f2424474951aba3561df474a847d1bfa05a424685490a16139c2a58e8ea357126c7a5505ba3223a3a813c02b1ddd36f6242905a907b3afc7f6477d822620f4813877d231120f61f88d6f013600ac2ac843d211e1f7c0a38149100236f48d5848c8efb044c04d855900b620f4232902700ca08e42ba80451d0200fc3be87fb0b5a178c22b91b58d3e46d23bec3f11ade00ac3be502787e2409c6b7483d808a3a0401f809b0ab2044c22984a5107a3a4c2e380650ed620242e284d8907b0114740803f107946d625284d8a1a742a42f450ad807e41727f1c30f024530fe0ee8581187d318623d8c5d886a3f8a1f8ce890ab211fc01591bf091a1ffc4008f551e7627f424d8173216212ac6de83f11d1e139c288805f1d0210cc23d8607236912ae23f817301a213b486990ac87e346fc2468efb0ffe3d544fe802b087a19d4402879110023cec3fe87f718ba3184270817f0fe214ac29680bd0ad6123c35d8e590c8e044c82e84ab00ca06bc021824b07e21f0a8dfc47f090a120c7478e8109ce43748dace95236a3bea8d5c485235546f601f8fe8a37702f442851b98c6a026a8dbc1591f6146d605e9178a3673eb46fe46ab8cfe1aaa6fac4831be905462798150a363200476151af808a428a8d6c7710fce428a8d5cfb11d1d46a6164806281f711fc07d4ee39dc610f2895c49b107541560dd8a5887530ea482a4f33a2563ccc88651a781a204f275fc43300b23afa851c4872145469633786b90c061b6a8d1c677060d467e1118206a3370d443474f378692172c33687371e6d451633385cb0d1d44c63398306a25719b4178512986aa447e3438318a1c31d2c1b08ed88e431c84348c6b70d210f7e1ef8382a1b70f7c3124f5b9eb60f2a3bfc7a10f2a0a2c143846b0efd43662ba908ea19f171c847435b8d020d6c358508d86b61a0418c50698772144282cc2af05d540fe37a82a8a06b1e741274fdb805a3daa7d2c7010c293dde219843514ad3d8e43c80229ea71cf476c4e5186c21d147b14e2f830a41bc7ed4ca787ca020c0429161023e089c19e4c438cfe167258dc36306792c661d8842c95ef05dc57b4b158b623c52583c6ff0cc5060e02081829603143c285847b0dfe) (ReplayFast.packedGroup 6 0x10f46af85750b5a115c8e481130ab206ac0a3803d061e27cc10082a89f0f120c3168d5f0c62358c761802b0ffe1ff47aa87e7238a10f44ad826d0d5240ea4dec63507dd1c8640a881f0d250fbe06c80cb1a8a0fbc6b08cbd1aa6090c3c7863d0c76362415381dd132a26b477182790bbe0d741ab8587067e26dc4d589a70d1e0fdc79f43ef807a358406c8cbd1a8a032c31e863b1b1a362439082c3137a35b415483f71356109c1af83ee937b1e3c0158313137a014489280cf0162361407e8dbd01e21ffc24d8f5513f926f65d5833d0d5226f25e5c5ad240d26f620b820124c21f7c8eb8d848e43358431d81ed01b232f406580b3228600fc6bb8483056211744de42b180560b2415880630ece1d947aa87e7087610f44ad8675040f3b14103881d102d08060ba8313087610f424d8575245e03cc1b1912282333d5492840d982321c845cf8c8b184a03648378c0481b300cc05c8c25191601243178c8304de3e1c8ba8e8708ee11cc28e80a104020362390c11922ae1c846198033017240141578bcb246a491c5fb4bcb986602e434c8697066a0ca4213863122ea30dc23987570ea6140c28e47218c6a00cc05c8653066a1c8491a900b20c229fc5e5506197de0cd41948c5b084e41828abc11906d32ebc31a8b8a82330da408c90031ab504668018118a0933ba483487e282330da408c926c82770fdc0a5922b09a206a208cc36924d604648a4926e82330da45cd8d3f24d635c4937826f023235ec243854f095204ec16182c1209217bc8048fb71a5d04ee69f8d7b0a9e012405b80b30bde402409d8d2ea0131384804921882330da4935926f1736455c01b826f0092021c0fd8119220f14bc05b921d220d455e8ab82c1058649ac1b48b9b245a18cc7dd8d80a2af49ac1b4926f04de2e6c02480b7243a06540cb833d22ae173c31387112101455e1878037042e004c00e82a902ea455a937c62f1af949b66a6926b20df3ba483787e2a4d70da48018d7e8c37085c010847b0c36178a934c0831f0e116a933c5851dc549961ed83b1084d498e2c2857d1bbd4986388855f0ead497e1ca8f32a4bb0ffc2ae81aea4b3120c2428e5ca46b0a6c04e521785fe0be407851b189c2485a1b4d00306d11c86019847f0a3a02840bb82a4813b05c404e4369a46a0da46bb8d4509061c84835c7df23611c861b492351aee1c848355257806a046406780eca0d7351492b8d8524b236f282bc6f90abe1432390c17906d241ac6a98031087a161c2bd843b246a35dc6b08d450c76120c5d48bad20ae0abc05582a710d2156424e848d13661ffc3fe88050f461f9c3fb87911ebe496c2f585f31b0a44ec92a87cf0a6a1404263885d137626e439081aea0af05e41b4906b1aa600c421e857b246a35dc6b08d450c76120c5d48bad20ae36146de87fd0fce1fdc92dcdfd0952137c92a50579ac218ec6c48195032e415c2d7863d0c4e1c446c650579ac2354c31d8d891756098c02480b3006210f42ba833d0c7a363438886a90c4a17a423b84790bf601cc0f5802301a6157c82b411f823e0c348cc52598aa61ff43fb848324b148ce1988198a0d70da46a292351aee120c5d5906b05820b0c919826f0ab212343fe87f72092495c6c29259895248647db8d32a4af494c6b05255888611140008047087a10ec1038675093a3b22929c63d1f763632835c3691ac2351491a8d770906012405b80b302f248cc137921d24a611ac8358d851b7a1ff43fb8dfca4a7120c8358d851b7a1ff48f68d33027704ec2fc506b84de05e45d58195032e064c19e8d330ab212343ff88051eaa1e44915906b1ad948ce1b492331ac1494621e923b8aea492a159c2b105660c7a1b4d2350c6a356469c83691a923ba43ef88012341359e157924486d317bc1b482af247609bc91a86351ab2120c69c8b8905820b0c2ac848d0ffe1ff43d187f10fce136c82486311ac620dc22284a51ace45aa1b4d23b04de48d431a8d59090634e40248559091a1ff440287f70f2218c46b180b7243a05e41b491c508d617ac6fe86250e2235721b4c26f061e047c354836907d6105c0d68d57028e052c8b980d11a5547165c481f1238941ae08f830f006e05d48cc9157093600748358438a38b34ac8f691091ab9056e6de8d5c8287056c0a15049815648b482491c4a49f12a490c524d8012428a912c0fd067904ee17d826f0092489408f9225027604e41879172a497085c10a8313055148ee31a923aa49305fc91552479dd21f8c3af92458bde3d7a921c1f11f6d48d68019234a48318b43188e74a47f18ec70a51c5a38a066291ec10903311a8e24d843881ab116435180d508a948d691a8d61229248ee3168d5ea47348a421982bb1072450c3c7922ca46f126c41e52358c6a4524919c63b1b1148b601b8049032a02ac9165049806e0124055904903e148c600e8210a45f0c4c8cc522da0920cf2915c14b1fed2bfe229845503f612dc57f5229832e0b0c426483d82ba3edc06880f3031e064441e506f806241a62c285ef20d105160c9906f028941a63af879703ee0b247af4f2795aa3c9c56644aba082056423f84ed216241a42555227802e11fc0b08f13014e027a912c1f10b5e4882911c3ff0aaa06b2910c1f101563c5221fc25d087d487e2768510a43b16bc78a521b9f7a347290cc17f09c214aa90bc14b0f7d)) (q (ReplayFast.packedGroup 6 0x15431e863b1c3238542d6845717d62fbc015847f01f627f440287e30fca124c3cb84ef00ca018c08580090072128c0b9812909ce07d4565903281f700e407d47919bc2033424180451dba12343b387651eaa1f9c4fa89fc819b200479d802b0486018c00480650ffe3d544fe87930216126c121802b0f2101c601d818117d62fbc095847f019a0154038863d0c76386470a85ad08ae20145e391911c252f1e02a85ad08ae124c27392290e2212dc0948627087e1654352868d0c35201623f82b1091a121470984e7178d0ac65f58bef0a92152c70984e709621424378812881f711fc24d81730496139c40240718ffe3d544fe849b247e015423f803b17d62fbc2d684571df605cc12584e709622dc40388128819b2bdc6fd81ed1c0a000c0228bc9091a18ec31e85491c2a163415880cd0ece1fa474a84cb2131033623f8beb17de425c3d18f5513fa126c07d8d9b06de0a1c145800b08d604d40a380cc979307b401587ff0ffa20048fb8f550fce3cec4fe843d0cea31620c0c12b0302482431a86970caa192419c83290d3631bc5e482790b4218ec2f18c9c97931a5c19a832900562bdc213863d1952498478b8c968be71f94277901c85670abc7af42838be607d43b18647102a1ed43e182b3060e0db414341818c6a0602125cacb01e603b41ac828283030604125812a978f05cc402c55f0a151e460b980f486e30a94858424b900a1e440898559091a11a4125824300ca1d9c3b587a31f8a3d7c15782cb06e1092e3c8863d1b7a11fc723803902e62f1c12548058f2236f431e880500063b0a402c47f02ee156424684831d4220147534bc79c8e3934402c6f903a51e463ff8f5513fa126c85882a5095620143c888011e7611fc0bb863d203a090c1668da71c9a1be40e9850d1c8e15240bf904a8be3090c80e43f198b238e21b8c84d02f206ba0c0c63503010da611c82168513126c8c94181807604ac0158af7030236f431e863b04963ad48588173022615642468003086601542d68457094a2b2c1fe8023093607fc079424b9b7a092c1fb847f0056139c2ac848d000610cc02a922913d23e3c2fe900b02260a242af842d02e62bf46ea836f02962972144d22909ce27a42fe900b08660a247bf84a509620ff47fe849b0de21422144c42d15fa2c141b78dd4849711fc01583f11d1a05cc388855f09ce142c29f849b0226156425283fc83032bdc0f6802b0ffe1ff440088050f463d5479d879113fa10f424d86750c7a0da41fb84ab1882044c2ac905d093a2f2c03281b1035e00240208043055e092c0a58bc71792373c0c0831f050e0a241b885f110293166241804512b6018c62ac23f040d3106255817308fe139c28585490abe3754089814b03610336286850b019a209a5e5c8050f22200479d81130ab241740d7848f807e43e21b4c67509361fdc62a8c59095636ec1b484690bd617c42f98bcb1d1a154c90c848f0ec6205c80f8588979711fc27389e900be39fa1b4c4ab1b7605cc23f91ef1d1a139c28585490abe044c82e83f100120ffc92e828d024e06c2095c12b0c6a2dda095c12b0c6a33820e9c4e703a504ae1b48635025618ec6918dbd1a423bec2ac848d0c7a120c6938d130e223eec2d680ab0c4d04ae67780310ffe3d5421d849b2382348c40287910ffa1fdc5b9847f216205cc0958483090a344c690843300aa16b4273913b08ae144425882a50dfe3ff2095c49b095633448588173007211fc67781dd054a04ac23585eb0ab204b4690817f243237f42528bcb1a2506b62d68456825b139c89d8511003e0ee4079412b89361e8c3f8828d09b604b409585110ab21be40d683ff1a4d0da631a836896eb157c2844b7188fe05cc28849f3803a03ca1b4cb7306d201544f98dbd1a4248a431e863b1a4e348c38885ad0c42189c7ca845708f20b0425b84b102520cf421f85950d4e178a4f9c05516e600ec31e863b1a4e348c2d6845713e6121469092290e2212dc25886210c4e3e5421f91071ffa11e418786a90b2a186a4f9c7ff212e3d5440287910c7a349c02a863b1a4615645b880050b5a115c25287fd0fee2bdc68489f308d617ac31087050e2214a46904b7196e600ec21e843b0aea126c14d8d09107a3344915814b06de47a40bc8fbb1a4127ce3d1828d06d60dbc2fc8cd0853700ec14d8171062616ae079801d04310da6689848323421ffc3fe87e70c7a18ec69385ab000a000422385a506d217ac3108711214634821b4c7a30fe2136c1b445ab8fce3d542418b7516e207b421e843b0cea16ac2f885f30b12205c3b1848f137b11142218047040d16ae7aa843d087619d43f387a3090607b457b8d0907de111c2218009007e0a2414682af06de02dc6688193095234821f7d0e5040d0da657b8d09051a0dac1b78cd102b216aa08cc36901b2032c1f789bd196234e408c8d49005616148f88d5d1dd21f7c40087db0fce1f8c3af89f31ab2359c8a149f38906426424684a50c6215246208d6282330364065878f137a32c469c8b8907de17bc4f9800f0032014402a8d591f0e18b47df8d5f058610fc08c8dbd1aba18c47dd8d62823300ac08c87fe93e71e3c5c480b301620b0c7c38d5913e636f431686311aba357c6b191250b5a10fc388833d08ae188435484b1200b178c2ca8ffc93e705e40158b890ffe20147aa87911de2) (ReplayFast.packedGroup 6 0x343422e84a9123d0a6e8db8ccb0bde2d5c57b87c701361e84574419199b606444ad8d17090e343402a88050f7a10ec3f1875f1a1a01544028acb086600e401181db222a0abc42681090976124c125419196b6336c4ad8d17007617bc14d87db0eb647b426d8ccb2222058423f8af71f6e17e48f980ab0322402c28787090acd0a6e21e843b0aea126c14d882292b7256c5add04919d1256e4ad87e30f9a2d5e57b809b16ae46dc6654b5787ee11fc0a5836f0c660e6c0b98d1d0daa074a4adc43b093611fc27381730a1618cc2af8d1c904712ac04d91b119951fce01e895b245d0c460308063021608e48c9411980e2036465b8d3f005635fc06587f302320364065878f00e2356c65b8d3f00562e7c5cd8d7f1dd23bc421d8d4d1afa126c411912506221dac7e28113007a2d5c9148839107a0cf40bc8d2f040204ec04d4b57807a1174001896312b7080409148239af6121c6b88055228620e42d682c308ae042425d81990cb6476c80585f8862301c406c8cb71afe3bc46be8ee91a9a032c69f8b9f1736044c188411980e2036465b8d3f005635fc06587f300e2046406c8cb7005635fc0658ef1087a35f42c1857910461d9c3b287a30fce256c6b88055228620e42d682af0586115c08485ef051606644aec36b0bf1256e6bd8b99173a35fc84c895b095a1e8c2f7911b12ba137c764482380e2036465b802b1afe10ec24d843d0aea3ba46a68119173e2e6c0658823007e011405980b11ae20b0c40281090332277e01e883c904735ec3c78d3f173e2e6c6bf806100c6042c11c922f2326026c1879243236234ba08cc0d9019601c465b8d3f005635fc08c87f38fc61f943af84ef20ba002401f861b816615a615791148233036406591250f1e01c465b8d3f00562e7c5cd8d7f1dd23bc421e843b1a9a35f42ba803d02260c443b287e70ad248a421f8119067915a665b8d3f022635c422e909912c61314091836713bd0c4601e802b087a15d4892806100ca00fc11c8213a20e046618782010425030601e806300c208e40859193061e441c00c924a80e3036408c80c100e215a4188861b0fe637ac24288231bae3ba44fcc7df1002463a411cdeb007617bc2a5848517a6482424687ff0ffa3d548f689fd246e36423f9c071018215a4188861b00aa00ac40284a5022615641fe87bd893600e412546a787fa126c125c1730495186e92c861b1bce37ac8c785ef17a22f5401587ff0ffa1e8c7aa911b0fce3bc421e84dd09be256c2c185790fe6208c4ae461ba4b21a9c761862d0ffe3d54774861b1c391a9e92c81ed1d86496431687ff0ffa186c7aa8e5d13fa17bc24d91ed095636aa30dc02b0ffe3d5421e88011e761ff43f3804512b63a5403185238d2608840888522862315a406080710622186c02a92090d4e20142588bd316b51a9e02a8805094a12c4904802b08fe139c35387e10fbe3f144008ec30c62122c4fc8fbb0abe05e408983fd0f7a06aa4fccc3516b51a9e7748bf516b5186e30d8de71bae120c77487db0fbe1f9c400909912b612942d28483091a18c42a48df10e222d5a30dc6310c363ba43ef88011d86120c60e8bc71cc5186e3c88e1c862315a4060807113f201545e48805062218b46f6431188fe10cc89d85fb00aa00ec7c792090962139c09484b7245210fc2ca910706221a9c009861b2286213404b853322092f2602a8805096212dc2528055007610cc7c7920908fe139c09485590056044c1fe849b17921a0c5b84bc9807605cc18b80f301de00747be821693f315a4060807108ba27e46f3848317ae03344ed8df1178f3eec0ca8fc893f32bdc5e384831c9e044c0b98fb11b56052c1b789f914be290c50e4bc78f22393c0898559091a1ffc40081730f463cec7d891891b5600249094b579da23dfa2b4c0c100e2335c2b48b5719ca00c42c28bc723e233e25e3c05516b22d7440284b116b711fc2738bc7094604a25abc05516b2335c5ae803b0bde2d5c67c84850aa620142528acb20123afc66281590496124c25d832724852d5e02a8805096e12c4914805516b22d74316863119f633fc2d6843f0e22441c31086a9200915a60388cd7018233d4241856919ca41ac774456999ea120c7618cf509062d5c5ad87ff0ffa3d5488d87e708ba2f2467c90a30952137c00084430c5a10f42b492549793136c23f8af702e633cc7d88cc506de052c4548a5f08f603ee3678380818301c467e802b1bde30bc61980fb022615643c88e6100aa03046de8e6f100a129425883fd09362f1e23f84e702522dc485886ff0549201622984570b5a1192060ccfd1bde03ec3c88e6100aa15640898e2500561ffc4008f551e761fec21e919f00ca15d473982390b5a115c25284d90d3e03023c8c5590056120c76d40fb9bde07b42ac80fb1cc210cc3c88dbd1cde48a46f7847f15ee44ec72b85fd201617e40b98db302960dbc530855f1cee10b41fd8a5c8f2307b42ac80fb1cc210cc01587ff1002425c3d18f551e7627f421e905d093615d40048007053611fc2558e571b66052c877836f1cde0a342f5913a81f7120c07d848c8303052c095c36f23d103ee022848300561ffc3fe880123ee3d543f38f3b13fa10f44ad907700c501c631a8070819b1ffc7aa89fd10023cec3fe87e7090642642638e9480e3060409580711bc2090c06687911c0a))) (q (q (ReplayFast.packedGroup 6 0x41bc6d147cf82ca03aa256c18d016d0c7e11c923a861735fc2f791ed0fb610f42ba8217061608520f1d14b173e2e6c3c78fdf067e00ac5cc8b9d1d0a02c40598d7b02f2061415784870bde34bc27091ed22363c243fc87db0fd2002c0f181e10f0a10f484c81370b0612b418f47c78c3e178a3dec00f0176478206cc0051fba03623d8c5811dc5158e3f590a28a27012422d91d88a0f126c28640d9800a03646b08507090612146ac8d5d031a18b43188d5f1ac616b4379450781b200146b085131aba152c2468d610a2635743ff881b0a0e34aa289c4bd0c62358a13bd0bd04ee419a06cc00501b2144c24184850c6a016c5d78bab1aee361402a8805031a48a425b884d05820cf431e863b1b1a36242b187111f26414a289c6350a251e9e0a080ec8f0705a401e876b81da3afc390c11d02820b0c7c6461d807a3e42302c33d087e3e6c2f1451381b200ac00285131b0a152c24687ff0ffa03347aa87f71aee27f421e849f093a206c69991ed0ad6138402a854b17522eb402d8805094a14a429583d50d761f3c42e863d0609144e0c692528a0f138488d44af85820b0c0c480ab1f263fd40ec87572062141c37284fb0c3a318206cc0d90c6a32f2185c30b05510c7e25790ca832348747c640d98c6a03620c1c11b009202fc094803724d2020421992091072096c15d818b1fbd04a601b812123bd0466113827a81b303646a98031000a430c6c280bf009204643ff87fd0f263d543f391c10876362424d816920ce476408d80ef0472116418081f5249a35da08cd0c32322361206cc00517562ebc038c037017e0124833811b04b609ac9348f811071001606c8071023200140948de9032239a470f81831cca0c7c6d68ee90fc61d7c1f9c5ef03ba2574146431f9dd21f9427787db0f2a00ac18f814b0f050c7e77487e30ebe1e5c2c2802b0bde07740fb924504960a340fc823d048e19cc1b98307056a1ec43dc41839cd2387c77487e30ebe060c6d6819302c23c4c00b8d67016d060e7348e1f03060e141b841839dd21f9427787e30ebe161460f8c230056044c82e8065001217bc12381f922aa092c1b986730306299a0c8c129000a06447328de90056044c2a785131e2e208c72d4191825239a460f8de918460014015847f09ce2bdc04d91b702e636b40a5836f063e41743b38f550876126c28581910abe0fec735431f86de052c0158009000e010402191550f4a1e9c3ef8781087610f409781350936127c24e857902fa13940c8881507e60c7a125c43d104a1812096c46709ca1c842234129800a04b40948e0d0f8e3824015847f15ee092c6cb84ab09362bf421d84330fb637fc3f391ae849738347048af701360dbc270862f1c1605cc23f803b17c22f7c01587bd12ca1d9c3f480612146042c6ff843300aa2014565824b092643143b549659eaa446c21d80030936015412588048f7b00ac004803f008a45546ff87a5100a1f7c7bd824a8ed716347fe8fee8d4f0fe47074129825a00140158965091204a471e81131e2e38cc02a8e3d0a9e144c402412982522bdc04d83f7007200ac0b986a70ece1dac84b8f551f8a10ec24d824b09561ef478b8dbf1047015440246a7822604a457b809b07ee00ac0308823007e01142a785130d4e3edc2558179093606bc807843a8d4f20146df451380721294353412982262bdc04d83f7005605cc3178ea902521d9c3b587c91eaa3f1421d849b095637140a5836f0362144c1cd412982e611fc63b8c7b0072417402f803f1d2e20142c68acb04963c3c24990c5104e04a2411c14b104525960158eab1e2e044c74d805512ca390412180650ece1e4c0b9803903ba07d418088051596092c2498a2f01d525960158f171d3610cc2a78af7013611fc57e8dc912b7052c095900724911ef60bf814b0f7a43ba289c6d50a25208e0bf80610352001c3c5909721dd1ef687981a8825b001409687bd0f8e1ef4002812d236e365c0158af7013617bc1b78823093610ec3f187e50ebe13bc145828d001246a2411c17308fe139c285855f15ad1f1e01590491bb51ef609680050f7a46dc5df8bc1005611fc27387c709361284251843b0fca13bc02f81291b7d1f1e0b984e708fe46dc285855f20511ef6002812d0f7a044c01587c70fc61f943af84ef20ba019400482c922291f1e0b984e708fe1224015843b0936142c2af86331c851ef6002847f09ce3bec0b98af701360fdc0a587bd0fc23f143e3843308f6044c0d881a90a9205e4426861d0a851f1e273845d14c629dc2af81d30a161d042508fbd0a7e06547e147bd95ee026c0928005005610ec24d836f03211e863f3875b12ca111a37fc01d22e512260158ee90b0a0a6e1218488825b0014706829b0f42044c720824300ca1d9c3b58fc50eda3e2423f84e702e604b404d83f702960b3c0d481b1055e05e42a4884d016e44bc28580511e9904b67aa87931c82090c6458c87005607740fa83011ef605cc85884e708fe00e45b8812d01e61bb437f85fb21410a6e14d87a1a36e372214dc1251916321c706847f15ee05cc04d83f702960dbc0c884a10946139c7fe812922761174454419182e6139c23f850b16e2157c788842d14b9001668d8cf719b60644002803119d20a6c68b854f08fe2bdc04d87a119960dbc92491550f461e2a3d0cd171f6e2bf40c78433097e) (ReplayFast.packedGroup 6 0x2dc059817900f612bc8cc80ed1c7a0c3400e8197109509ae0a7825b02f202dc7db82af1f82368a12dc3f7035213447fb413b9c1a16146ed412b800a286c002812b006e03642ba857d0276382c1378f4b03c7001401780890936064404d8be117be022492582a903b60794009830f2486365c816836f01223b348aa413b800a00bc095808d0eee3f143bc87cd1f1215f42ba80d901123d2c24d8603027609bc2f881e28277126c01b8089190631fc379823904d6096c9218dc702920fc404d83f7027640ac16746f3811206440f1c09b029e078a2f8c03704de0642257c48724b504ae06c8005005e383404687750fbe10f406c80051e9600bc046849f09361ddc7e287710fce1e5401b81ed011215d409585b9229209bc74d81910136000c0a783f7137a130c26381b0825715d475786390b8e1714759849b1916321c01b808907de09ac12d92431b9205241f8809b025604ec7148eaa87e348bc0ba807900fe25e21f7c1910552004c1ad8a9a856311e424c8ffc843700f418987f302ea033c07941e381360fdc10d839c83230c4c0ba89f3249504de37c921481b318d400281370322078c017863d011a1de43b887751f121f9c79d87df087a20ec24d867501122bdc06c8e47192e325475c8565229a05a440d84af055a3a346e78d21029a090c52484d100c903662dc90c3031a0ac406c83ef0b5a48a442686f3055e0b047268ca5048605a40a085611e860b3a1f7d0c3056200bc1f8904307dd13961578836895f012405f90bd1f6a02cc09086a9095d078e002813703c60642245c5690959078e31a863d030607b42dc802f011a3d2c3b887750936127c3f38f3b0fbe10f40f1848b00aa48244028acb15ee32543c1448b805e02343ba87df087a41f43ff8f3b0ee21f9c7a5849f091631648c88ea08917348490089e683c707b42dc818d01b20ac462c83ef00aa48a442688050582078a1f7c4bd1d4d0ac625e8d2683c716b43798ca503c5064631a8005032218ec57b8eb4832304dc25e8190826f18d400285f115fe17c400289a51e9600bc046877507de378431e8e190fbe10f42bd87710fce1e5424d808909ce3eec2af87111efe05e40c98d9b026e3db42418ad6826f12945f48bed093616e424581371c0a3e54158413793ea495400384e506ea04da2f8c005005e023483e87ff0eea3cec7a5849b07de26940448dbd0ab23db431e84830be12b864d98ae108b2032a2f8cad71c8e3a848a485f11a412b5e56b80552292032c40288390a660a9c4d943ef934a0014017808d0eea1f7c1f78bef17d618f470c821315ff384c57bc48513cf152c7b64213807a00bc21e857501123eec0ca8197087e492c00c821287df00147a5802f134a02343ba87df087a19d483e87ff0ef21d7c24d85591b7a3db431e848303da02244f383ef1d42325c6e78c9513bd279e044812507de3a8402a91490196201441c914302120f940cc43ef88d216e456b8055229216b40658805107214cc1f789e695af000c56b8ea6934b18d44d24ae9809248a457f49a5934a00140178089011a3d2c83e87ff15d20ab431d8e151b7a3ad457b91d31ba1269600289a524123d2c24d8b5b0c76326c4ef8dd096b700147a5802f011a41f43ff8ae90eee3f1431d8e151d2236f409d8eb51c5206425abc14d029237ea57bc1251c2a3a442ac8dbd07ee0dbc75a81910abe3c9a574c49b0c7638546de8eb503222b5e0ba9056934b001431d8e151d46262e2ac84831ed91ef653387da8747490c6d6431f87ae0e8c3fa430b82d214320eac03d0112286c18f8786833f0aa40b7830b07660752056c051007e003c00b8005005e02343ba87df1e761e3c0448f4b0ee61e1c0308fe909363004602810b01e21ef44d280ad0586262c19e819f06aa26aa4d2c2c9134929de4b28a1a94cf121c8f64a639916321c05f8049217a04a472087a783ba431a1bfc14906fe1e9a4d7c43703ce008a4b2c5850afa38fa412cfbb1c8520566008c0504c5201e40380f08f7b0edc15647a7829243ba28bc85706091246316802f143602347a58f6d0b0615e430087710eb61f9c24884df0a2e20542228443103e011c2d347a58fce3a4a38cc49b103647ac6d9814d1cad1c5e241834e8c0b41f43ff802f24b218141a78de71b7a3972302ccd71b7a33e2185c16f0a1906ce1aa833c832318f431d8eba81b345dc7d440a7894a189c2d28442800b029c06c8005032206cc6e48dad104a00ec7d641b38f7a38ba0c8c0a701b2001440d8d2e814f029c01c80051f5a029e06c8d7f1ab6029c0129049007a3532053c0d91ab635fc053906f1a99029e06c8005014e356c6bf85ef173e2e6c0c88017007e014402980551ae205a451481b30ac2139c38c41919f6a32dc3178d7d00562e7c5cd80b7055e0b041618191086620140f18acb0046076c88a87a50fbe10ec24d81690f4d078e2d6858d0ac2139c25b84b10a861c5c33185950c0906462f78fb5196e35c40228191036735ec27081b2832312f484040a781b235fc002818b031a06246bd84e1014e35ec2f78191007e01546b881b3890e26ba0c8cb9f17361e3c7ef8129196e078c6b88805159605a451440a781b2001405f8cb70056029c05581b3031a35ec0c4818b173e2e6c6ad8d7f0c5e35f421f921d032228a400e8acb061620142438d7092bb026c00187be904b)) (q (ReplayFast.packedGroup 6 0x3d4017808d0eea1f7c316805b0006045430285570ab2033c08740f5800a000c05680f502761dcc57b8ce52186388209dc13b0ee6339209dc7732042047c8a48e22823f1dcc6eb898b1c390476017843d107615d414440f5800603d40c18b5916ba02b4002802f011a2bdc81087750fbe33ec67c82130c6233fa08ac005005e02343ba87df015a40840018f6d0c62120c087925881eb02b400180052042047407a81150ab2012402a8f6d090633d208ecaf719f237ac73685592292045e92c8f6c822b001401780ad011a1dd43ef8a1b0aea3d2c24d9021007a022407a85591eda18c4241810f086648247c78115043648bc0c880792471045600280892452474c1548a1d241202b43188003000a04548a4821319fd0456920916f1caa157c844410f8006001460e8c1b1cbe084c73140f5800a40840018cd71bda033c8a48de6819f02b40028003204237b45e98bd7005e023483e87ff0eea1f7c24189db042637c2056c003000a02b43b98e1e818313f41df40ad807a02b40018005005e02247a5808d1436408424d87790ee21dd42ba8e670ebe1f9c79d87df018205a440d812d1b5a033c72d80d922aa44541b782af0136450c05b81b9245d0366017808d0eea3cec09d40cf807a04b424d8c25184200bc02291af01ee3fa41888e650472033c18791068183016c6f480cb20ba017c0048e5b0ad2450a056c0ad0006387c3b98004815b000c67b8c25184200dc002802f011202347a58a1b20421de424d85751cce1d7c137819124960aa404d81db03ca004c8aa830f06de0e8a001c005005e036405680c10006346c0878e410486019c89c8f4b02161de43ba849b0f2e3cec3c38169001203d2087c00501b203040018d1b1916321c056802f007a02347a5877509363cec3ef843d02d215d4096810f100a08dc6458c87097a045475986391d5d043e01787750fbe10f42ba8f3b03da3a6c0229075062207548424003818202b406c8005000600bc08e8055022e12247d58f4b2042286c5ff8c031c7e1de43ba849b093e12742bc875f1e76206c0b48da3100a16b408f817b055e043a0bdc0b7037e062425d84950a1611cc311411f831a18cc412411d805e117408b84891f563d2c71987710eea126c02287e71e76428c03081691c7a042c26984d101de12f42b090a91659045e3b98ce8822b015491484b7095a14bc21f830f023a464a087c5ef222a0a2c00481e106ea0dcc0308647022a043c3e14003823e001406080ad007a05ec7d58f4b0ef2126c3af80030866015490488051f1e2b2c75f802303b61c8407685691fe5000e002817b1f561dd43ef8f3b007a03640568169000604b46328c67022d04b600b91bc822f02b408f800502f63d2c24d80d900063a5c40d8dbf09c2408474c8fab0eea1f7c50d857503c648bc08b812c83c7026c0a6895c825b00f401780890322080412e81e2800702b440d800502f63eac3ba8f3b0ee21f9c06c8a1b0af215d47a5849d093e126c01e811f011246bc07b804518ea31e46e28239047e04b40c880030f4105ee08f80c1015a03640028d1716c62da45b28b67007a00bc0468a1b1e9640843b887750af2126c3ef881b02d2332c0bd8d0d00aa201411bcacb0ed5078e2978f8c82f71f9c24384a914ce17b492a411f800a03640608f4b0936286c2ba80ad031a022401e817b023e10cc02a92092452201442684b71f1e0b042978141061e1e3407781670551047e017808d0eea3cec3b887e71e96126c50d8575023d07561898002823f12f43e584a50c66047c74e417b897a18cc68e413b8012076c0ea411fa132011400183130621030605680d90182047c5318eae823f036405680c11916321c05f8276818302b400280d91436161405f818312ca30046028276815b03640028089023e032c06080ad1a36044c033813b1c81019e1218067227104ee68d802f1f563d2c3ba877709363cec3ef8fc500be086c74d809b107205e40bd40ad800a286c06c811f0b0a0014017808d0eea3cec3bc875f01820224065813b19d2417405680090c3504ee002802f01b2047c04687771f8a1dd43ef80c10112032c7a5849b027620e40bc817b0436026a0bdc14f04b504ee002811f1e96126c017808d0eea1f7c04480cb08ba26b410d82a88183001406c811f0112032c0178cdb1c1a2f7c5f08489011a408450d8f4b1bb61dc43ba8e0b0aea126c3f38f3b007a03046ff8055228620e440282c3021210fc0f140c197c22f7c8d780451c124494060411f800a047c50d412b8eba44e208fc12b009203640028089027609ac6428c89190e322c72085812272161c2bd8eaf0ef21dc43ba87771f121f343f387f70fbe3f148a48e9b1e96126c24e803502f6026c0ba811f24ae14bc05b80b302f212bc7558193032e372419e8263029208dc00e82a701da01ec522417d8a9e493a0bdcc89190a02240a783f704b605e47db8dc902f605f47df82af059e09040f9823b06061f0c1cc86b90c8d09ae002802f01b204ac09d808d0eee3f143ba87df0ee21fdc3f387790ebe16146018c0517fe30042bc89650afa012404482a70bde45247198f4b093609ac04d817524ae047c29780b7061a05e440a84af032e38f2186d1491c6605d46018bff009202dc1868179148a12bc0a48e3d0326368a186c17524ae45247198035180630145ff8c010092) (q (ReplayFast.packedGroup 6 0xc0c1ba848324023eec68a43758436029a181c1790ee600bc046907d0ffe0c0c3b887950ef21d7c0cb821b09064804680819307323322181d1a119cd029e08a813f0276336415f813b0bde120c5a78b4b005e02347b687710c6212442a487e70eb6338c66e84db0e22029c7bf4197a3aa076a09fc115027600bc904805506061dcc15f85ad10a202dc402862702120fa429e8a89033212ec3308ec1143602342ba907d0bc61ffc3548dbd244233aa08aca1b0aea1dcc01782c50b7202340c88375022a41f43ff86311b7a065c13482bf03b6286c2ba802f011a1dd479d845d0bd204fc1f7d0ad016d04fe34f8179005e02343bb8fc50eea1fec79d87790ebe044c2ac91c3203a13647b681ab001200fc02080430d2a053c61c813e87471aa488441979c6a0c4471d87110c4e16bc7dd8bfb17fa065c0ca833d1dfe1aa4930411586ea00bc04682c50b7206443b9813b1bb209a408a439d80a648721ccc14d061d04565ee8bdb005e02343ba8f3b0ee21f9c50d85751e961dcc57b863108ba045470085e50bd23eec0cb8195208d0dd650d857524120154181837504d20c4458a884d0b5a201431385e302120fa429e8a890d5212ec330833c86eb00bc046907d0ffe0c0c6de805524121dd43fd8a1b0aea1dcc188884d0b5a201431384a502120fa429e8c07022615647608f9f09b10c46017808d0eea3cec3bc875f055e445400491c2860701549048a1b0aea1dcc09d830304d20afc58a884d0b5a201431385e302120fa429e8a89033212ec354866103e10c3e1b79155001604ba186c26903b50c0e02a82bf0b5a02dc402862715ee14f46ee42e98e9242a2167c41b05c90af62d686270e8a178a11bc6d707f60e7210dc5591ed9062e50d808d0ef21dd4300875f1e7620dc82e413b89ae062c429803f106206240c280c3057e473c8a1914b0f1e00bc22f813b084a3af41748239043609941478209143a17bc11b809b059e15f4589824b07162c3211bc02f1ec218b4131421b847200bc2f78237043625946d18e331c7a1ef421e421b805e3d843168cec8277062c06182bf2286117c418818522961e3c09d821b057a0bac1748265051e0824186877d143a15f4316903716190af6061841f061e18b46468c8f1fbd086e09d818b01860afc8a1845f10a6003c00b878f1062066c16285ff005e10c415e843d15de1f947e6809104360bac589827f06ae0d941e4833f15f22ccc202866d07263c8210dc1470605062e429803f01860afc8a1878f106217fc017821b084a3af411c826904e6062c7b0823716a5086e06182bf239e450c8a5813b043617f438d86270d3642441778c71191a32645a084830921062e22e818a861f109420f830d993e32847c0418b831606247c08ecb0c92195434b85a10bc10b3e6418c7f1fbd04ee318813b01860afc3c7914b14ee18ac6418c7f1fbe107c13282ea858713840a687be84ef0a3c8e641c18b0a092a09dc71d018604ec13482bf1062135c8a5821b2286473c1758189037617f420f81c1097e1c6c313845d04ee1734508421b81860afc8e7914b22ea0b3c312413b818617fc0178089057e20c44298017001e0b0c2c28ee90fc61f943cb875f1f9a0244186821b02750c0e20c841f06050c360a3920505d21064181c1bb21650b3e848865d0e350b0e3188c051802424215ec5850afa392a159c75f0f2e161409d4289851e0b9213bc5e50bd23a1c2d786af0ca20cf2135c16f077d098e5b78b6d0679096e02b84b708ad090634c862684770c4c37f8a7c846f161477487e30f2e1d7c09dd245027607da10dc419055504760178f57087a04742ba90d2842715d477742018d2e1a643ab41e38136076e14791aa83ab14346218758837f1be43aa41b9857a1c4c313419f8bd2179c2b685a0832300bc38b4183890e0d3a0bdc36f029a1dfc7e8413b8472416208fc2310459045624d802f1bc6381c02280f700c208e42638311089242a481c410f829205fc91140f5805e1424287849b028e3d2206cc4ed02c6143a067c15d09da43a2056c04509f100160ae921e800703640568003019e38947348005005e023457b877920fa39bc3af87ff031a3eec73b89db08d2120c73082b31099036600180ad1cd237bc2ac8005019e38940178089011a3db43bc877508d2120c3af8f3b0fbe39848e08e73229233f4065905d09ca450a067c003015a39a46178c33000a00bc04480cf030633f47a5808d15ee126c3ba8e6f007a3cec3ef818d02d2158421e812d0aea12b425e82c11cee1c842ab819f0e322922067c003015a39a46188c2d000a00bc0448def0ab2023457b8f4b1eda1de43ba87771cde126c241875f1e761f7c7e28e61087a01540678cfd0226417480e80090082010c09f40cf8aea00f46178c3322922ba491c8e7300fa17142e383ee815b033c05680050ee6000c57b8e2101b212f43188e2681b302b400280f50ee6033c0018af71c4218b4711805b0112032c08f8dd71072015440285590a660a9c57040cf819e02b400280f500b6000c017862d1e96023457b849b0ef21d7c0878055100a036408a8e6d0b5a05a488a82af02f5045602a848a821f001405680f5005e02343ba87df1e763d2c57b862d000604542ab84d11d2a043c72e40cf81ea016c0028089019600bc04687790ebe033c8a182af01b24452067c005015a) (ReplayFast.packedGroup 6 0x1da2361c193016d1aa637a91f88d4311f424446958aea47e2319c30d0119186e2738b748c0b02dc16c80b08c0312047c145f1817a17b62408299007202821cdc6d70735093e1a8824e8bcf1be474745aba0fa1ffc8d045698d8636f2297c02d01210ae615c808c8a43235c0f988e0897f040425f42b9a0fa0ae204ec295013913e63f1879703ed13965bf8b7d067912de6b5814b1a8512be2a7915c895b13fc07844918dd21bec3038c6088d7139c23e855f08d5122e07e819889131c0406c446b8dea03d2234c6ed160d11263298f1c826711f47f5400b825e04cc005846b0519106e5ab8dbb029e366a1cdc3fb073510161db80f087e7099412c833c87e3120c24643ed8dea15948fc439986de0dd62338469205d0dce01a925701e60bfc19e434f89ce05a47ec43118aba3db2186c4831a050c0e23c851085db15d429042eb8aea413215cc7ff1d850ad60a390d885171c0423e861684e706a417382ed07b23bfc52c4261a1521abc33e821683c30cf40f082eb046f0f7431241e385560b9a0f0c2b91fc9006626b8018837f106c0df41b38d361a5c2f341a985f20bf41084197887a10ec2ba849b007a0a3c18981750b55064676082e6827f09240fb41159db21abc33f8510819f0be40d940198032033c08a90211a31045681080cf00320afc017813b1c161dcc50d85751c7e02343ba8f3b1e96126c0cb809b022a213402f8e98822b1ddc7e287751e7604ec705877318fa320416281e0819f006408a813f204204ec0178cdf14363d2c046849b20fa1ffc3188dbd1a4a347c38882bf0c4a17ec2398627005e02343b887950ef21d7c2ba8b6f16da06446838fbb019e05e41cc8cce832309dc0ed825915a64424426413f80320454810877319d9045600c82bf20420b14017808d032241f43ff813f0c6236f40d48115109a3a947dd8e9e822b17bc08a803d005e023483e87ff1b7a1ddc7e287751e761dc43ca87790ebe0b1481081911e96126c50d85790b061dcc0bc81e3073208dc74f8c93192220f46e6423782f20e642f7907b058a064c5e1830283c705e41478c4d18a23a2c0c9834f1b7107860bc8302835300bc046907d0ffe04fc6de81150eea3cec3b887950ef21d7c162902103223d2c24d8a1b0aea27c405b91eb02f200f4857921103523a2c74f8c930732060c0f88dcc835305e40c981e107322f140d48dc083c339f462981a9830644220cbc28f23d504fe08a802f011a1dd479d87710f2a1de43af82c5204206447a5849b143615d409d8e03109a05e409f828f1bf20e646cc819303172bdc708413f827e21320c1c05504b216d43ee413f82f22f9c5f2803d215e47ac6fc83991b32034475f81f0822b00bc046907d0ffe0b148108191143615e42c187730276498c6068c091c6e36f472285ef057e21340bc8193069e369200ec03d0626076c53e801d03ce3c2c07940a788360f0a00cc115014e0afc0c1884d1a1a04ec66d813f19d217bc13480191a2e00bc0cb809b029e02443b88a671f6e332a0c1c179022a029c09d8cdb027e33a4134802f007a065c04d814f01221de43b887750ebe1e543ef83990876332c24d80d102ba063c0768fe301e504fe0178ee90fc61f943af8fcd012205241f98cca8033029c08a8b6516d204ec66d802f0ee633a4134813f030602dc02980510032286c04683010aea1de456487cd051e026c0a782371fda347438a921a83070454053813b19b61dcc6748269005e05e40c98ccb029202443bc87710eea1d7c3ca87df087a15d418781e280330064007802f0422085c1478575013610f40a78f46827f029c08a813b19b61dcc674813f055e17bc134802f143602342ba87790ebe0a2c1b581db212a026c0bd8cca827f0adc1578b6516d200bc0c99109199605240bd809101361dd413b87df214904560538115027e060c017808d0eea3cec1f783110229060e50d857502f216e4162830d0136053c017808d0eee3f143ba8f3b0ee6044c8e1901d030606a4021834907da093c3cc87ad0569060e017818a827f0454017808d0eea3cec3b980a70b7207840c1823904c209cc07b813f109a38ca0c1c5b9014e04540f08773005e02343ba8f3b0306213402f8e32830704543b980a706e638f408a802f011a1dd43fd8a1b0aea1dcc05385b9058a060c71980550b5a20142f181130a9e46d20c1c02f03050dce2f781790ee6300c5ff8a1b0af2160c0c98da3069f0524017808d0eee3f143ba8f3b0ef21d7c7a581132386407424e81a900120104021834922050c0e0a78113238640740d4804100860d241f687ba83c31dcc6018bff005e02343ba8f3b0ef21d7c16282af0bde0a2c88a836b00120784030810d0d420dcc2fc8da2827f3014600817903e244246d18e3d029213847ce411d829206ac797808a822b029c09d811504d204fa08ac13b014e16e4162802f022a37fc022830306ea02343ba834f1e76121c0308e09021611747dd811c86eb16e40cb809b02f204ec162802f011a1de43b8834f0ebe1e5424383991c12064c6cb4303814e04ec09fc7731bb50456053813b0866015415f85ad1f4602dc40287b30c4e3d2c084847915121c441f48773093606645658ddb02ba477487f40a7805e04540538773011a41f43ff86311b7a04fc134826104e62d545a98cf119d61c448848fbc827f045409f80a70c62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb141958321059a1dfc5614783804a0b141958321152a0b2c54c877fa27a0ed4213476b86420cb401282c50cae09e4195832f05f211dc3b58b4d16a6077401890c71182235c46e82630a4207cc2e791f116d618f488c8b788ed723041218171179a0b141958321084e2fe43adc3f711b5195e32b829f0c211c66165886a8caf00ec17e8025058a0cb419082f90432084414085930005184601285eb858a000a293c63518ad12b617d82f91382271c1c789d489132d841218bfa879f0bec17c8a99153e025c4cd4399933607cc4e040f9852200ec07c42ef806605da063c2ef018e3bea177c321065e0be417f817309110af60ba82bc835305645dc40f984d206a2039c4cb09190096039802501f244b45c082ef07322f6c00c8beb09ae2d348e38be5187e00f45e6439989ae2d3400c8beb06e700ac2fa87b30b4a3a4c3b787e885df135c5a68f8f086611dc5ed87b30b4a3a4c84d87e881f301cc26b8025169a0bfc007803f00aa2f6c15f80f9170200645f585f50c46169474987e90fde41f47aa84ef108a051c7f440f9804a01cc02a8bdb057e120c01f800f09ae2d3459f80bd0c022fac3168be501f22f34148906281f300ac32f865105de0bec0f68ee903ba16149238ee30b421f6c4e683cf047a091c3f3800d0f5e03e484c4311891a1fac8d742bd8e02479a012c5eb06e601cc17d85f909ae009415e84ad16850af626b852709ae006415e84e706221e445de8149108a423c7a887790ee241f42ba849b0ebe1e543ff8611091a45e41cc8c3a8c2311f42a4855d0a121bd4638431189ae2d848fa848306222de215ecc6d0f222dca012c2fb0bf2135c19582fd065e0bfc2198055004600f40128019057a0afc426819909ce42d46088c3f193616b4402853d0c4d06c62ac81b0857b135c5b590eb16e5009621982fd05fe0154011803d004a197c3288ba1170a43ac5d585a11dd216143f182bf0f2e18c42f7862d03ee2ec41258ba50472157c38886d5057a1d522f5d12d00e5149e5b5879118d10dce0398373225a0cac19785150332154c24284d70c22195c5a1814909c205fc2a9848509ae0afc4268b610bd61894382852d0a4e203a2f5c5eb14ce1dc4047465789c205fc2a9837f0cae1fb45c94657857e21321bfc02706fe0524003905e8c233db45be4605857e3a02256c79117250dce17d85f883633da4422417785fa0bfc2198f2480e701cc613848502ee15240d8843306e63e3c01c8f6d17110dce02a81b1983601cc0d88b590cc20cbc2608c1b184e2f4c19582fb0bf22eec0cc817f09522a3c4c788b900d506c60398c2702ee15245e982fb0bf22eec0bf84e10fd90696219804f0c09051624080b91e050306279814480e705dc195832105f20bfc2af842f186a0694039810b006a12b4075407380e605dc2a48bd305f617e45dd80c1182a0fec0a5861106e605cc5c481b10a4e1e2a1b9ca6b071e2972060c32d06560c8432b82fb05f205d406083728c230cb419583210cae0be428184fd06e5069619081770abe19443578c35065610bc0398bd3065e2d6409181130c2230540d289610e6e25a2308c2fb05f20fec8088a09141e0e3428189f6834b1c64065407397a619441958321065e0be4039842f186a06945ac86af0246044c503873713fd0696308832b064201cc21781770a922f4c17c875b00d601ec21988f1111e306c0d28483091a1ffc83e8ef301722e223adc073186a0cac190842f05f2270417c865106421abc39b89c480e705dc3b580730eb62d646138bd306560cbc17c878d02261e0c5dd819902fe27ea3adc07316b21d6c065876b17a61dfc3c68c270ca20c84330832f05f212ec0898a03140212a42628c1b140e015435885d308ad1e36190832f02451dfe17c90410efd01ce3ad878d00e6184630882f911e501ce03d8073242d1e363b58c270eb605dc5e9832b065e0be43c18bbb033205fc459806b15151e0e27f87208eff309c5e9832b065e0be45dd819902fe2a2a3b5c55f02ed01ae03580731f1d1d6e0bb82fb0abe17e46138bd306560cbc17c8bbb033205fc4c6417797a605dc3ad876b0ab20cac190842717122f4c3bf83b113651dfe4bf81490e422eea3b5cbd302ee1dac60a82fb05f215643bf86d502ea0efa3bfc9eb0df21c0461a8631185d1dae5e9875b02ee0bec17c83850ed6271c4e089d1071e15744d589d5207e30d23b5cbd302ee156417d82f913960e1c4e1476985f60be44ba8973070e25da3adc1771df51c66190832f05f20bfc0b8848980720e2609180ea82ef0e245e9832d06560c8432b82f902ee2e24065800308fa12245dd81491ea2126c0ba837282ef2f4c2ac838902ee11fc38c8721185e1d6c273850f0df218c461a475b97762f4c195832105fa0cbc17c82ff184e06640bf88bb007203ac011806902451c8627691e48e3305dc38082a123cd0e265e98559182a0cac190842705f60be41c48af5160a24441c68a650e322b521c4c2fd05f60be417f838915e6240c1c98a61159a025c06580350092008a1c4c2f9070e0e245638a5b11ee1c6604b80cb0c230124302c0351f1d0de623e91210df61842132c591216d096602a920904b20994302414381a20de40a14605a212181238bc17920311c5634586628e2705d428846a38aea1a8a37fc59123011bce05e809d80720272376c5750b4a) (ReplayFast.packedGroup 6 0x24c10c412b96b203040958593143e2e2433b82390056009457b8f4b1ec2309c24d803f0c3a0d3a095cb5900560304328832d06420a0423286b11852195c8b682131711030632f8651065a0c8413c87210256030417f859f08ca1ac48b68c2885ff17d401585ad0c4218447d080250ca20c8438886af0f8e15d421e87e51f9a02342268b8885db05a40e940c18e4204ac190832d04f218f417684650056009432e865106560c842fa8fa10b5a188406086af0e361f1c2ba843d0fca3f34046844d17610bb631d863d004a198419782ed05fe304c2fa84510b5a446425d42ff8056090c17f857521f50bfe2d685e485db197c328832105f60be42cf86b11816090c5508aa7133a2ac455a8587068e1a3c42087b723460e1c1c68aab038a28da095c321065a09e432f86510cc20cbc22e8fc30256167c358916d1852302c6358243090603345568ab509921232095c321065a09e4012876b02562e2460d82ed05fe3a523bfc5f5227504ae3b58321065a09e4012812b05da3b7474a8b8505ff042c17f42ed80561d9c3b28f550fce10f41768e9282570c84196827902562e4c05d899c8ed719841978fc300560c841968279011a3d2c3b887750fce1f7c21e85750bca16947498bfb0256306c03384c715591da605d91428e432d6431e863b16f21c845b080250cc20cbc22e8fc308fa05a437a85651ee62ca45b542ff85f20bfc01c87ce8e430c84197832b065a098c060c5f5018119de17e82f9007a085a32bc2fd05f200ec14f82108c231984306c32f231912b601a84ac8c0f055c39045278bea11f489d44ad804a0be417f811b02d203aa244c2fd05f2164c889436984f60202177c4d7000506360128003031a12142718c94831b0bbc5d58003004a0da40a38ef320fa1ffc2468489031a152c64a4489800620c4012439985f60be420c828f07750da61778bab004a0be417f8f4b093603cc007885285df00942f58c2f056b032477d410585f60be414a810480d70bec17f806a82ab17042e589a2827b120c7fd412b8912306a082c419077501ae0aa813c804b0094162806b0005025603a806d004501ae012863d00d60b1419585f5012a0c8417d82f9020a10bc5d8847d0e02183c15a83be820b01ac01285f50c7a18ec08280c100d61bdc2fa82ef012a0094162832108fa3e94307829d0aea04ac2418177170a00c48f88ba10e223eec2af81d324ca1d520bbc02f211e02340a39166825702545c98bfb005e04aa082c65f0ca2327c37b847d1f4a183c14e859e81831984197861080d70094162832b0642109c04a806b054605dc1cc8105004a0bbc1fb8095058a0bec5c9814f011e41f43ff83690196271c6de836f18d203045de4399804a05dc04a82c500d60a8c1958321084e0da401282ef02ee0fdc04a82c500d60a8c0f6832b0642109c17d82f9019621c425689c1138e182c303860d13a619dc1c6836f004a18f404a83990dea2ec21ccc08f0ee21dd483e87e71e761ffc012863b05de17fc6de839901ee31547494399968e3b7c5b54369804a0bbc1fb82fd05f60be401b82bb10e223c447f838f1232182c10b807d121505de04a8025058a01ac15182ef171a0e641b4803702ed0e665af8527073230ea293c095171a009c7b382ee8733025401282c500d60416151843300aa00f47c7406b812a01ac5c68025012a0bbc03582c506560c842138661065e0e640658b5f13563eac1ff8775020a3cec2938c3b0bea18ec62786118b5a44648c64527859a03da1ccc2ef034a0da64c58c3a80d7009404a82ef058a0cac190842707ee26ac46d80cb00d62b42177c2ef012a2e0457b8f4b17c6126c23e81750e02139c28842ef812a2e040128bd905de0fe45f88af708d62f8a177c095004a0b141778369006a032a1b4c2ef17b20094162832b0642109c19682f9095a26ac30589d3006a00f413c839917990bbe17e82ff05de008c04a8b8117b20da41e7c2fb029a17e45da4369812a2e040128bd9011e1dd479d803f058a0cac190842705fa0be402480cb169a12b44d5802700c6182c1b482a285df02540128bd9058a0cac190842705fa0bec17c88db10e223c447f80cb071e2464485860b00fa3ce204ac09505de00cc01282c506560c84330832f05f60be4308804901723e3c744886f10da109c438838717b230ec1ff877d1f86156443b88790952157c62341a987ee21c204ac0250352025415085ea812b06a404a8321065a0094162865704f2197c32882f9079e2d4c4ca89a703e626d429385a0879f06a404a8321065a0094162865704f20f3c3b4852780723a221e7c243132906a60128657012a1dac162832b0642109c19682790352149c1e782430ed318d460843cf85f60be44cb8999070e0f3a0d4c0250cae02543b582c506560c84213832d04f212040d48bd917f2090c0ee8ee3133615d41ff81050b4717d42d141a9804a195c04a876b06420cb4162827905f60be40d483f7179a090c4cb8387133106a60128657012a1dac162832b0642109c196827905f60be44e089c713360e341b7824303521da23b5c2c506560c84213832d04f2197c32882f9169a2d4c5af83f713560e6425689d30153182c2d040958152025c04a838986420cbc17c82ff071102a601282c506420cb432b827905fa0bfc308848100723e143b58023015200943c182c9004a)) (q (ReplayFast.packedGroup 6 0x7d423d813d017a394c04d8c4b188e13a431e877d202e09962c5826483eb17b42fa8e8c81ef3414013808d1a0a009c2f68e8d1896311c3ba87df03ea38ac07b847d087a15d4826909f1ca6093474540f79a0a1dd479d80f71cf607d471587df004e17b47468c4b188e10f42ba85f520da079e0f385b3071907d66828717008a39ec020804300121dd43ef87790ebe1e5c01385ed1d1a04f46228c49087610f48cf86750af63a2c39080c31ca6090c03381f51f420d14157849d05063d7a390c0890bda3a3409e91c701951c5e3ba8f3b1a0a009c09e87870486394c061905d1bed1aee37a920b03a5197605e80028bdb17b46b4813d013602f432e45ed813618d400c8e52827b17b409e465d8c6a394a2f6c47d1d1a11fc1598d688323214402882bf016a0642159c019000506364288055187904f6159818d1a0a17b46b48e53004e026c04687710fce17d442882bf007e015409e8e7a8bdb063472985ed056706347298d0501363a34318877d005600646b48ef51c563ba43f182b31896311c428878f2215063604d818d0c6a3a3232bcedd0ece1d9479d8f550fce200421d9099098612320c6cd05013618f43be85f50c3a35a477e8e2b031a18a62ba90168c3b475480b460b8c763a2a2ebc483133d162614f86128b0f188476786ca87ff0ffc3be456b8a663f5a2b1cadd15ca131456f452d82ce03c2253c32f0cc212ea0c3d17d0afa16046a9411d823a38fa0a1c4ed02ba142a08ec1431c8a152c08e8c09181a061c6d284e1091a1ffc3fe907d1eaa1fc43f387f70ac6428c71b80550b0e14b429586bb094a129c4b3846505de17fc2b5802f200635422b5c43b087a127c2b58ff08b0f050c722817902fe02c46ef80bb1f6a35447d58cec8ac7050c72281871b4a04742a5848d0ffe41f401f80010ac605e40bf80b11bbe02ec0468d508ac730240a18e450a96047424687ff1eaa000421d849d087a061c6d284e10fe2303424f856b007e1ff43fb852d0a561aec25284a90ec638dc40b88050b1213962ff82ee85db158c2464187830e392431a8e2305da135c67642ed830e39243188e4b028639142a5811d091a1ffc7aa805b05da10cc276862901a2057487b90ff0df2001424d89fc830f13b4314818721ba0bb667681431c8a152c08e83111c6d061e0a18e450a9604740c3915283a71bd48604187817229fa0a8c0c3057e3af20a1c11d030e050c71180c3017a135c71f8ddf1aa233b401390010286388c0c380c3017a377c15f84d719da38fc6a8803f008a02dc71b81931b4a05242ac88451e5e13920a1c5871c7e050c83e87ff023a12340a1907d0ffe047431489db0ab2392c6ef86f505d9050e0a18187005e00ac6a880b919d9050e0a18d5102e6074c37a815083a718a40e98151a162392c71f82991ff1050e2738629181e302c045814702a2377c0a781491c5a369486a87010286317400284a121cd05460a3862902a23dcc3808e2c89e70a8486644ada16205cc2564107820e1fe20c3c629030e051c2798f031aa113ce0c384f31bbe05246d2814720e113ce0c381470c523dcc0a88e2d0e02182c7244151829a05420c3c1871df635420c3c5d71c4613cc7248e3f011e1dc43ca87790ebe061c6d286311c961c442af8fbd02f20c3c0df8e2c830f13cc047907d0ffe392471f811d091a18c4725818722c5182e2eb80191c4513ce31485f509e6436430744f38c1618a46078c0b0c3a369427984908c3b182c2eb8e23052e38b4314812506de3c44437877e8c1718a4434877e82a305446d245f78866116c43945d79c7e182c2eb85f50bee1846219845a8bef139c314847a8baf161c31488730efd161e3058e3e823b04742c344e5857e1c5c426411d8bee377c71f84e500aa15642eb8e2309ae214415f8ced017a21340898d5102f2064c013811d1b49175e71f85d70c1718d472445f79c7e139402a85d71c92214c84145d78bae13962728e368baf175c2c3c5871c89175e21986290efd161e2428e3e89cb120c71f44ad8922143a24bc049016d114611785710b6d01de080844b0246125c2db806f00ee08bc011444d86c219f41f6c74f0d5d0eee397925e87330e641dd8b1d0e562cea1ddc7290e762c921ccc7370e6a1c8c59040ff81fa03fc058438d8bee15ca17fc4e71efe3d3c7dd429b81660f94058426388fa1bd489e418d80620a6c21e41678cfe1aba083c7850f5640ba060c1670731024e19683210cae024c2c982808147063406080a3004a030c32e832b0bea0afc1c6901720b5028e0c680c10aea286c01282fb05f2041c22680a308320a5c1dd40a384c60fb40518b8516fa113417f81dd0aea0bec5c6836f03f226a44ba860b072e273a226c1690049041e196832b06420cbc0838299089a0fb4272444d85fe098c14c8b85052e2e3417d82f906de26fc4e681f30b0226645d289c90bae18121f6c60700490e3615f91ce85ff030c01240a381460092083c1070049098e012812b8526041a009c29304d2164c00940c1831a12b4060812b0c7a18ec13182ff0b26024c5d882fd8bea405a049c2fd05f2024a17fc32d06420a0432b8ba484c704ac31d863d031a12b4060832d06560c8419782ff16f2098c2c980251e96126c1f642ff831a12b406091d51f563d2c3ba849b1e7600f433b919d242d04ae0c684ad0255024e77e829f2192) (ReplayFast.packedGroup 6 0x9fc03685b708661182259c76b0b6e10cc8b6844f08c312cc15c41e381ca03841ac91cb211a036c17c9129063219240f181650ed609c6117857a83c70cc40f18ecb04e210cc2dc8461124616ec49241e38ed608cc23b846f0c1e078c17087990b8a23823ccc8cf0b8e25220f1cf0303c51dae3f78abf0fe22cf22bdc235057113e633782b78c06081a057c3d7056e03840578359084e135c78044f586a20f4a15bc1bb038602be1eb80af1e1a2872057c47509e9014e02982b7015d116606d80e501ce0ae47b188751eee130c43b43f5841e472a17fc35905f20cf411482250573039462f4165845220920a2c57b0ed605140b280f70572379404d82ff090a393c3e5800282cb051415c8de50af60bfc1fa8e4e828b051415c87991bc905160a282b91bca306460a8070828b05940a28d571c3600b411c87a91c9e116472a858109f247023d4c44102ca0ae46f28c19182a1ea422d416580920ae46f2857b1add051615c8de502ca051215cc57b05721dae77d8d56857300bc04d876b05711f662fe847a8e5f16041248ee28af71cbc6ab80b90e5e355c2bd80bb1bc915ee17f8e4f19e600ac04d876b0e5e355c60b865d0ab2044c800848d0012010402187ff10021e8c7aa8f3b13fa10f4032849b093e127485884ab053e36a470d82490af6091c1798e5521560a1a397c72f0112026c06582ff00061dac3e58e4e8e5f1cbc04d44f588e213d23e5cc19182a1f2c07b87d90efa15447b647d98aca1bd4185849b1ee11f2e23e81690866139c3e590d508f612c485d476b8906121472780f70866149c001472f8e5e393c05f87d88e5f02fc6f2848318323054001876b1b520524397908f086e11dc8f1476ba3a61dac6f2483d8dea159a3eccde5013610cc001847d0e5e052457e8da88e5f3bcc83e87ff1b7a149c07b45bf8b7e423a17fc83d0136120c67984410fb2355c425848d0a92276c2a5877d01ee0bfc397484b99e6033404d47d98136033401590930136120c246802b008a018426584d10fb2426241eccf31bca1e4404d48399d9e3baa41bc0490f1e020c042829b01fe2c6a416c2050dbd209611280228e0f15bc01143d38e460f4c34788570e0d205e2f78a90901f11cc88e4145828a000a08ac3610229200e336910d217221023f9c43308c119662b781ea827f00a409f41c180620702325c64b0cb216823f8c5c315791906320868e8fdf172c2e085c515751fae2ea8ad28fbb20bc42f47cd8efa0dbc6e946a183e60472279c17109e513d650e900b01a213d487f45ab86620c8c13c44a3943e378a096c12d1cd50c4612491fe825b0c4400184810fba37c40968e71186a30dc77d90b102e6139c24880b921aa2dc467f84a100563d9c85d89e91cc50c46188847d00050c4618884a31cc50c460968e7106220d3c6f88e6b1ac604b473891d31b6a16ac51a44a3825a39c427390dd00050c4600184a3094204b473884e7186a30dc85d847b094630dc61a812d1ce2139c7358d630866317473186e90906086c07a85611be104b60968d6315ee39aa0accecf144904b61888e6b090a154c3508db51b7a1ff43fb9219094a200479d87ff1eaa41f40ac8e63146a358c01c81730f9a39d48a485ad19fe04b422b47cd9b7a1ffc27084850f9a36f43ff907d1eaa28d48e08d632192389a350c1591cc613b485a80028917290c245415982b21ffc73586a11ac636f4188c7dd1be105663508d63090e1f746f88159017239ac67f8553062105663508d630fba37c484b87eb02e205643be81811b691fae8ac80028fbb3cf400147d99f6620ea350c6a11cd51f5e0138f168d43121c2a586a10bda1f5c67f46a18a9612a424385151be2159c3ec848d1b6a1ffc3fe80d120fa1f9c22280010116051c0a7877d0d42289c73b47d7986a30dc0388fdb1c4d175e02285d68f9f462c4fe44f3890213ca3e6d11b1ced190641686408dc31ccc1c584010fae46922e4c6b90db6213c7ae43bb8b9207cc1dd46df86ae447a321c6df0c861b823dfc1cf084d1ef63368f3f22191eee192833702451ebe121824d02390e762c2811c83a711f40e9425d84ba0e720dac1b524c91cbe2b0872e83cf163c0f3410582d604123d6c0d121ed122601b8488879f053c1e747a1801e489a3ccc0bf20cd150614985408f1b0d448a2456b821215aa3c3c02517bd1e160518c868f0705d4580470ba13a1c2a3b1c47d22650bce17990ca8e4311e488246c98d9211ea098c1310135119e14890b083630614061883882630bbc68487631bf61c843b18dfb05de342400187171ada0afc42681790362119c24280f7032636ec20d88450ee21dd43ca8f3b02621dfe00391c283630bbc68487171ada1d8c6fd81b10ec61c5c6b6841b0e2e35b43b18dfb028e3ec43b5cdb701ed1d8e1778d0900061c5c6b68c5b18ae030c84882bf1d22450c4088e7e8e5f139c8a347218f2239fa38bc65d1df5182e28d80f68bdb121c02282ed8a960bb20fac78f22963f7a06ac04f01a903de04d81f501ee18ec2f641f583ea35a407b809b1d16452473d848309ae394c7b68f4b143618d431e8549093615d474686a90ef917b626b8e52871b098c3be41f5a00603da09ec029100503de04d81f51cf604f407b8d69017637dc3c88d0485070a7c85841f5827a03dc6b480bd1ca6026c30584330bda3a3407b8d690902))) (q (q (ReplayFast.packedGroup 6 0x104410780e107ea039c21681c9092f25fc267897a882307343a6842c841f0fd4070804d1502104438e820f085910461fa81e307b603840f0811f03fe293c5168a870a3e20b427a42238cd219d453d42038a3625ea0ffc1ff03c2088c026820302361d44216420381c2039c1fa81e306b2048c76384110a3907fe1ac820301c20fd40f1833503c202bc07382f90d0242340ff86af1f26048c185806900de25e2111c1e307b6047c0e68359092e048a101c0e107ea047c0f0804d040628fc111850d039a10b438e8a5114a62b642d8c6030fba18fa286c0e70a19088e10180e707ea0384026811f148e28fc1ac8223149e133c52481cd059228c44b780790245088e84681ed06b2039c5288a47114a28fc33882c9146207f415c806d050217545268223056d080e07083f503c6039c5258a47040607342088a4921524142101c3592396080c2d846498bb20d6a2d8c0e7015e0fd407081e3066a07841ac8123061601bc52245738b96466a27aca8714aa28f410f82c9144511c64b8898908e225b44c085c509e914764bd90a91f9d146e2678984896713b4284447192fe25ac28f898888371fc43d4440d8902183a1fac0e7009a078408f83f5039a10b43a68147060618921fac147023e0784073880f0c490fb620d813086170c5c06d80e505f20ae44d7847508ee3ddc23042ffa37204c2139c4710a85099e47b8267132614644c742678a36147c4f241e386b2013421380cf0386073434b869d039210a40738efb0a1a1bd415489b0823f078402680e706b20f642598427039a070c407862080a70d6418c82b90c9a07aa026c35903c6099c3e58359009a0c643248053019e103426b8a4280a74154029404d809a038418590a905fe09cc08f42ff84ce1f2c070804d01ce25ea139c04d01c209cc13384cf05fe09cc02680e11d8e25fa17fc07b12fd09ce18590a906b2039c02680e1062e0bfc13381cd089e209403d807f0572039407381ff03ca09cc34e897c86170d640f1c42503c50bfe4558f77115a131426188b107da22ba08fc267023e083e0e48984823f0d64091807b1309013602680af0bf10136185820f07ea099c02684b7081a072407280db02361fcc08f8c53178a05345d3411f86b2033c17f811f05cd08560f28214841f0d642d8851d2396080c34586bd0d8a194c06d8593028e099c073850d0e06109436f8573041d1b7e23784750a151b1619a814704ce039c1ac81cd104a296415c874d08de11d4288441b88361fba35ec3590b62099c42883f506b20be417383d90d7916c60a380e706b209a436f8275089e143228ec3f505f23a1c28e85e3211a1dec85481e51dfd14761fa826709661f2c17343f5828e099c073835905ba0fd40e6840d14e6143413f811b21c23a1c06785e30b6211721fac3f508de051c13380e706b211fc23e851d0a1a447c0ff82b90ae701bc091451d84ce0d6441282b903fe0aaa1fac14701ce15cc288847505c215cc36282dd028e099c02680e706b20be428684e7089e209428e82b901b612dc0ff83f51d0e42342b3895d0bc51b160a380e7243d1af635e80ce8ae702bc2fc814705c20d6488f8f8b03fe22ec149820d0d0e0b7402680e705f212dc743850b101e11d436288270e0615cc4aec2711dfd22ee1338359104a1d3415c905514b211d47bb83dd10bd158e1b78b0a860711cc1814267809a02bc073835904ce1a1c340868b01c217e41858563117629122b1c50d039a12dc2f4827502451126816809a86173bec17090b084cf0d6418c8267081a0c2c34e8f77019e079415c823108910c2e1ac831904ce109485480e706160a4c2b1444984ce07240dd840d0892189c34d80cf04e2240e23b86248893014c0f0430b86b2099c0e484250376073420680e706161c0c029844891ef27b44f18525132122ee170897890bf151c2b348578d5e43843a7850c896f215c25b8d3090af215c6dc814f1b31215e0a681491bf10ac6158862484cf0d640f1c4d7024501362dc835b0099055651b88a90b8609c4538404d82aa072413381e3009a0c5c42b83591519215e2dc916d1e522aca026c15504ce0d64428916d1566078c18b80db05b616e407382f9009a12662da85f503c21892026c69b0b1e0b6c0e48ac10bea0cc452c8fe71d8e12fc02684991f8e198a428c1c91519213e42785cb0b8228ea427ca3d0b862a12425c615241644d2412c06f089d118624c86d30cc5078634c83dd019d05560aa81e304ce0b9c230820d134207822fdc0db135e0ae421985b682ab0784133815509670f6434d8233019d07860f089b6889f073409141e184ce11840f185b906b20be40ff820d129245b43b5869b04e20ae422785b70bf60782133c1e304ce422c0f1820b05c611841ac82f9081a3b2c4f7446183c60d6417c846104ce12cc2068ecb0fe216e423244b388c212cc0f147f18b76171459a44b384ce422a230c4b308c21f2e03d8ec688c312cc2ba81e30b7211840ff876b0f320ae4037844f08bd1e662ba85c50f3111860f1803d03c615d410a81e508c21f2c52c833504e51fbe699814b1a891f2e2ba82f91dfe1a6c3b5457b803204c2259c57522d911862ba916d0b7209fe08d846483c70d6418c864d211a472c2dc81e309660d6418c864d211a472c2dc82e304fe118403f857b0f532ccc2e08b308af716ec4ee446186b2) (ReplayFast.packedGroup 6 0x2d210ec1ef0be234a20f7c027011a07bc6cb80191b363664013830d238e36520f7cd9703de18b46cd41ef804e02343ba87df08fa07ba0ffc5f5236507be8e0843d05d6363a0e0cca70161067e2328966816b02cc02882e7016a0fca0b2c50103dd04e639e8eea820b0d843a7816681f30f9491240c78cfe342a060c2f900960eac19b833b02823f82056c13906f5025640c87b8807700ec051878501ca02542f88b9a812b00ec051878501ca025404d82970579025601d80a3012a0f3c0a68607177d025601d80a3033e2d94072802b05f602443bc87710eea1d7c3ca87e71e761f7c41d85f9177e05ec1b782af06ea02548a1884d018605e43c3877f025d025601d80a3033e2d9401580ad18c900ee07280950182025401d809b01f2031c07240f981ca04140b2403b812a17fc0e0803b0376300201dc0e50cbe194401d829101f2166490841c1812a0394060c019173502560728025027607040ff8b8501822e343168ba504d2025436b81511761025607280250276067c5a185ef03fe2e14015862d174a09a404a824a83ff0394012813b03762e3431891851761070607282b5004906ee0ee85850bde3ba40e081f90fc60e3c40b419f89ae03920b2c0e502762e6a091c1851061039661080a301b717fc00140d589e6026a067c05523a102be0518c64812b15d433b406f868e1ef2036c4a708ad01a629b86ca809b1b4c62e404b809a0eb41d7850d00d21a2c02683ab075a0ebc1ac82f9039a039c025806f0416035407280db015e02540dd807900da033c288812308de008c217856f1daa166a091c33503fe196401140cf8662097c2174095815e01a403780db01ca082c345804d08ea05942d086550ade033c04a84070b5502be02683af075a0eac073812280df039c034868b009a0eac1d683af06b20c4c057844f00de067c2d084370ade0ae20cfd20b08fa1442057c04d07560ebc1d680690d1602bc073831306063e940cf8430841f11bc30a85a082470c0c7d240d580fe113a025c04d06261d1c20581cd01ce01a434583ab075a0ebc1ac83030abe048c7d2804b0caa1682025c04d075e0eb4181831301b60394034868b06b20be4025882701aa166a0ffcf7703fd02be057874f2151080e1ee871a83ff10dc237884b0b4107a61ee8745085d078e2c28d3682ab0bbc0654069809a0eb41cf83af06b20be405780e70606078c03481ff08ea13a427584e7145e2a7407280db062a215c0f4840b040601fc41285e31d0e008c2b88154840717a476585e083d302bc0e681e903ff01341d780af039a039c1d6851108de078c1ac81ff0abe039406d820f1f52012410180b6841f0f6c107420387b208b20ffc04d075e02bc0e680e7075a01a40f183030ace1d1c205874f01aa1a6c743807f0bc10356026831501b603941cf83af06b20be402580d5097e1182034c0db06b201341d783ad015e073407381ff0d3a3ddc072835b229e0eac0f18303040601a425f8567009e102c116862480d3453c0e683850abe14cc21783c507b201a44dc89b71376199c38f8a168407135c0f141ff83c607fc26b8359009a02bc0e681e30756080c34b8339066a1a6c217855f062609ec3b58c9319062bdc5d341ff815e07340ff83dd03c60d643a3820f89ae10ba0ffc04d062a07fa101c033232d07fe02683af075a02bc0e680e703c60c0c1cf835905f20554072804b07b6102c42f81e989ce159a025c43705f2033c02581e90045078e05781bb839a422a0aac82708c102be02683ad075e143203accb11abe09246a4405388de11dc30b404d809a0d640298331084e07340e48075044a08a422c407586b201340298331084e070c0dd81c9039a10a405780e700ea055488f874103ca039406d91a703c60514101820f04ce07fc7bb80590045083e6d7814d1df635720f1c331084e0794214874b0e8207240e681e303fa008c11a8626840709cc1a741ff8a2a12fc13341fd90d60b2443341e386620ce41188f63045a21d40f0c4cf10fd05561ac804d00a60cc421381c3039a143208fc3d106ed01d603a804d00a60d6419884270392070c0e680e7040625fa03ac07506b2013402983310852109c0e181c9043a02bc073908d1ca21d2c0f6835b023e05543248987130213e44c141558bca29cc522411f83ca0ce411a830a80eb0d6402680530662109c0e1811b0b720d6c0aa884f0fe609c2029c1ff0b720d6c0ff80e101b60fd402680530b720d6413d8f0700ea01b403f81fd00ef22a4011405383fe03841fa811f06b2014c34582232395014e1fa80e103fe213c10785b903c201341ac916d00ee0c6413f864d104a16dc219805280ef0fd407081ff22da213c10781ff0b72036c0f18335023e078402680af01ce0d6413f81cd104a0c5c072835905f20c2c4d7802100ee0ac213fc75104fe10b2107c04d07ea03840ff8359223e047c3438223041e03942dc81fd1e0e01b403f85fb0835083e08f81e307ea03840ff868706b2447c0268411044645b410783db03c21f2c2388984844716e4105884f15821264794420f86b2447c0ff80e107ea039c111820f0cd629e42e5820b1471083e5418a73149d07fe1ac81ff0d0e083c3a586ae841f01340ff841101c20fd40f183db066a047c17c820f09ea3e4c24b8359024601a603480b6892f039c24b451b8b26178a27ac04d03fe)) (q (ReplayFast.packedGroup 6 0x4b2251c0bd00c2046c707847508de007c09684a30542025c3be842d07ee229c0a58dcb21a2143c8e98566894704b408d80611c1e13cc24cc77d085a1d6a24bc46f002a028404f860116311246478838f11fd111646585cb129106a60d4877c8237046c222812c88e3235c46c838f11c911162378015017a3be2208c9171122133448742b988de005405083b1013d046e0338635058a0184012847708ea11bc21b84330236381c75382b908221df4216844507ee21c48368491012e07742ba8919114e0e5c0fc411b823617ac208c0670c760b14030802505721df4216846107ee104408e829f11b5104603082c5004a019c15c842d0efa18ec23083f7121621c423b847508de10dc46d809720da12442e7841107c60c5a230c4a31c2d1166436838710dd1116162806108ee11bc15c8613085a15d415e88da823717ac018806700c2009423b843720da15d421e87df100211bc23a83f10a9212b2033c47722e9018608d80bb088a01840018477025a360431d8d8b00ce164c5d88bb321ad019e030811b086602fc65f802b088a000c6bc8bb3176204b423b846f1aaa3b743b38f5508c210f2030c02f0236005400f843300c2111409684591c7644e405f87790eea34543cb8f3b1e96090c033813d0936042c004880688b311140968061023602fc00185ff08e2390c22c8cf088e3046c05f8445000604b4030808908ee11bc8218b7b16f2286c230c5750c26183c14d82a280c3046c0618061025a000c230863b086617fc0518c73213e3a92230c003025a17fc051811b017e11d42308b7b143615d43b144618bfe07b422cc63b106a286c7a590a70ee2087633a823f0fce0872030c12d03da00bc08d84331d3a02fc001808d1a3a17fc7a59027214e1dc43ba80450cea093411f87e71e760184103900c888b030c08dc445023604b422ac4d72419111608d812d002a006c22882751f31046e237844502363c146c0411b88de3c14222844f0bee11dc21b801500362ecc5d88cbf023635bc04085dd0c6a41b46c6444f8866016c2274445888a1146219844f88ba21ca222c5f7002a006c439811b010221842ef887f09a63d2a21cc92f1262106e21a843309aa132444a8a57125907860f08f628823229c47f83911231102e38f8918880b13c43ec44038fbe20041f841fb8b2635f45d38ba50b1e165c2ba882703f632ec015843d0fbe200420285570a9615646c58d83097a350a0fdc593174e163c2cb8ba5104e35f40fd84031a86156420241fb8b262e9c2c78597174a15d441387ff0ffa3d543f3843d08720004024847d1afa42d47728d7508b6120c0fd84450d621314493440587e242d46ba4403974e2e9403843f58c7a362a1f2c63702590f4618c8ac10c410f3e21b870683ab0d8c0ea433d87b20b6c178c1c91fc10b5e1a88347154503f608080fd0a8d03e61af83d901f20cf40808546846b0b5c11a409585e2025476243098f6e0c221e5c733059a10020d3cb37034e2bec59783cf165e133c0738b26834f2cdc59781a7099e2c9a0d3cb37162e2cbc26a8a1907a219b41a683070f6e1f4c1e581a701c629d21e5cb1707a21ce41a683cb08062a4c1e48af1015627821e8c39314ea13542678a1901c62c9a1dcc3b9105902b61d380ac879f135450c43c583863f821d6c3550756109a1cec05708ad0de687680b6868b0d148984377917222f4266888686b30724769433986aa0eac21442338d3608cc19e43198c4208cc312402388a216dc21b8022845f0cf41f98f15045e084218bc5f50c410c562be839c861b00c40fb430b8bea11f48ba8c5d221d0ace1738ee483a7074c66541d5844e03e20e9c14703a601a40a78cc716922d1c0ea847d0e020acc232830b198600bc89c8f4b22ce126c242851109ce3332185c223053a164c1bc42b383aa0acc66781ff0c763312159c1d50e0200bc5378cc9090645a20eac2b319a1074e0a3830b199e074c3168cd083a7333c31d8cc516922d1c23e830d19a6159421281d30d7639e459586f508f2209c2b681d50c460b540ec430d8c6e333a185cb49168e051c186830b19a60c5431e8cc4862b2d1c5a49090861b3344186813b19890c3631a8cd08617074c37f8e78860704ec09842eb880a03b2173c4e904c90af60ee82cd1dc50ae623b846f05420ae2029c29b053a014a15cc29b0c290ac637186ef18b90a6e37586fd18b909fe01590fa84e700bc38082130c1d07de2c081f684e314e42ad424f843e0b24127426785323e1212fc63b0c5a051430c8130846b0d7411382788463058c76b422381a6088a116c4b108ad08969048bdc844700f40ba8313094203ca0f7c29b033101a60348d9680b301642da845480d307bc6c880690c76366210ec2071d2501a603481ef1b2208746cd406980d2363c5db8bb5213d01a66cb82231b3608946ca843308fa01a47724225844a34a489c907d0ffe088c6cd85f50906276c30e8d9c8453120c254854b0a5508961118d9b090208946ca90dd00d3088c6cd85f50b5a18840f78d91229233041218ecf00aa201403481dd0c523b8a112c2231b3617d40f78d910062400c6608edd0ece18f47aa8d9d0c5210f2111c1ef1b22087631a8d9683df07bc26b8cc083df07bc6948d97176e2ed410e8d9b017a088c6c7862d037636646c982950321088e0f78d29017a2edc5da8291057e) (q (ReplayFast.packedGroup 6 0xb8446e419d8ada046c0ce88f10ce6242c3088ef70bb216e42e988c5122624540f98221056d0676854856c81e7046c0798053033a1cc4488419d81e6046c0d480c70612246c25e890f03962434263889081e706a407981c7018e007c00a81cd01d903ce0d4830908ea10d421980f306660cac1ee83db07ae01342048945121222fc2a18681098223f449f838f0c1503ce07980530e62237a079c19d03520d8421483b1067203ca0cec053002a006c219821104ae148406482dd0386020422e819c842306a423b846f086608441698623158a183c0d4821105ba106413082aa842314b40d490a9042114b620c81a906c242342b881c30a5915c620c81a9211a03ca0d4c1a90e5a014a205c40b038e073c431440b8042005400d801f115e07147b141a98236245c029857103510c260298309081515c60e7887e8a73134c450404d88ee11d419a83d7009911360e7842e88171c8c38f89548613014c2058539018e15c4854859b11f619e4359844d061224a22cdc71f00a50c2677b85d3061115c638f89328613014c38f894b11f623444a8834303e61a4c184881e8a731c7c39489428817046c205805282370fac029811b0a7215c449485d90c2115c629c894b1252184477b85b90ba62344854895106920b3411088fb03e6438a063c015003e031c0b384ff1ec915be1d383e28a8f156c2a341cb839621c22b6c11b00a5156e39d872b128908460108015042208622a3c729123512f621a8433097914e639980528a6f1a2c2d04531886e19f42d040f380a6005400f80eb01e6073406381a884c3008400a836104c10ebe1d78eec846f11dc1ec82368a5b005400f852c8a57180c470452188de005404f82e10149147647285118e5a238a12bc46f002a095a286c521118111163cc84448637005400d843323f6483212bc0a5038a0282128c25706360942280c015003e03c227cc47708de176c30743e187c202da27ac4cd111113c6468872d119d12f629884b8894f253c2e2894689331a643608c5c853719f42cf42118d5a0842109c8eb0e5a23b20d4c1a912821cb44a141a98e621cd44aa419d92421cc4494411b82362464396891682371cdc399895480c321fc396888080a7014c0d4811b0426018414d411b823600bc0ce847708de184c2ba875d106a046e0d4819d023611dc237843717622ecc6c690650c290a6e7598d270f2238620d4c29b003206a214dc1a9033a046c0108015053615d42be85851b16275c6aa429b8236014c65f802b087a1f94277811b0426014c65f802b00c2017c6a341a9833a014c08d80610351084e219811b1af200bc0ce847708de084c09688350eea1f7c00c843d1faa3a9a109c06102360b14029819d0353032c4344053823610cc0d48d79005e135c09680531c7644e43bc821320d23a9a109c4330352018470384d7093231cc638819d08de0a6c89e405380c210cc0d48e07023635e426b8499005e31cc63884a71d4e084c02944a7886606a426b812d094e18bc75244a7886606a40ce80611c0e135c24c802104de29f2187d0970f460c3a005c36f00151266096819d00c212620d4c1a9033a005400f88dd10d23d2c03d849b111603c426990a911c5128e49384c9123d0bae44984d5124d0a5e21a843310fe1354264886114ae21da0d4c11b035234d40308d471b0246842ac87ff1eaa135c177811b17662ec40ce847708ea11bc21b8435052e0bac234817505161a8c28842eb825a046c0308d47033a11dc237877d085a0fdc0a588a70a06185214bc12d02362ecc5d880611a8e11dc23a846f0f061df421683f7122106a608d8bb31762018423b847508de17e48e98fb702ba0f842b387830e1506760d48175023606740d48437086a2ecc5d8846908de11d4288849b086635e40308d471b0246843c887ff197e3d5421d80311aaa0a74177419d906a1dd43ef912b005e20d43ba8f3b094e005400f81a905d6042c0ce847508de10dc21a829716f62de425142978352129c14b883520fa1ffc23a846f05de46846478c8d05361c4a253c43318e631c40d4847508de10dc21a8f4b0936128e2348712852f018425181a9052e000a251c06103522fc45f988350eea1f7c017847708de0a6c852860e852f0a5c00c8e18892f17042e188ce835301840d4802508ee10dc251849717e600bc41a87710eea1f9c3ef843d0aea129c8368002894f01842198e0708ee135c67184bd1d25125e0d484a300c2046c012877d0866053c047907d0ffe129c096842d07ee21c406580030c76019c24b80ab116a13d41f884f11d4913d60d0890b00f6224224bc3f7092e21c2278d09f0545129e26b84a6897b16943d944a7811e1dd43ef802f087a00642ba8061004a12f43c88b7b094d12f623b8437086631cc8368ea6894f11dc21b906d1a4d128e030811b035210cc6a38d790946135c3c88cbe8947046c0d480611a8e1df400a801f025a10b41fb88711216032c03d88910ab224442b391d31a6a052c45384ff121a03c426990a9122d06a6030811b1b0200bc3be8e0f029e02443ba87df0352000c6468c8f08ee10dc8f1843c892f242c03e88c50592239a0d4c11b1b0200bc6468c8f08ea10f400c85750ec63aca08dc1a90cba046c0d48eb308de005405084971dea0a5472181bb0ef9125e00181a98236018470780150946180474484970352) (ReplayFast.packedGroup 6 0x183c5398614812b2204040807f01820d5413a847708ea11bc0fe83d910d20eb41d58a730c1e0b7404a813110de0e4443180e9038e142204ac46f002a28741548153013d020644080610e3a02040da85b910fe21b4037886910da220400d8095071e21bc05680b0836f01fc43382c9110106d603f831a812b2204436839710c5021624b88cd0b96253a040c07f012a06d433e80150036021404085d90b3906d604a920d0bb221ca04ac09500fe008400a821708ee11bc3078275036a070471241b580fe075204ac07f0042005410b847708de183c04a838504ea03041b08e5106121d3c43482a9013e06d40db81d590ce21b40f9887a836f11dc237860f036e070616e8880836f11d42a1801b0042005400f8e4711063d8c092c51f10c9008e23b80150036007c219831900461882060c867059a21c204ac07f002a006c2198451010a116c2ec88810ba6219c436887b05ba21f41a18673012901fe44080c100fe0494434416b95a6113a092c20905b901fe03f80c10bfe09d409282ad10d1049603f80c10bfe09d42378015054a028203fc0c10bfe220421b807f0ca2168416e407f80fe10ac11a822704ea0d7413d8015003604942ee81d50105049644082dd018101fe060888100fe096c16e407f824a03042ff888100c210ac1138275086e1d4c3ac861f07ce05ac17d832f064219441df827b04f216842f0807f097a06dc012819d0b0a11520dbc01b036e02c20b5c1c1064e081409283bd08562204030875307ce1d6406085ff003602c429a816a840b03042ff8275074e21a20e0c42b044e09d413d82791102018425680c10856005400d81c10bba0b72092c0c1041604941db85ff040a09d423780150571083e21b8536841711dc21b82d304161a2c1074125818217fc13a82051df60ab2060c47708de0adc3078615024a03041ab8a72818311bc23b82b711020184060860f04b61d4c09283e3052e049404d8275028a220423b846f056e183c12d80c1054210ac03087530c2a15d425684a7086a006c15180b103aa0c743868f4120f2104412f82bd02390a8617c82fb01460a5c04d41258856220403080c108ee11bc15b860f04b61d4c1f3861f0eb2185425684a70e3a089c13a801b070a02c418e870d024a08e41df82fb03aa21fc436849500dd08e621b843505f21c52092c535054215d411c8015086a15bc092827b04f217747a09161014606747ba8b9a824b0edc20081b7070a018438e832706c60664092841110de0f1c2e4416b84ea0e9c15383bf02be05ac0cc42b790d209d425382b708de00541538171013d0e9e2378015074e0ae604f82a6856f129c13a82a510d10a5e15b8490818310ac1138275094e0d7413d85b9046a0f6444080610e3a11dc237801500360a5c307861509f2177443f8083018221b415c83850742200c35c886e85730f6400a801b01060f141514297844e0d7413d823507b211bc00a801b0982027c15c83c5028e109c041840b0bbe0a5a260c2a710d1129e253820910d112b634b86990ea5129e23b846f0c1e09d400141d588ee006c058917503a912562e08939099a227222ac9491136133449b444f894e16ec2e0894888731afc28b910c84b7176c12d442b803602ca127c439049e134c2688940849f2264127889e883710641edc41b07b624d426a893a8837226444f84c9112d106623a8435086612e47e181090a85102621a843302121302200c6730cce23e21edc4cd099625021e2c46f002a027c15c83c486730a5c7b1431d886a10cc809411b8236018448c430980c20c244ac425b88ee11bc21b825b0cfa082430a859885a714ac472427585a6115413a845085bb180c43d42d3858a219c44082d3059321fc3c685cb107e3d64164844f04a90b26030871d063a0b248a0888285a70b1418d825188a216e443380150036016c04285d90ba621ec43e866f0c0609440f9886910da0b4c0f6908c85a70eac1d2887110de0d241e386e084a3202c12842c9843e0884435861f10f90b06030871d124e2404479838f00dd09561a88254856f0e541c588ee85370d2414d87d504e20adc483825584aa3cd43c64271869209c215bc349063a08841e5838b12090a6e421879d0f1a0954110894e84e30f1c1c583ca84c316e4030871d0b9a248c2d8830484bb0f1c1c5840084b710dc14d41c3865e070a026c3dd0099095e2a48546849f133c20d42378cf20c1a109c5cb049d05f6243817c842300bc21e41e9858209720e6c49504e1018636a80608397120425641c3864e096a0cec26f1029047e239872081e710dc21987ea80c3014c396819d00a60c240e181cb07ba03cc08f821303d210b4217832506ba08440e6805b0006147403082a10195084621b84330b72125c2db894e83d3070c43f8053038606741708510823f070c0ce811f05b621fa08fc1c3033a014c18481cb07ba03cc217835511f20d7c44f842d070a147458c83a11162241c35c83450f6a1f1408f88bd015601820e6c1c3033a014c18481cb07ba03cc217835511f20d7c44f835d09e20cfc21683850592087c12a879b0f6e0d120e5c72d12ad070e0ce836101e6070c11b842a838706741b080f3061211dc1c281c30c223bdc2e985d921521abc33281cb0f6607a20e5c8d312a6253447e8603068602560f9809483870c24495887301e606741b081e90353))))) (q (q (q (ReplayFast.packedGroup 6 0x46fc2844085835201fa03cc3e31201019e494806100461d1402580668047012c01184770c41008e49589210832247c28c84750a7e24a403f847708de019c01185cd1246183c3018eab0996156444981c91c25019e25189208097019c042892700f202541a68353068e242c44988f301ce012c48e8101098a247a04ac92712561c8c02980c100fe025448582e3039e1d341ae89290cce1a3c41f8f5915b223a41ec842711ba0eb41d082c0812b249c495872300a6030421b843507d61d4c04a88410f6e027c1c280c712020bec363811911e61a1c33183350fe9046601080150036007c1c9850300ed031e1c388f30772237204fc8dd077223cc336830680f3019c04289270182027c38e873f0e8e24a44858667069a1a3c42087b7018e01e41ab836311e6224c1ca8344818f01fc16f88dc818310dc21985b90b822b4c492407980ce01fc23b84370866046403c80c115a63c1c11386228183019c03f811900f20214493809f0e8e242c1a6873f1252199c38e8437086a16e434788491e5a031c06085930b2209e478c8227120223a4165825c8183019c0428927013e1cfc49487471216199c1a6871d0b721a3c42087b7018e2374060913f11e5031e4938667069a16e43478847105e031a08cc085124e019c04f874712160d3439f89290cce1c740b5891d023216e43478847105e06d4063c9230c06031a0dac085124e019c04f873f1252199c3a3890b069a1c742dc868f1082203421b84350d123c6448086b907161b6c2ff88dd01820b0208cc9290cce11dc237843708662b4c49285c10d1e20fc423881d1032046449186891e16167c1048614823310cc21b8ad3124a180c8c38ec511d207b408c416b9126134c49340c78b72178430f88e9059618fa04fc07f00a61cdc48582e3039e0d747954085810a24ac3a18061036a24a2042c06706ca021449487491db1021603386d500c21c7c35b825b0e9e248c48586030cde0f348a0885b101a1b62033c067124e021449480610e86008c0338927010a24a4030874f12161d0c49583cd0d6e231c1a4871d013e0f2c3e88f590609027e46380851252019c49380610e9e242c3a1892b0d6e0f3404f88f3059a0e1484688dd041a09842f2409f869219cc1ca8f21079502160338927002a007c56d8749018e0ba40784067918e01fc01080150d3e172c03385e912460214494809f00a61cdc391890b1256073c1ee83af019723cc10b86a0813f1cfc0114085924601843c688491e5a008c3a3890b077609c447988dd12020e941f1406780ce01fc02980610e6e1c8c494890b12561a0c0e783dd09320c8401d82c5085d019e463871d00ce242c3a68747125224ac333878d0d6e20fc4208f59101a2b6404288e8810f0f542928690810b0f6403f82db1252021406d86da810b24a403f81cf08ee11bc01080150036007c1c282f10f7e021c1aa80cb11e6000c1cb8615012e01da033c8c7086e10d4166803b010a24a4341806701c10256347866b09fa2472042c3eb06a21a7c21b84350daa1e342568753108221243db8f2d04e224043668f1904721a24479891d072a08da040c5b9086e10cc328868302d6021203fc08100a6025403f8871013e1cdc43f81b58cf612641908f52813f0204029809510e21cac4414081810201fc23b873f013e1694310409f810201fc3a4809f10fd049617c86870cc5027e04f887d0d3606d40db8125010201fc39f871d086e10d4441886d10ce0f348868f37108e11643cf886905f61b1c1d4866310d61a0c0ea8212836f06d40db869b010201fc39f8477086e10d4312803b0dce21a4092807f07520b4422c8144836f0494040807f0e7e1c7443481b7110621b41e38438836b01fc34d8687086e10d417c80e18dca198a04fc08100fe1cfc2dc802281030254438807f0042005400d801f1ec6027c02986f500fe06d42828875086e10d402986f10dca03844368081070e21bc17d86630d3a1a5c0e38876810301fc37286f10df202020dac07f08ea11bc431850b0d0a06d402986f90dca1bd4070886d072602060408131237200ea070c07f0dca1bc421b843505f2198c34e869707b611d423780e10f8106de03f886f07521c620dac09f10f1054e12b855b1221049604a8870813f025439d88708103008400f801500363d8c03f8475086e10d424c866311063e9c04080f6812b06dc03f812510ea06d40a9846f002a027c23b84370042006c00f84fd1ec602540f9833506564194154886883e706dc03f812510ea1a140a9805308520c841b0849910fe1c9444141b7836e01fa04ac07f002a008400d801f012907861948335084d054e092807f08ee10dc21a82c502a600ec43a86850dca45d43314153858a01fc01d81e10d0a12640a941e1824a21d20e0c685093106d603f81250a0a21d2042c437086a0214222869b00461a0c78d412580fe10dc0108015086a006c00f812500a606d434c86c107ba07847b181c10e6a198c33d887e83c301fc0da915110ee0f7409286c10d3210dc21a81c10cc619ec0e3c4c510fd070603f832100760b1421481b7876621a20dac12502a7014c03f88830e46438443f412580fe008400a801b003e1d343a581e08103020409240958e9a1d2c19c40818a2a1464204887680ff054c040835b012a01fc128888082a702540db40c1841a083a056c47708de) (ReplayFast.packedGroup 6 0x1a24307806f00f6021c030801b00ce1d441ee849b00fe051c7a880a905a6008417182db059e04c41f184708043005401080a9043201fc0e28081082e05c46a9850d11c6237c03e827909aa1eec445408180fe10cc17880811e9a0f6a054c07f05c20ec44af40958046012c037808700c2019c3a883dd0d3201fc23a846f086a10cc2878175038a038c0638c5d0e1e12e41ed4067810e0184037804b004601fc23b847508de1a5c33f874500ce143c0ba815d038a031c7ff8c5c810f012c0118477010e25541b0801b02ce45c43a28620810f008c0378943086a10cc04a893d14ae021a04ac06f004613244a1408789aa228203dc47508de03a4287406f8096008c21a8433020a006c042806f12aa2284266893d097a12e42af830880df012c082801b00de008c346843300fe116c22e807d0b7210d403087470abe12e40438957119e24ec04a885b10ba2034410807b0c8a19bc4a485cf129e08842d3407b80c21d1c4ab86b70e3a0d5417c807b0dba0e1453988e2812b018438e809500fd021e00d8435086601842af84b900fe117403e8085010e027e27a88c8810f199c0258105003610d4219806f00c2157c25c87470e3a1a3418082f9004601fc22d845d00b601f42dc808506a21e3441f8847108220747ac879f101a01ec2ba85cf013e13344518ad9010e22340558376813f24e411082530b4e077c0fc406f8046012c082801b086601fc22e807d010a027c03084010e3a1d1c03788fd111e230c47c86b70ae6133441f88f51eb215ac18283d5116501be011804b020a006c219807f08b6117402d807d013e01843a385b900de02a416282db05c2235447188c1043e0952037c0610e3a1004042806f12ae227c35b83450ec2215436e406f80c21c74219845b0b7201ba054c0230096041400d843300fe027c04281cf070a0e5c0408f4d015213fc45840a98152133427f8884815313fc456409f886601fc22d845d00fa16e40428105039e10d44aa88a111f60b5c266866d127a12f47e184b90612256419383330a2a1c741e988ed05b601bc1c28426812b2b6404388eb015622f203dc06706aa0c2438e807f08ee11d47438c5d0d6a1b4c36c839f05a60b843df404d927a255426688a08097012c0268023012a01ec04f8060812b021400d404b809a008c03f874500c2012c17088e480971d14030893306c20f7403f804b06b2025203dc07b12a9027e3a3824e812b22842688942809b10cc00d845b009a01aa03dc53912650136026807f0046006c04281cf08ee11bc00a801f0c1e18542c882e100ce0eb4078404d803601fc03d804d049d02061939014809b008c00a801f01e21a5c03f847708ea005400f82f90d023174369839f01da07141b0807f0042005400f921701e21a04056908d012a013421382e305c21dea029c5d90035008e04080c10046027c0a98052813f1bd40354095886e17642cc406b80360bbc04f402380460ed403f81c5012a0b1421681e1015201ac06382b0815317ac04ac023076a01fc0e2803b015210b40f08094815310cc054801a818f0c8401d82c5084d008e00d8015003e0214063869701d6008c37290a8818f030400d80850102106a060c01f0a06006c042801509fa03b2054c4d708b9029604280ea8103006c219808103820cbc1908f4d010a3d4c27e83da813f10cc22e408580fe01ee219807a8103006c03f8433010201ee03d845c81031a6436080230a0101e60518c0080ef184400d406b866a0cac158406786560132025c07f089a046a011c437086a049200dc01b1216012c490807f0e76014c011875512560f3403382cd0596231c47488dd07520ee448088f301561afc0638341116e0c140d18f5a80cf012c490801b12161cec02980230eaa1d5c33d8201086e10d401d80e08047006c025892112161cec029847708de10dc21a802312521d64033806b0bfe183c12d867d118e3c641a48901071609743e9880d0c8501ae033801b00962484485873b00a6008c3ac8929086e10d4035825b0cfa166429888c71e3216e42e681ed06922404492825d044240d43ea406b80ce008c00d804b1242242c39d80530eb224a421b8021002a10d4491806b118e0d242e3800300ee249430f88e907921b844808f190d021a94065407780fe11dc2d288dd05aa188a035c0231252180c033801b00962484485873b00a61d6403f80f3124a16ec00182d911d2461c40e882b0c7d019e011801b00962484485873b00a61d642378477058a0b34463825b0c1e000a011c06700760b1401140678036242c02589210e76014c39e8927040210dc21a849905621b9c343808111e601e488688491e5a0e1c17f88288047012c490801b12161cec029873d124e10dc17c82fb06420cb4328803b11e6240416682cb070e231c47488dd0182187c79981ed04f602a42f0401b8096248403f8021002a006c00f8023010a027c1ee874100a6019c17d83210076240421784290c7a06f40e2806b177e22dc0938076813f24ac04280230096248403f872900a61d2c49380a5013e0cac17884d51125029603f846f002a0ed41d986f7083a02940aa409f804624ac025892112061ca4029874b08ee10dc21a809f22ea1b9a04fc07f067a0baa04ac2b10005019e3a0849900a619ec39a8926804724a403080230e8a012c49082eb00ce012c23784750866)) (q (ReplayFast.packedGroup 6 0x2d1423e85f500de021630787010109041607182ee8207038c65e40f3810a1bfc079400588fa0012080c55d0aa6361a002c005107a050a030c01300c2040408e831500ed0186009810500620184080879123421ffc7aa843b093612ac0b9900302050186009802501c6040422d8c9d00c21e44691410182023bea082c025023a03fc177879119dd02e63d091ba810302e404041038072348c6678d1f09e6099c2a98d0712b633ea080c0bd004a000c07fc5f522ea016a07ac55312b501de0188f6f234101ae035812d07f60512006c00d00a5018e022802b0bae3a4c03185230879003e2408299017a003c0c6406b87ee0ffa033d1751dc202b2030c033017220da009c0610026336426b80611bce18ec0308e0300ce01845ee8077004a17d423e909f00d602142c580f38e02183a078c28f059d03b62a58f6a802b005420240eb802a0592074c0150205039e00a8ee481c7005429340e1802a0992068c0150575032e00a90b6818f005451240c1802a3e3a05ac015227502b600a847a8157350c31d8d3880c30184055801901b60182055c06100ee17fc00982ef195901fe1b5836f0bf201a2030c01300fe018405a407f80060186030807f01431c0404fc4831e963db40bb849b0a921a5203fc06100ee35140508077002a17d469c8b83004a18ec6a1847d0e020acc307406180c2004c04f807f016a135c00985f5052611f4131881319c618dc66f407f8006005403f852715ee37aa03fc5f5004a18ec31e8a1b0aea405c03f8e16813f018403b8d450142005403b8d3b0bea11f45c18025213e3b9457e84e909d601a41c08a6d06de405c03b8d391a76351c21683f908b62c0a042c01508fa3b94173808480c3018400980ab013e02b405ac4d719c102b626b8013004a44e43ba87df238201bc66f40ab80c2028603b801309ae32b204fc4d719a9018603b82a3013e01dc050800308fa02a403080688153005457e406183ba01840548d391bda053486787b08153431c31e82631c2d018623e8061224e286a030c47d004a2e0c0308fd281430514098863d0719027e6eb8de10c7a098c6f14077a25a01dc77d4081802a29fc88b804900663ee43c78efd0a4e0664193833b01fe016c1b440778026009405c8cd716a2000c02d863b19bd01ce368838080b700542fa84811dca149c03582e70b52103480b8839062d004e009805b00ee01142418ee90b0a01ca03dc69b0481003e8dd800f017a0644050847322e901de0098081013e01dc04f808100b601ec00983731a862ae430287650b4a1e9204fc08100b600a4009809f00f60094037c5f50c0a45d403740778156351202dc05b010201ec009807701520064055c8111c2902a66a280a58c5a350a03bc07b00ee0a4c012847d209a44f4043c5970b1e1ba418540778026020402d8d371022047202dc08100ee021c03d82690056004c241809f003218c46a3805b091a00645c1802503d20afc05480a51f760e8c93040a997060094207842106f24424052c54b1a81027e3198d44812b44241bc408780ee164c03d847d209901de040807b004a2f3c69b801900ee3782040d12d00f5016e015805b0ffe1ff47aa87e7087a1bb4749407d89ce43f203dc003002601ec03e80810052005469c81ed08fa17d413991390eea1f7c21e8ee50aea02161518a68810300545eb847d004a021409680810aea09fc12482b31bd9021600a85271bd6120c2a880cd091901ce79187db0fbe1f9c4008073213102065eb8483004a405c23c80cd091a15240e5407d80f6004c76e87650fce3a4c2d28f3b10021d9c7aa80290906123400a8549087a10ec2ba849b0d5217d40ac831680f7004c03d807d1a7220446eb8ded17ae009484f407d8506375a03dc01300f618ec03e8d430bea409c31e8575202e385a03ec5ff00fa00942c9863d0bea405c03fcbf3213d01f631d80451a6e20d43b8907f1e960874813407b8c7618f423086f500f60a7c131407b804a2f3c08e85f5081a01862c5806a80a707742f7834b2489004e0308e03002637640298c3f1a79014e0308e0300a6004c6ec919f0fca46ec277803f1dcd01860308d3d00a6004c6ec8bdd004a1dcc70280778c0a01be2d4806b802a17d423e82b320d901860308e0500a6004c6ec802517ba01ac14a81bb1be501860298bdd004a0a6403540539bce01842fa80131bb2379c121863d1c0e18a413f401380a634f403780191c0a004c7018af70c6e38042358e06802701bc0298d3d0032381414982690a82004c15f80dd05ca0f743a083ae80df2f740128de70c76380c84f806680a70094029806700de287c701406f8c76379a035c0bd0321019e70286351bcd018631a8e0480a70afc11280bd052202d2006c2f505ee0032026c22b0ba22b02025c6f508fa03d40bb84790c51008e00a815d09da03443d6847f21fd008600a86cb0d921c6a00fc19906f1006e3d78e6d049a09247104015804611bc23b80150c1e01aa00ac437002a1a2421a801f1e3201dc2dc80230042046c219801b010a11742ee85d90b9e016c3ac84bd0096014c026809f119d014e0108410809b0b3414d404b8046013200fc0770046008408d80530ea500560118021023601dc00d85d90ea60054256870d0471005600f801b010a00540784021804601bc00d804b002a007c03d80a508de11dc011804b012a) (ReplayFast.packedGroup 6 0x11040268b5d028a04b4073909f01c613b427b845f19f2331478885510ac50136000809f0dea17fc0518047000a18ec31e8d2516f6427a00ec28f0039011e27284d70006011c0518001013e1bec002859304de120c220858d1d0e209c7b68f4b0a92126c10d81330025011e00180a300020014220847d0142027c37a8047009a30ac0a2812d00e2039c2fa8013085a03ac27d806b029e2baa026c001013e1bd4051800508820134009863d194201c2026c19b0002027c37a80a100ee033425b8ef30c7a41f43ff81051b7a3ada023c001013e1bd4012c63b07c9000600280f30236036c023804d0002066c0128077088218c4090858d04d20bbc031845d0366029c3c88cb919660afc6de87090ffe425c092810a80c7011c0268001000a07b403b8101197e0fc43ff87fd10023d543f38f3b00c50486000807709ae0482092cfb7194617e208dc04d000201dc00184d70f2232f206dc0db023603ca053c28f02ea088c1898469014d046e22080770002001426b91d30c62066c012804702361e446598cab197e0dbc2ac845d1f76157c1bd8b0a82431e4465d411b8206362c388855f037d040e15f81e904d20a24209840700f60252079c04d0005036e026800100ee000c26b80da808f011c0798102821732e40c08caa8207135c026862d000201dc2418d85197a0b1c6de40f3808e135c316800100ee036e3c88102808f011c026c5f508fa0004002807701b607ec307847d03f641340cd82fd0bea0134216806b004a039c07180eb09da13ec079810b0aa62992085c10b0bea07ec026819b029612dc5c7909e821711f407384ed1a622dfc84f40f39746427c6c140db88fa00040cd8025000a054c043d04d010e4652069c70102ea0a7418983c107860f5c1c140cd88fa020e27680e6809b0a74145404780ee18b408d4001809a011c0008441002601dc31684e302e2360a026c0010882004c0908124808f00042208013000a04ac00082c500760014220801300ee2ebc06182bf10a620c43c7914b00a23e041f990868003036c03b800300020114026804701c6049431d8d82809b01dc001847d014600145c580e7213e13ac2748d5f14da18dc17e812c808f11f42fa80a3000a16342c9860f0dd21bec185403785fa0fd2000c0770006028c2208013000a013400080e301990006002804d006e110400980a3000611f42fa80010b1a164c1378e870c1e1ba437d866301a612840b48fca8003001422080130a9612a4026803703da120c22d83f1024a1ffc3fe8801007e00040238f550fce1fec21e843b088619d410385bd09b2042c05f8082809b01dc00284410026028c0268003168a427c31d8cba819b2e8c038404d971601c4658400580ee001406680f3009a18b46a9404d80ee033407980050882013400981770bea038c6a786371aaa405c2ba8060809b01dc06680f30bea0014220863b0c6e35246aa860502a2013480b4177800a03cc0668077195e135c0b7c63b1a9103ce00280f302d72ae43b38f55233d059631d8cb081e7059400280cd00ee03cc2ff81031972152c20191c082cb03cc26b80cd000a054e2dc80770906110431d8637025a11f42fa85a301ce02d41e884db1aba45ac382854b0a523d141f8411b8c763582079c0cd00ee03cc08d84d71979046e316800481e70334002807702ca18b46b040cd800a204407980cd000a05ac0a984e70c5a046c23e80e682d7464409287ff00021dba08dc4d719dd03ce06680f302ca339408d847d019a11048c887fd01ce1fdc26d84ed0452367c0bc817d1f6a004a079c0cd000a03cc0b2c63b0009048601f8852819b42fc002c0cd0882059400284e302410336066816b02ca01dc2f68d82819b05ac2208165000a04840bb80770906063406689db02dd0636212856102d2030c741417782d60114090844102ca001403b812502e30b1401d8ba3212105be162803b176642420b5c165024205ac03b84d7197505ae2208165000a04840b58077168a0b1401d909082d7135c0904165890611040ac812109ae110422e80c3106a120c22087710eea41f43f387df0ffe20ec1f884c309a227d44ec8963007e3a1425f4155802243420a9c4d719d5051e15f807b21210486090814700ee05946af414780060484241809f0dea04b42ab8f6c824301dc090811d02a604840aa8077028d04860aa8077090600c409081650cae32ea0b2c1650005048631e844102aa001403b800302ca362c5d38635014602fc85e81210846159413181d902de0a8a0b2c07702a5056610d801282ab286c00180770aea11f404f87011c61054e2ff80a30109051e31a8d5282871c0489e412788be2672092c48305d901de38b8173219200e41338089090611047ee8013000a0494163863b1b7a01dc08d412582e6432422080891fba0014009803904ce18ec03b900319c9046e0718e208233038c73640f38c5a389203bc58100ed018e031800280c300ac8f8400580260184002408588fa17d403780e722ea03ca002c55923421ffc7aa80050bfe3ba408d4005a3421ffc7aa87fd0fee1e440428d89023a32ec018843b093604140028d8302fa34c2042c791004a049403b8575010a0462092cd53170e32bc23e80e70dfe021208dc3f110023cec3fe87e70ffe3d541778003195e018e1628062810b0bbc26b847d0bea45d40424119997a))) (q (q (ReplayFast.packedGroup 6 0x3eac7b687710eea15242a887951e7609cc025812d1ba61df409e814d000e1f3409a408180fa17fc051808501c630fc73680b5204d01f60168075a20211f402a82bf238e01d4429884d01ba0fa40cc8109033d01de03b919e80eb0afc073884d0a760372024c53d08ad00ce2c0827e805b135c019802d009203340718083011a01d46d180811c7a28d43bb8fc5021e011e0238e4280eb020c046802f01c601f48a4802d22721de43cb80751d5209140fb40758106012404691390eee3f143ba87df005e033403e9149005a42fc6e3810f00ea3ac2046c049019a00b426b8dad0106052470f807d22923964733408380fa452401684d71a9a35f43d38d5a809301f48a4802d09ae01246ed8de9010634fa024c07d034a0122041ce0b048a07742c080de80fb00b400f8c65010a00b400f8e3303ba3a6426b90c71cb500b603e802c80930334904809e805b007c01680490bfe028c31d8085023901262ff80a309ae38746a480cd1b3e038c71080491bae05242a28dbc8093135c5fb8049010500b626b8033005901f626b8032805b0334046807d014200b48a484d7016644e43ba907d0fbe1ffc7d780e31b7a286c05ac63d0aea0bf475b40b3805a02cc2c08db1146a41f43ff8dbd023102ce84791f10292038c6d740a181c601f4016808d019a44e43ba87df1f5e0282055c1ef016102868a4818b241217fc051809f8092135c041c0bf22963ed485e90b509d607341c1809e80fb038c01880a1011a452406684d70106357c6988d8302fe154c242819b23e201f424685751ad61ffc17e81750e023d542b385070875020e8e087a70fbe200404140a1811a452426b80a1218602aa050c08d2292033426b80ab241217fc051804909ae02fc8a58fb5217a062485a84eb09d20e0c25d809fa16a13a423e85f522fe032c832860f227a1a2c151841504d50236082809f006217fc051801f22721dd43ef8faf010a023204fc01f09ae35642ff80a30c7602146ba408d95ee3a7a043c4850435020e26b815a8103368c0a48d4c80fb281491540778fbe20048c84075a14a0bf2037c12d0c763a92026c63b1c39011e86c82fc806b053472c401f803e17c401a401f806a007c162803b08fa021a00fc0350bea46cc066801e8073155487a401f8002026c00f8d2f1b4600b401a82c50076011c81680910eea3cec26b806f19962ae46e3401f8bea11f405a80010136011c8168039088200d4162803b08fa00042fa82bf0c0a135c073917501ba41cc03a84fb0c1e01345608337064a007a03ac09b08be0dbc52f4047806a110401c804581860afc302878f2296037456082fd018d00e601a82c5007601ba01ac039050600d40008b9b1ab62e7c01c810101a601dc6be403988fa020c01a8001007203946ad8e1f01fe00cc733807100fa03aa01cc47d006a000422085f5008a011c05a803919d2300471e8da301fe047403a80bb0056376c8228767212e060406a40398bea11f401a8045008e02d4000844101ce13ac279809b01020e04121803918ee371407f8088807311040008045006a011c2fa847d016a3cf427980810486039c27484b902e600e41c480ff04fa118c812408986de09f403c408188fa039c275838101362da45b28ccb00b60dbc13e807100f3117c553407584fa01c4093404780022e6c04280a0808b00d402280338066031402480c1010101160008d4d1736021404f4035808e011423e80bf0092452c0738fb5218602cc2758189006a034409480d304661c6c18b4035808a011c01a84410a2500d60248089010a00d40604047888201e422d808d008a11f4044800101ce041427484ed097203cc068804701a6112403a842d0ace3d4458784c3162103ce6ed8e3d095e368a03cc08d008a0224000807901e6040684f808481a711f407384eb05fa163c2cb830a811b44e43ba87df005e10f42ba81ed08fa02242fa80679fa609cc1514045800217d40228cf7011a37a423e80b51cca019c73380cd1b5a28d40a485be811b00040228cf708fa000441a8f4b0ee2126c3f3834f235e3992033c04501ca022403381ed0109019e0008045184a039484f8e1e808b01140f680890002410c41a81010eea1f7c8e080851a31011623e80010bea01140338cdb016a345c06684af1995019e000804519d21104033845f19d211f422085f501ce206c05a84e909d6332c68b84b901a612a404d838106de2c22033cb6516d2427a022c067209e009c022847d000217d405a8ea9235a0232033c0450bfe16e40334101a0862d92079c69b06760cd434b8c05033a146a03cc5ff091201e2033c835214e409c7a587710eea08fc33a87e71e76081c8068e94802b005403340eb8002399c55c8cf681b71cfc77540a7809a1b2a050c001196e35f40b58d4c80fb1d9c3c9830c80eb01f404d407180e201d468c409f8f4e35f203ec06b0d4e37a203bc6391b0101d60388cf7048a33a2038c7af1cce092470f40638f5e01d2026c33115823b3a002cdbd1a4100060008df50009011e23e829d028500160028003058a00ec023800100322ddc2418441106a3db43b887750fce1f7c108804d1a4642440ac404d8906110431b85bb1a4e111c221803f094a214c03e80130aa63482002c04d0002027c37d86e90bfe028c23e8005209a163c185404d8002027c37a85ff014611f40508047000a) (ReplayFast.packedGroup 6 0xac8e984e300d2004c008828f00f2351409883ed106a05ec3bc8771055e1d7c3ca884d02f2002a008c4e30026096402a8001044a00f4273807f02ea0c4c0ed822314fa08ec00e8011079e16540f28a4308d2198c1e183c10d9a0d7c07c80fd045d01fe8e984e300260964000822500d200f401580791a8a04c41f6817b211e0abc2ba884d215e0854884407d89c6004c03c8d451bc230fc0248e1480f3004c00c8049014901de00c81e280eb13848af40538b0a3ba49238f230fc609fc10f80410ebe014a039c2490be5012615f805500922132038c75f0f2a002a037c627031e12ec54484930bce02a202bc559004e015c422406d866e48ca029c24700a501ae2a58d8480cf32f4031c62d1975007e80586cf003d016e3168d8280b318b46ba40578eea1ddc79d8fc50226417424781aa809f032404e40498b5a01243134047801e000a01bc0550b5a213422b862707d248f2016c7970eda0192012c1790fd9007e84e80ac801f003c01685ff003e02bc2fa9175004900ce07d8046804b03fc0804015a412277a007c01f005a17fc05780250dea038c2fa800f002a00dc00a800f08fa413400f802d006501365968b110e4e069a01bc4810b1100ce01b804f006500562ff801f005a02bc012800f0bea163c2cb8609002a17fc00f802d015e00943048056806700cc02640578bea039c05383d0804b003c06980248067396c2a88e5c804b007c0168033006e0094027c6390c7a3a62026ce5b022e3562012ce5b004a397a022c04d008900de0378e9c8067003c23e9194805b003c016803700660cbc33080e3231900ce2d683170d8217d476791750b26079c01981c30e2210fc2f190a90cf61e241168662806717d42d68ecf062e45d42c98fa103ce3bac06d81390e821f1c019826d087e12d41ce4037805a17d4007859308fa183a016c00f005a0344016804f006e003c23e81e70bea41944f484eb09d229b4307402d801e015c23e904d005a015c2fa805908fa016c37d860e80b7003c0f388272169015e00785970aea079c2ff805900b642d402b882680b7003c02c847d03ce17d416291950076419202cc5f522e9015e0498056809b1cc40264011802248c202bc0a31736409c5b2401b88ca016400d404d8e6a1cec591404787c6436c50e4045808a2ce439b8b1e808b1ccc398872d163900861f48020806f1a748fe402d865a00b201ac4bb033d00ce3ac870d204500b619082810ced006e8e4805708a5003e01984f3003e00d400d8c6718ca00cc02d801b003e00d4719802d1a1a3a64124809b18ca00cc24080cd01ce003c6df8073011100d601984810bea437407184e9006a16b418b8ecf0c1a01da01ac03309e6006c04d802d006600d4038827d0bea4594071848121ba01cc01b8da306de2a5c0228a3302963cf46ed404582da011201bc033090243742fa916500e6006c04d802d006a01c413e80370ca2197c63f8bbf0b3e16041b78aa8808b015404b80990f1e02c405580e9021245ec0f54037806605cc24090dd0bea4594039801b013600b401a807104fa00dc2329209090217d45158aa720ca0e4455b403788ca28da01ac2c50076011200dc0330bfe028c07f801b003e00cc01a811d0be2013201ac03309e6006c019802d003e17c401a80631a2100d601985f1006e092431d80330902039c0668073005a09f400d801f028a00d46d540378066120407380cd00e600b400f801b0be209f473e8dc11cbe0dbc1218078806b0dbc03c401b8066038c2ff80a3090217d486e84e9003600d48ba80e105f9006e01984f30036047401985f522ca17fc051804501c618ec0a28e211b3e3cf46eb80319b7a460c0c0401b806613cc019802d003617fc05180450bea4594071803701c617fc05180450c7633e4018858123e23cf466b40379a0e347c6678cfb01ea3cf466f401b806613cc01985ff0146011400d8025003600cc24090dd0bea4594039802d0bfe028c022827d01c6011c1218067017600da033c42d00ce37e470b807f07f22a92033c06b154a18f43e64047828a04b46d88e6d090a15440ee836f091a1ffc84b87a303020a1c6f682af0ed1006e01982fd0aea17fc051804501c63cf400d40458902437407185f5053244f48ba826320ca16cc2c340358bea16b42c3401b805209fc3d78249003647c46f64033806600d46a6847d0bea09cc0198067003e00d47198045023a353470f91011b46026c0a68639008d019e01a8033003e01f4719404b87d23baa01ac01f006600d46328085006600b401a801f1d320c446864035806a01162d68055010a038c036403788ca267201ac033005a00dc65b83111af900ce2ff80a3010a007c019802d006a339c08e804d1a96033402280e31b42004c1bf8e34806b17fc0518085006600dc08e807d02dd00ce2ff80a3010a00b400f80330096344401a80638c7633d201ac02d0066007c0258cb503fe340468880cd006a3322025c5ff0146021401b8033005a32ec03e8164806f00b403a847d0bea286c2ba8066806717fc05180850066007c02583111ae900ce2ff80a3010a012c016807500c600cc6af827f0aea00da025c5ff014602140258485005203b2025c04b003e3eac3ba87df233e038c74f40778bea45d423e80ad018e1bfc17e404b80fa020423e80e709b617fc051808500ee1214880847d0bea)) (q (ReplayFast.packedGroup 6 0x13b48e984d70002006402b81130fae01647db815d0f5a01540bc8805010a3f5c0a7801500e2016c04d80251f46018202ec00f0079002e023800b001e00f4162803b057e01ec019800f23a6135c000805d0032015c089854f0fae01647db805502f220140428fd7029e024a02ec4d7000200ac00582c500760afc03d803323a6013c78b803100aa201425d8fd70cb604dc09240478186061421281570aca075a005c0bd0de6002a01ec2c500d200f40284033864e0ccc0c78378805b07c41bc402580e6467a009c24900590006023801300d6003c000807f0049004e00985ff0e2d008e1ef83e10705000604e800100e2003c02e80470de6026200ec2bf03d209a41448413080e0252000c09d0002004e007805c80030274000801300460074233809880470b140234001813a003c02e81dd004601ac0a790df06d617e40004023801e008c1c281ed06e1008e007805d03ba17bc01180330002052c146875f0ef214bc896806a8047003c02e81ed070a0574011812500d60aac32585850105027600782ee81371be4747861b0331026600c806a812f01bc778800c807b006401e40898bde0222049c13700e10246315800c811f15341be408d89da02b2044c6d70495021e2bf813e810b3cc40474083829e292a040ca2110661aac077407f82760172000c001207901f6000844880f3000432040778002322203ac001191501c6000809a80df00046bf406b800232da034c0011a7d019e0008d2e80c700046c0406180023aba02ec0011a35016e0008e4080b3000474d405780023aaa029c0011d6501460008e0c809f00046bd404d80023ab201ec0011bd100de0008e0e806b00046e440338002332a018c0011ae100be0008e9c804b000466d401d800233da009c00119d100460008d4c801b00046be4009973e000600782ef000100163888fe70c4e11e42258f7e8003003c2f58047000a1bcc0008009008e003400780368013003c2f58008801b00340238009003a003c0128cb9195a154c2428cbd00221384655801300c500960078025005e00642b48d20803b0014023803b241200f2006c005008e013c0048047001a003c0008cb50276344a006c859008d001600280230039001600080470012003c01b800f003a003402380090066003c02a82bf0d8600c4002806700270afc02a86c300250016007814f1de641f43ff801900090076023912d000200340238009001e00d400e8cc9196a343c68092010586344a00ec00f0066003c00e8cab195a042c65c8cbd09c21e042f7848508d9007615f884d02f2003c00e4035801e000401a8037996a00646894035857e003c426804902f200cc033801d803a3bcc00c87790ee201c466840338af632ca018c00f195a009600c8ce0801b206c02382b5008e0024012800f0019009600b8047001200ec01280c3195632e4270848506de003c65e85ef223601d43fc87e9055e1eac8a19155249a32d2012c01d027600bc0618025006200cc6688d21090a13840bd836f020e02441428a0d0ee100ce00e9203052605a442c845f148900c60078cee804b007409d8e59001e051c691401d829a074a00bc4e3008d00466318cbc801b0c0c6594009808e44b4004400b88fe13b40b0911102aa143a004c00f0076003400880010016002475080871aed0026000802b003235cc5cb8b95172212140308dbd057e18b42ba85850b0615e43ff8d751a961e8c88d81e909ba138426f86471a5a4004004803f0086010405b81f1067e09dc3e18d6506da4552005c03b001a004400b8025003a021c01d8eb5187e391c01582bf109a05e40058dcf002a063c2508034801728d40a487790ee21dd43af87950fbe002c0cb80f6804b00ac6c28dbd0ffe3d5421d849b00c200740c38015032e34cc0188130803b066c0094017807600640cd802b0026005c0308dbd0c5a0c543ff87fd1eaa10ec2f7849b23de005469840178032016a009c055057e06b42d6884d1f4601bc01b40118022004c061802b103605a400b801d08be009400089791d423a8c6e1814d232204c43ff8f55032e470471c4025903636146bb8d3300d613840128830803b00440a38012802f004400981690186051c00e82bf10a61e3c8a5801700a201ec514401d803200ac0c3843d0fb61f9c02d8853007e428c02c40118022007442c8afe803b21646a240118032007400888590149004600c8011036200546a0854b093612143e7401d80322b9c06180a5003200ac00881b11a8201dc24289f90879004602a82bf10a600da006c03b00220004006801d006635dc000802b23a6370c51a81490ef21dc43ba907d0ebe1e5479d87df0ffe065c098817b00160dbc157817906ea02dc246803f03424622019c0010032474c02c8d2d02063594019836f08ba15643188b0b0abe35e200ec0110076003412c920900920afc0c19229012a213428a8559022611944b385330a7a284c5578aed165e0d9c780821f009a288a006c0110002474c00e800d1aee370c0a48056801b000401580191a962e545c8800c803b004401d9209003a00f60ba82bf0092213406785b3033e14cc29e84b1023e1892006c1dd1dd2014c93387e30fb60434088805d047a1d7c006401da3a6066c00e83ed007a015e15f8056807b354c0ee872f0092362200ec2ab003201240c3843108ca2b8a008c03b00fa) (q (ReplayFast.packedGroup 5 0x5a40a0805722b60744270854902f21fb442c8058800f01dc0058035067e135c0008005029228d40898f51211e1dc43ba8777093a127c3ca8f3b1f8a3a548e1901b00b200fc00380430082015c15f8049016e01840bc857705e604ba002d12d09ae00040158011000a00340348031001e01bc0058009058a00ec26b80011e2e017c02787671eaa004c00e809680271f24034806700fa01c41b7830f073605e47dd80628023001400684d7000200c4007806f002200a4034805f0ece3d54774400d800a00c426b8001002e013c8d787e9090e002c03384e1001e446c0374005801e0afc426806f000a018c009862b001a16b47d180210c4d004e0028063001e01bc0248090800b2b9c061806909ae0004089800f057e21340bc806f00aa002c0338009058a00ec3848015009e1c440248195226e3f9c011800d0b6a11e40098eff04b203c403e807106de0c3c3c581ab0a923dfc00287571482282a00ac00b15ce030c15f884d0a2a005419390f0802b135c00782bf109a002c245806d00d20004089805500de0b1401d8805021212ec8e4864f037216b4794844b001a15f450a400b801e135c00080b9004a00ac00a800d0016018c00f807100de15f404440258172007c038800b09ae0004013800f024600f40a7808b0eee3f14012817903260064029803900ad009600f8071001e048c05c803d029e135c000802701161dd479d82bf07dd007e00f80bd2376057c14a8ace803f007c0058063002a0034007862b00dd007e091816323a6002c2b3800f002a135c04084650032015c030808f00a5005640d800b057e005402a85ad109a06b45448626802b17e401282bf001613b48e98015003e02e426b8001063e159c1cc802c804b0afc00584ed23a6005400f86250bfa11cc313807b001e0b1401d867b0baa3ff438180d702c608c408a8f7905c9007e78f804b241d00568e982bf001600cc017801523a6002c01284b302ce0c8c06c801f0bf100be8e980b90016135c000802d806e013403187d7005d00568e982bf00f6002c162803b002a011404685fd0406189c2d785f907ae402c209802c808b474c15f800b006711cc3128f1f0bf100960058566802b002c2b38044802701bc0348011010e044c009400b8172011c8e984d7000200ac02e8025009e002c78b80308017135c8e9800b01720b1401d82bf00f600cc023802500ba0004089805b001e01bc01585490e3a0154426880502f212941fe849f002a004477487e10fca3f1440484ef035e13640328349049201e202dc001009e00ac2a4849b1fae0ff425488230061009602380b900ba0b1401d82bf00f600cc007800b0a92) (ReplayFast.packedGroup 2 0xf0006003c00080190009000600382c50076135c0008005004e002c01a8075001201440a48a350eea1ddc79d8fc52386017c80d803f00b2015c15f8049016e3e5c00d400980ea001c162803b018607d2003c2c50076002c26b800106520c941918035000e014400b80c3083e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33788 : (runProg 6 (evenMask 217) (s33788,get4 s33788 0) p33788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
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
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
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
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s33788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z916,Z4982,Z916,Z916⟩,⟨Z1628,(R Z6370 u104 104),Z1628,Z1628⟩,⟨(R u56 Z2754 56),Z7456,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z188,(R Z4044 u8 8),Z188,Z188⟩,⟨Z1040,Z5175,Z1040,Z1040⟩,⟨(R u101 Z1941 101),(R Z6615 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2976 121),Z7704,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4476 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1307,Z5635,Z1307,Z1307⟩,⟨(R u110 Z2369 110),Z6830,(R u110 Z2369 110),(R u110 Z2369 110)⟩,(R u110 Z3204 110)⟩,⟨⟨Z734,(R Z4762 u8 8),Z734,Z734⟩,⟨(R Z1498 u85 85),Z6042,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u34 Z2557 34),(R Z7015 u104 104),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z945 27),Z5029,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1650,(R Z6462 u104 104),Z1650,Z1650⟩,⟨(R (R u119 (R Z2853 u103 103) 119) u120 120),Z7507,(R (R u119 (R Z2853 u103 103) 119) u120 120),(R (R u119 (R Z2853 u103 103) 119) u120 120)⟩⟩,⟨⟨(R Z296 u69 69),Z4116,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1141,(R Z5342 u36 36),Z1141,Z1141⟩,⟨(R u110 (R u74 Z2150 74) 110),Z6700,(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,⟨(R u44 Z3069 44),Z7788,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z608,(R Z4564 u36 36),Z608,Z608⟩,⟨(R u91 Z1378 91),Z5737,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2399,Z6875,Z2399,Z2399⟩,Z3268⟩,⟨⟨Z784,(R Z4793 u8 8),Z784,Z784⟩,⟨Z1528,Z6082,Z1528,Z1528⟩,⟨(R Z2592 u98 98),Z7311,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1000,(R Z5090 u22 22),Z1000,Z1000⟩,⟨Z1765,(R Z6503 u104 104),Z1765,Z1765⟩,⟨(R u56 (R Z2884 u55 55) 56),(R Z7543 u104 104),(R u56 (R Z2884 u55 55) 56),(R u56 (R Z2884 u55 55) 56)⟩⟩,⟨⟨(R u71 Z385 71),(R Z4256 u22 22),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u119 (R u71 Z1193 71) 119),(R Z5419 u22 22),(R u119 (R u71 Z1193 71) 119),(R u119 (R u71 Z1193 71) 119)⟩,⟨Z2222,Z6764,Z2222,Z2222⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z668 u69 69),Z4664,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),Z5951,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2430 u103 103),Z6941,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3294⟩,⟨⟨Z813,(R Z4827 u8 8),Z813,Z813⟩,⟨Z1551,(R Z6264 u104 104),Z1551,Z1551⟩,⟨(R u56 Z2652 56),Z7366,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z3976 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1022,Z5131,Z1022,Z1022⟩,⟨(R (R Z1868 u98 98) u108 108),Z6531,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2944 121),Z7657,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4348 u22 22),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1241,(R (R Z5466 u22 22) u36 36),Z1241,Z1241⟩,⟨(R u37 Z2291 37),Z6790,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3184 u46 46)⟩,⟨⟨(R u110 Z706 110),(R Z4740 u8 8),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u91 Z1427 91),Z5994,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 Z2465 110),Z6979,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3339⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4867 u8 8) u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1591 91),(R Z6320 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2694 u120 120),Z7408,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3727,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z922,Z4991,Z922,Z922⟩,⟨Z1635,Z6385,Z1635,Z1635⟩,⟨Z2796,(R Z7463 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z247,Z4060,Z247,Z247⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5211 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R Z1983 u7 7) u55 55),(R Z6619 u104 104),(R (R Z1983 u7 7) u55 55),(R (R Z1983 u7 7) u55 55)⟩,⟨(R u121 Z2980 121),(R Z7711 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4512,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1331 u10 10),(R Z5664 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u110 Z2376 110),Z6836,(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3234⟩,⟨⟨(R u71 Z755 71),(R Z4767 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1503,Z6054,Z1503,Z1503⟩,⟨Z2563,Z7031,Z2563,Z2563⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z970 91),Z5062,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1654,Z6478,Z1654,Z1654⟩,⟨(R u119 (R Z2858 u103 103) 119),(R Z7514 u104 104),(R u119 (R Z2858 u103 103) 119),(R u119 (R Z2858 u103 103) 119)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4152 u36 36),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1145 u85 85),Z5357,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2175 44),Z6708,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z3096,(R Z7808 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z625,(R Z4584 u36 36),Z625,Z625⟩,⟨(R u91 Z1382 91),(R Z5761 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2403,Z6917,Z2403,Z2403⟩,(R u56 Z3272 56)⟩,⟨⟨(R Z798 u8 8),(R (R Z4801 u8 8) u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1535,Z6089,Z1535,Z1535⟩,⟨(R u119 Z2621 119),Z7332,(R u119 Z2621 119),(R u119 Z2621 119)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1005,(R Z5095 u22 22),Z1005,Z1005⟩,⟨(R (R Z1789 u33 33) u36 36),Z6515,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u121 Z2930 121),Z7561,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z393,Z4284,Z393,Z393⟩,⟨(R u56 Z1208 56),(R Z5440 u22 22),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2229 44),Z6770,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z673,Z4684,Z673,Z673⟩,⟨(R u27 Z1399 27),Z5968,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,Z6947,Z2435,Z2435⟩,Z3302⟩,⟨⟨Z820,(R (R Z4839 u8 8) u36 36),Z820,Z820⟩,⟨(R u27 Z1558 27),Z6283,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2662,(R Z7374 u104 104),Z2662,Z2662⟩,Z3599⟩⟩,⟨⟨⟨Z172,(R (R Z3992 u8 8) u22 22),Z172,Z172⟩,⟨Z1028,Z5145,Z1028,Z1028⟩,⟨(R u37 Z1880 37),Z6582,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2948 57),(R Z7664 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4384 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1251 u120 120),(R Z5491 u22 22),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z6798 u104 104),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,(R u110 Z3192 110)⟩,⟨⟨(R u110 (R u74 Z710 74) 110),(R Z4748 u8 8),(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨Z1446,(R Z6000 u104 104),Z1446,Z1446⟩,⟨(R u57 Z2490 57),Z6987,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3353⟩,⟨⟨(R u65 Z872 65),(R Z4886 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1598 91),Z6337,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2699 u120 120),(R Z7426 u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,(R Z5013 u36 36),Z930,Z930⟩,⟨Z1642,Z6390,Z1642,Z1642⟩,⟨(R Z2801 u120 120),Z7479,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4080,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1133,(R Z5270 u36 36),Z1133,Z1133⟩,⟨(R u57 Z2070 57),Z6674,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7727,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z582,Z4528,Z582,Z582⟩,⟨Z1348,(R Z5710 u36 36),Z1348,Z1348⟩,⟨(R u110 Z2380 110),Z6852,(R u110 Z2380 110),(R u110 Z2380 110)⟩,(R u119 Z3245 119)⟩,⟨⟨(R u71 Z764 71),(R Z4777 u8 8),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1510,Z6065,Z1510,Z1510⟩,⟨Z2578,Z7295,Z2578,Z2578⟩,Z3475⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3830,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z979 91),(R Z5073 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1658,Z6483,Z1658,Z1658⟩,⟨(R u56 Z2873 56),Z7521,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z4180,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R u21 Z1149 21),(R Z5376 u36 36),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2207,Z6719,Z2207,Z2207⟩,⟨(R Z3102 u108 108),(R Z7814 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z640 u5 5),Z4612,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1387 91),(R Z5774 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,Z6928,Z2414,Z2414⟩,(R u56 Z3278 56)⟩,⟨⟨(R Z803 u8 8),(R (R Z4805 u8 8) u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1540,Z6098,Z1540,Z1540⟩,⟨Z2630,Z7339,Z2630,Z2630⟩,Z3540⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1012,(R Z5100 u22 22),Z1012,Z1012⟩,⟨(R Z1812 u103 103),Z6519,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u121 Z2934 121),(R Z7635 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4308,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1228,(R (R Z5454 u22 22) u36 36),Z1228,Z1228⟩,⟨(R u44 Z2236 44),Z6776,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z698 74),Z4704,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1403 27),Z5972,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2443,Z6955,Z2443,Z2443⟩,(R Z3311 u120 120)⟩,⟨⟨Z824,(R Z4852 u8 8),Z824,Z824⟩,⟨(R u27 Z1565 27),Z6301,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2677,Z7392,Z2677,Z2677⟩,Z3614⟩⟩,⟨⟨⟨Z178,(R Z4008 u8 8),Z178,Z178⟩,⟨Z1032,(R Z5152 u36 36),Z1032,Z1032⟩,⟨(R u101 Z1891 101),Z6598,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2952 57),Z7681,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4428,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5550 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),Z6805,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u110 Z3196 110)⟩,⟨⟨(R u74 Z714 74),(R Z4754 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u21 Z1456 21),Z6017,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u121 Z2529 121),(R Z7001 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3372⟩,⟨⟨Z892,(R Z4891 u8 8),Z892,Z892⟩,⟨Z1614,Z6346,Z1614,Z1614⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7433,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R Z5020 u36 36),Z934,Z934⟩,⟨Z1646,Z6452,Z1646,Z1646⟩,⟨(R Z2805 u120 120),Z7487,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z290,Z4096,Z290,Z290⟩,⟨Z1137,(R Z5316 u22 22),Z1137,Z1137⟩,⟨Z2112,Z6686,Z2112,Z2112⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7772 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4548,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1355,Z5718,Z1355,Z1355⟩,⟨Z2388,(R Z6859 u104 104),Z2388,Z2388⟩,(R u119 Z3257 119)⟩,⟨⟨Z773,(R Z4787 u8 8),Z773,Z773⟩,⟨(R Z1521 u22 22),(R Z6069 u104 104),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2588 u98 98),Z7303,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3508⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3839,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z989,Z5079,Z989,Z989⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6497,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u56 Z2877 56),Z7536,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u71 Z380 71),Z4224,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u119 Z1181 119),Z5400,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2217 u108 108),Z6726,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z3112 57),Z7847,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z647,Z4632,Z647,Z647⟩,⟨(R u91 Z1391 91),Z5850,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2421,Z6934,Z2421,Z2421⟩,Z3283⟩,⟨⟨Z808,(R (R Z4811 u8 8) u22 22),Z808,Z808⟩,⟨Z1544,Z6238,Z1544,Z1544⟩,⟨Z2647,Z7349,Z2647,Z2647⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,(R Z5117 u36 36),Z1016,Z1016⟩,⟨Z1854,Z6523,Z1854,Z1854⟩,⟨(R u121 Z2939 121),Z7642,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4324 u22 22),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1233,(R Z5462 u22 22),Z1233,Z1233⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6784,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R Z3179 u46 46)⟩,⟨⟨(R u74 Z702 74),Z4732,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1423 91),Z5982,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2453 44),Z6973,(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R Z3316 u120 120)⟩,⟨⟨Z829,(R (R Z4860 u8 8) u36 36),Z829,Z829⟩,⟨(R u91 Z1584 91),Z6306,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2687,Z7402,Z2687,Z2687⟩,Z3620⟩⟩,⟨⟨⟨Z184,(R Z4024 u8 8),Z184,Z184⟩,⟨Z1036,Z5159,Z1036,Z1036⟩,⟨(R u101 Z1901 101),(R Z6611 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2956 57),(R Z7697 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4460,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5611 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 Z2362 110),Z6824,(R u110 Z2362 110),(R u110 Z2362 110)⟩,(R u110 Z3200 110)⟩,⟨⟨Z724,(R (R Z4758 u8 8) u36 36),Z724,Z724⟩,⟨Z1483,Z6026,Z1483,Z1483⟩,⟨(R u34 Z2547 34),Z7008,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3378⟩,⟨⟨(R Z908 u22 22),(R Z4911 u36 36),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1621,Z6358,Z1621,Z1621⟩,⟨(R u101 Z2734 101),Z7440,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z918,Z4983,Z918,Z918⟩,⟨Z1629,(R Z6371 u104 104),Z1629,Z1629⟩,⟨(R u56 Z2764 56),Z7457,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z189,(R Z4048 u8 8),Z189,Z189⟩,⟨Z1041,Z5180,Z1041,Z1041⟩,⟨(R u37 Z1959 37),(R Z6616 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2977 121),(R Z7707 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4488,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1318,(R Z5653 u36 36),Z1318,Z1318⟩,⟨(R u110 Z2371 110),(R Z6831 u104 104),(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3206⟩,⟨⟨(R Z749 u7 7),(R Z4763 u8 8),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R Z1499 u85 85),Z6044,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u34 Z2558 34),Z7027,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3447⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3789,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z954 27),Z5033,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1651,(R Z6463 u104 104),Z1651,Z1651⟩,⟨(R (R u119 (R Z2855 u103 103) 119) u120 120),Z7508,(R (R u119 (R Z2855 u103 103) 119) u120 120),(R (R u119 (R Z2855 u103 103) 119) u120 120)⟩⟩,⟨⟨(R Z297 u69 69),Z4120,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1142 u85 85),Z5350,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u110 (R u74 Z2162 74) 110),Z6705,(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,⟨Z3074,Z7791,Z3074,Z3074⟩⟩,⟨⟨(R Z616 u108 108),(R Z4568 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1379 91),Z5750,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2400,Z6878,Z2400,Z2400⟩,(R u56 Z3269 56)⟩,⟨⟨Z787,(R Z4794 u8 8),Z787,Z787⟩,⟨Z1530,Z6084,Z1530,Z1530⟩,⟨(R Z2593 u98 98),(R Z7312 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,(R Z5091 u22 22),Z1001,Z1001⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6504 u104 104),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u57 Z2915 57),(R Z7545 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u71 Z387 71),Z4264,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u119 (R u71 Z1194 71) 119),(R Z5420 u22 22),(R u119 (R u71 Z1194 71) 119),(R u119 (R u71 Z1194 71) 119)⟩,⟨(R u44 Z2224 44),Z6765,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z669 u69 69),Z4668,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1396 27),Z5954,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2432 u103 103),Z6942,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3296⟩,⟨⟨Z815,(R Z4831 u8 8),Z815,Z815⟩,⟨Z1552,Z6279,Z1552,Z1552⟩,⟨(R u56 Z2654 56),Z7367,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z3980 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1025,(R Z5138 u36 36),Z1025,Z1025⟩,⟨(R (R Z1869 u104 104) u108 108),Z6532,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u121 Z2945 121),Z7659,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4360 u22 22),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1244,(R (R Z5467 u22 22) u36 36),Z1244,Z1244⟩,⟨(R u37 Z2294 37),Z6792,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3186⟩,⟨⟨(R u110 Z707 110),(R (R Z4741 u8 8) u36 36),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u91 Z1428 91),(R Z5997 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2471,Z6981,Z2471,Z2471⟩,Z3341⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4876 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1592 91),Z6330,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2695 u120 120),Z7410,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,(R Z4992 u36 36),Z924,Z924⟩,⟨Z1636,Z6386,Z1636,Z1636⟩,⟨Z2797,(R Z7464 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4064 u22 22),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5237 u36 36),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u56 Z2019 56),(R Z6620 u104 104),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2981 121),Z7723,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z565,(R Z4516 u36 36),Z565,Z565⟩,⟨Z1344,(R Z5665 u36 36),Z1344,Z1344⟩,⟨(R u110 Z2377 110),Z6838,(R u110 Z2377 110),(R u110 Z2377 110)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u71 Z758 71),(R (R Z4769 u8 8) u22 22),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1504,Z6056,Z1504,Z1504⟩,⟨Z2568,Z7033,Z2568,Z2568⟩,Z3470⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3826,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z971 91),Z5065,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1655,Z6480,Z1655,Z1655⟩,⟨(R u56 Z2870 56),Z7517,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u71 Z334 71),Z4156,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R Z1146 u85 85),(R Z5363 u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2177 44),Z6715,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R Z3099 u108 108),(R Z7809 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z628,(R Z4588 u36 36),Z628,Z628⟩,⟨(R u91 Z1383 91),(R Z5765 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2404,Z6920,Z2404,Z2404⟩,(R u56 Z3273 56)⟩,⟨⟨(R Z799 u8 8),(R (R Z4802 u8 8) u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1537,Z6090,Z1537,Z1537⟩,⟨Z2623,Z7334,Z2623,Z2623⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,(R Z5096 u22 22),Z1006,Z1006⟩,⟨Z1799,Z6516,Z1799,Z1799⟩,⟨(R u121 Z2931 121),Z7563,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z405 u104 104),Z4292,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u56 Z1210 56),(R Z5443 u22 22),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2230 44),(R Z6771 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z674,Z4688,Z674,Z674⟩,⟨(R u27 Z1400 27),Z5969,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2440 44),Z6950,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3303⟩,⟨⟨Z821,(R Z4842 u8 8),Z821,Z821⟩,⟨(R u27 Z1559 27),Z6284,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u56 Z2665 56),(R Z7376 u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3602⟩⟩,⟨⟨⟨Z174,(R Z3996 u8 8),Z174,Z174⟩,⟨Z1029,Z5146,Z1029,Z1029⟩,⟨(R u37 Z1885 37),Z6586,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2949 57),(R Z7666 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4412,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1252 u120 120),(R Z5493 u22 22),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6801,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3193⟩,⟨⟨Z711,(R Z4751 u8 8),Z711,Z711⟩,⟨Z1447,Z6010,Z1447,Z1447⟩,⟨(R u57 Z2493 57),Z6988,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3355⟩,⟨⟨(R Z878 u85 85),(R Z4887 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1606,Z6338,Z1606,Z1606⟩,⟨Z2700,Z7429,Z2700,Z2700⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,(R Z5014 u36 36),Z931,Z931⟩,⟨Z1643,Z6398,Z1643,Z1643⟩,⟨(R Z2802 u120 120),Z7480,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z284,(R Z4084 u36 36),Z284,Z284⟩,⟨Z1134,(R Z5276 u36 36),Z1134,Z1134⟩,⟨(R u121 Z2093 121),Z6676,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7729,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4532,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u74 Z1350 74),(R Z5711 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u110 Z2381 110),Z6853,(R u110 Z2381 110),(R u110 Z2381 110)⟩,(R u119 Z3246 119)⟩,⟨⟨(R u71 Z765 71),(R Z4783 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1512,Z6066,Z1512,Z1512⟩,⟨Z2580,Z7296,Z2580,Z2580⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),Z5076,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6484,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2874 56),(R Z7531 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z4204,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R u21 Z1150 21),(R Z5377 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2209,Z6720,Z2209,Z2209⟩,⟨(R Z3103 u108 108),(R Z7816 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z642 u5 5),Z4616,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1388 91),(R Z5776 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,Z6929,Z2415,Z2415⟩,(R u56 Z3279 56)⟩,⟨⟨Z805,(R (R Z4806 u8 8) u22 22),Z805,Z805⟩,⟨Z1541,Z6100,Z1541,Z1541⟩,⟨(R u119 Z2632 119),Z7340,(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1013,(R Z5101 u22 22),Z1013,Z1013⟩,⟨(R Z1813 u103 103),Z6520,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z2935 121),Z7638,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4312,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1229,(R Z5456 u22 22),Z1229,Z1229⟩,⟨(R u44 Z2239 44),Z6778,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3155⟩,⟨⟨Z699,Z4708,Z699,Z699⟩,⟨(R u27 Z1404 27),Z5974,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2444,Z6956,Z2444,Z2444⟩,(R Z3312 u120 120)⟩,⟨⟨Z825,(R Z4853 u8 8),Z825,Z825⟩,⟨(R u27 Z1571 27),Z6302,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2681,Z7394,Z2681,Z2681⟩,Z3615⟩⟩,⟨⟨⟨Z180,(R (R Z4012 u8 8) u36 36),Z180,Z180⟩,⟨Z1033,(R Z5154 u36 36),Z1033,Z1033⟩,⟨(R u101 Z1892 101),Z6600,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2953 57),Z7682,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4432 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5591,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),Z6818,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3197⟩,⟨⟨(R u110 (R u74 Z715 74) 110),(R Z4755 u8 8),(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨(R u21 Z1461 21),Z6018,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2537,Z7004,Z2537,Z2537⟩,Z3373⟩,⟨⟨Z898,Z4904,Z898,Z898⟩,⟨Z1618,Z6348,Z1618,Z1618⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7435,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z5021,Z935,Z935⟩,⟨Z1647,Z6458,Z1647,Z1647⟩,⟨(R u119 Z2845 119),Z7501,(R u119 Z2845 119),(R u119 Z2845 119)⟩⟩,⟨⟨Z293,Z4100,Z293,Z293⟩,⟨Z1138,(R Z5324 u22 22),Z1138,Z1138⟩,⟨Z2117,Z6690,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7773 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4552,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1364 27),Z5725,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2389,(R Z6860 u104 104),Z2389,Z2389⟩,Z3260⟩,⟨⟨Z777,(R Z4788 u8 8),Z777,Z777⟩,⟨(R Z1524 u22 22),(R Z6070 u104 104),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2589,Z7304,Z2589,Z2589⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z990,Z5083,Z990,Z990⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6498,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u56 Z2878 56),Z7538,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u71 Z381 71),Z4228,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u71 Z1182 71),Z5403,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2219 u108 108),Z6727,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3116 57),Z7850,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z656,Z4640,Z656,Z656⟩,⟨(R u91 Z1392 91),Z5851,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2424,Z6935,Z2424,Z2424⟩,(R u56 Z3284 56)⟩,⟨⟨Z809,(R (R Z4812 u8 8) u22 22),Z809,Z809⟩,⟨Z1547,Z6246,Z1547,Z1547⟩,⟨(R u56 Z2648 56),Z7350,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3570⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z1018,Z5120,Z1018,Z1018⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6524,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2940 121),(R Z7652 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4328 u22 22),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1235,(R Z5463 u22 22),Z1235,Z1235⟩,⟨Z2276,(R Z6785 u104 104),Z2276,Z2276⟩,Z3180⟩,⟨⟨(R u74 Z703 74),(R Z4735 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1424 91),Z5983,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2454 44),(R Z6974 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3317⟩,⟨⟨Z830,(R (R Z4861 u8 8) u36 36),Z830,Z830⟩,⟨(R u91 Z1585 91),Z6314,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2688,(R Z7403 u104 104),Z2688,Z2688⟩,Z3632⟩⟩,⟨⟨⟨Z185,(R Z4028 u8 8),Z185,Z185⟩,⟨Z1037,Z5162,Z1037,Z1037⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R Z6612 u104 104),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R u121 Z2973 121),Z7700,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4464,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5616 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 Z2365 110),Z6825,(R u110 Z2365 110),(R u110 Z2365 110)⟩,(R u110 Z3201 110)⟩,⟨⟨Z725,(R Z4759 u8 8),Z725,Z725⟩,⟨(R Z1494 u85 85),Z6028,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u34 Z2551 34),(R Z7011 u104 104),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3380⟩,⟨⟨Z910,Z4924,Z910,Z910⟩,⟨Z1622,Z6366,Z1622,Z1622⟩,⟨(R u119 (R u101 Z2738 101) 119),Z7441,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z920,Z4984,Z920,Z920⟩,⟨Z1631,(R Z6372 u104 104),Z1631,Z1631⟩,⟨(R (R Z2778 u22 22) u38 38),Z7458,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z190,Z4052,Z190,Z190⟩,⟨(R u21 Z1055 21),Z5184,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1960 37),(R Z6617 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2978 121),(R Z7708 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4496,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1329,Z5656,Z1329,Z1329⟩,⟨(R u110 Z2374 110),Z6834,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3211⟩,⟨⟨(R u71 Z752 71),(R Z4765 u8 8),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1500,Z6046,Z1500,Z1500⟩,⟨(R u34 Z2560 34),Z7028,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3449⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨(R u91 Z964 91),Z5039,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1652,(R Z6464 u104 104),Z1652,Z1652⟩,⟨(R (R u119 (R Z2856 u103 103) 119) u120 120),Z7509,(R (R u119 (R Z2856 u103 103) 119) u120 120),(R (R u119 (R Z2856 u103 103) 119) u120 120)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4132 u22 22),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1143 u85 85),Z5352,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2170,Z6706,Z2170,Z2170⟩,⟨Z3089,Z7793,Z3089,Z3089⟩⟩,⟨⟨Z618,(R Z4572 u36 36),Z618,Z618⟩,⟨(R u91 Z1380 91),Z5751,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,Z6880,Z2401,Z2401⟩,Z3270⟩,⟨⟨Z789,(R (R Z4799 u8 8) u22 22),Z789,Z789⟩,⟨Z1531,Z6086,Z1531,Z1531⟩,⟨Z2594,Z7316,Z2594,Z2594⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1002,(R (R Z5092 u22 22) u36 36),Z1002,Z1002⟩,⟨(R (R Z1787 u33 33) u36 36),Z6513,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u57 Z2916 57),Z7557,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z390,Z4272,Z390,Z390⟩,⟨Z1201,(R Z5429 u22 22),Z1201,Z1201⟩,⟨(R u44 Z2226 44),Z6767,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z670 u69 69),Z4672,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1397 27),Z5956,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2433 u103 103),Z6943,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3297⟩,⟨⟨Z817,(R Z4835 u8 8),Z817,Z817⟩,⟨Z1553,Z6280,Z1553,Z1553⟩,⟨(R u56 Z2658 56),(R Z7372 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z3984 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1026,Z5141,Z1026,Z1026⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6570 u104 104),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2946,(R Z7662 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z499 74),(R Z4364 u22 22),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1249 u120 120),(R (R Z5470 u22 22) u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2296 37),Z6794,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u110 Z3187 110)⟩,⟨⟨(R u74 Z708 74),(R Z4744 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1429 91),(R Z5998 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u110 Z2477 110),Z6983,(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3351⟩,⟨⟨(R u65 Z859 65),(R Z4882 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),Z6334,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2696 u120 120),Z7423,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3750,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z927,Z5005,Z927,Z927⟩,⟨Z1640,Z6387,Z1640,Z1640⟩,⟨Z2799,(R Z7465 u104 104),Z2799,Z2799⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4068,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5265,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6626 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2982 121),Z7724,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z570,Z4520,Z570,Z570⟩,⟨(R u74 Z1345 74),(R Z5666 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u110 Z2378 110),(R Z6848 u104 104),(R u110 Z2378 110),(R u110 Z2378 110)⟩,(R u119 Z3239 119)⟩,⟨⟨(R u71 Z759 71),(R Z4771 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1506,Z6058,Z1506,Z1506⟩,⟨Z2571,Z7035,Z2571,Z2571⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z973 91),Z5070,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1656,Z6481,Z1656,Z1656⟩,⟨(R u56 Z2871 56),Z7518,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u71 Z343 71),Z4160,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1147,(R Z5374 u36 36),Z1147,Z1147⟩,⟨Z2181,Z6716,Z2181,Z2181⟩,⟨Z3100,(R Z7811 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z634,Z4592,Z634,Z634⟩,⟨(R u91 Z1384 91),(R Z5771 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2406,Z6923,Z2406,Z2406⟩,(R u56 Z3275 56)⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4803 u8 8) u22 22) u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1538,Z6091,Z1538,Z1538⟩,⟨(R u119 Z2626 119),(R Z7335 u104 104),(R u119 Z2626 119),(R u119 Z2626 119)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,(R Z5097 u22 22),Z1008,Z1008⟩,⟨Z1800,Z6517,Z1800,Z1800⟩,⟨(R u121 Z2932 121),Z7565,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z406,Z4296,Z406,Z406⟩,⟨(R u56 Z1219 56),(R Z5447 u22 22),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2233 44),Z6774,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z679,Z4692,Z679,Z679⟩,⟨(R u27 Z1401 27),Z5970,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2441 44),(R Z6951 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3306⟩,⟨⟨Z822,(R Z4843 u8 8),Z822,Z822⟩,⟨(R u27 Z1560 27),Z6294,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2675,Z7388,Z2675,Z2675⟩,Z3603⟩⟩,⟨⟨⟨Z175,(R Z4000 u8 8),Z175,Z175⟩,⟨Z1030,(R Z5150 u36 36),Z1030,Z1030⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6590,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u57 Z2950 57),Z7678,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4416,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1253 u120 120),(R Z5544 u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6802,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,(R u110 Z3194 110)⟩,⟨⟨(R u110 Z712 110),(R Z4752 u8 8),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u21 Z1449 21),Z6014,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u121 Z2516 121),Z6989,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3357⟩,⟨⟨Z883,(R Z4888 u8 8),Z883,Z883⟩,⟨Z1609,Z6339,Z1609,Z1609⟩,⟨(R u37 Z2708 37),Z7430,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R Z5015 u36 36),Z932,Z932⟩,⟨Z1644,Z6450,Z1644,Z1644⟩,⟨(R Z2803 u120 120),Z7483,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z285,Z4088,Z285,Z285⟩,⟨Z1135,(R Z5313 u22 22),Z1135,Z1135⟩,⟨(R u121 Z2102 121),Z6678,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7731,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u44 Z585 44),Z4536,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u74 Z1352 74),(R Z5714 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2382,Z6855,Z2382,Z2382⟩,Z3247⟩,⟨⟨(R u71 Z768 71),(R (R Z4784 u8 8) u22 22),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1513,Z6067,Z1513,Z1513⟩,⟨Z2582,Z7298,Z2582,Z2582⟩,Z3491⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3835,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z982 91),Z5077,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6490,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2875 56),Z7534,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z4212,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R (R Z1173 u7 7) u55 55),(R Z5379 u36 36),(R (R Z1173 u7 7) u55 55),(R (R Z1173 u7 7) u55 55)⟩,⟨Z2211,Z6722,Z2211,Z2211⟩,⟨Z3105,Z7843,Z3105,Z3105⟩⟩,⟨⟨(R Z643 u5 5),Z4624,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1389 91),(R Z5780 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,Z6931,Z2418,Z2418⟩,(R u56 Z3281 56)⟩,⟨⟨Z806,(R (R Z4807 u8 8) u22 22),Z806,Z806⟩,⟨Z1542,Z6234,Z1542,Z1542⟩,⟨(R u119 Z2639 119),Z7342,(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1014,Z5112,Z1014,Z1014⟩,⟨(R Z1814 u103 103),Z6521,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2936 121),Z7639,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4316 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1230,(R Z5457 u22 22),Z1230,Z1230⟩,⟨(R u44 Z2242 44),Z6779,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3158⟩,⟨⟨Z700,Z4724,Z700,Z700⟩,⟨(R u91 Z1421 91),Z5976,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2445,Z6958,Z2445,Z2445⟩,(R Z3314 u120 120)⟩,⟨⟨Z826,(R Z4857 u8 8),Z826,Z826⟩,⟨(R u27 Z1572 27),Z6303,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2682,Z7396,Z2682,Z2682⟩,Z3616⟩⟩,⟨⟨⟨Z181,(R Z4016 u8 8),Z181,Z181⟩,⟨Z1034,(R Z5156 u36 36),Z1034,Z1034⟩,⟨(R u101 Z1898 101),(R Z6609 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2954 57),Z7684,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4440,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5601,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2322 101),Z6820,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u110 Z3198 110)⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R Z4756 u8 8),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨(R u21 Z1467 21),Z6019,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2541,Z7005,Z2541,Z2541⟩,Z3375⟩,⟨⟨(R Z904 u22 22),Z4909,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1619,Z6354,Z1619,Z1619⟩,⟨(R u119 (R u101 Z2729 101) 119),(R Z7436 u104 104),(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z5022,Z936,Z936⟩,⟨Z1648,Z6460,Z1648,Z1648⟩,⟨(R u119 Z2847 119),Z7503,(R u119 Z2847 119),(R u119 Z2847 119)⟩⟩,⟨⟨(R Z294 u69 69),Z4104,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1139,(R Z5325 u22 22),Z1139,Z1139⟩,⟨(R u44 (R u34 Z2119 34) 44),Z6692,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7775 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4556 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1371 27),Z5735,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2391,(R Z6862 u104 104),Z2391,Z2391⟩,Z3264⟩,⟨⟨Z781,(R (R Z4789 u8 8) u36 36),Z781,Z781⟩,⟨(R Z1526 u22 22),(R Z6071 u104 104),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2590 u98 98),Z7306,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3510⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3854,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z992,Z5085,Z992,Z992⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z6501 u104 104),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u56 Z2879 56),(R Z7541 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z382 71),Z4244,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u119 Z1183 119),Z5405,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R Z2220 u108 108),Z6728,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z665 u69 69),Z4644,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1393 91),Z5854,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,Z6937,Z2427,Z2427⟩,Z3291⟩,⟨⟨Z811,(R (R Z4816 u8 8) u36 36),Z811,Z811⟩,⟨Z1548,Z6258,Z1548,Z1548⟩,⟨Z2649,Z7352,Z2649,Z2649⟩,Z3572⟩⟩,⟨⟨⟨Z149,Z3883,Z149,Z149⟩,⟨Z1019,Z5127,Z1019,Z1019⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6529,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2941 121),Z7655,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4332 u22 22) u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1238,(R (R Z5464 u22 22) u36 36),Z1238,Z1238⟩,⟨(R u37 Z2287 37),Z6788,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3181 u46 46)⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R (R Z4736 u8 8) u22 22),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨(R u91 Z1425 91),Z5984,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,Z6977,Z2455,Z2455⟩,Z3322⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4863 u8 8) u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1586 91),Z6316,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2689,Z7406,Z2689,Z2689⟩,Z3633⟩⟩,⟨⟨⟨Z186,(R Z4032 u8 8),Z186,Z186⟩,⟨Z1038,Z5165,Z1038,Z1038⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z6613 u104 104),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 Z2974 121),Z7701,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4468,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5618,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 Z2367 110),Z6826,(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3202⟩,⟨⟨Z727,(R Z4760 u8 8),Z727,Z727⟩,⟨(R Z1495 u85 85),Z6038,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u34 Z2553 34),(R Z7012 u104 104),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3441⟩,⟨⟨Z911,(R Z4959 u22 22),Z911,Z911⟩,⟨Z1623,Z6368,Z1623,Z1623⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7443,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,Z4988,Z921,Z921⟩,⟨Z1634,Z6382,Z1634,Z1634⟩,⟨Z2788,Z7460,Z2788,Z2788⟩⟩,⟨⟨Z191,Z4056,Z191,Z191⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5191,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u37 Z1969 37),(R Z6618 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2979 121),(R Z7709 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4504,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1330 u10 10),Z5660,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u110 Z2375 110),Z6835,(R u110 Z2375 110),(R u110 Z2375 110)⟩,(R Z3233 u55 55)⟩,⟨⟨Z754,(R Z4766 u8 8),Z754,Z754⟩,⟨Z1501,Z6048,Z1501,Z1501⟩,⟨(R u34 Z2561 34),Z7030,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z967 91),(R Z5058 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1653,Z6474,Z1653,Z1653⟩,⟨(R (R u119 (R Z2857 u103 103) 119) u120 120),Z7511,(R (R u119 (R Z2857 u103 103) 119) u120 120),(R (R u119 (R Z2857 u103 103) 119) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4148,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1144 u85 85),(R Z5353 u36 36),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2171 44),Z6707,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z3093,Z7795,Z3093,Z3093⟩⟩,⟨⟨Z621,(R Z4580 u36 36),Z621,Z621⟩,⟨(R u91 Z1381 91),(R Z5760 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2402,Z6882,Z2402,Z2402⟩,Z3271⟩,⟨⟨Z793,(R (R Z4800 u8 8) u22 22),Z793,Z793⟩,⟨Z1534,Z6088,Z1534,Z1534⟩,⟨(R Z2616 u55 55),Z7317,(R Z2616 u55 55),(R Z2616 u55 55)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3862,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1003,(R Z5093 u22 22),Z1003,Z1003⟩,⟨(R (R Z1788 u33 33) u36 36),Z6514,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u57 Z2929 57),Z7558,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z391,(R Z4276 u36 36),Z391,Z391⟩,⟨Z1206,(R Z5436 u22 22),Z1206,Z1206⟩,⟨(R u44 Z2227 44),Z6768,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨(R u27 Z1398 27),Z5966,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2434 u103 103),Z6945,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3300⟩,⟨⟨Z819,(R Z4838 u8 8),Z819,Z819⟩,⟨(R u27 Z1554 27),Z6281,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u56 Z2660 56),(R Z7373 u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3598⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z3988 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1027,Z5142,Z1027,Z1027⟩,⟨(R u37 Z1879 37),(R Z6572 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2947 57),(R Z7663 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4380,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1250 u120 120),(R Z5474 u22 22),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6797,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3188⟩,⟨⟨(R u74 Z709 74),(R Z4745 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1430 91),(R Z5999 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6984 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3352⟩,⟨⟨(R u65 Z866 65),(R Z4884 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),Z6336,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2698 u120 120),Z7425,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z929,Z5010,Z929,Z929⟩,⟨Z1641,Z6388,Z1641,Z1641⟩,⟨(R Z2800 u120 120),(R Z7467 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4072,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1132,(R Z5269 u36 36),Z1132,Z1132⟩,⟨(R u57 Z2067 57),(R Z6628 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7726,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4524,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u74 Z1347 74),(R Z5709 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u110 Z2379 110),Z6851,(R u110 Z2379 110),(R u110 Z2379 110)⟩,Z3240⟩,⟨⟨(R u71 Z761 71),(R Z4776 u8 8),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1507,Z6060,Z1507,Z1507⟩,⟨Z2574,Z7293,Z2574,Z2574⟩,Z3472⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3829,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u91 Z977 91),Z5072,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1657,Z6482,Z1657,Z1657⟩,⟨(R u56 Z2872 56),Z7519,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z4164,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1148,(R Z5375 u36 36),Z1148,Z1148⟩,⟨Z2188,Z6717,Z2188,Z2188⟩,⟨(R Z3101 u108 108),(R Z7812 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z639 u5 5),Z4596,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1385 91),(R Z5773 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2407,(R Z6924 u104 104),Z2407,Z2407⟩,Z3277⟩,⟨⟨(R Z802 u8 8),(R (R Z4804 u8 8) u22 22),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1539,Z6092,Z1539,Z1539⟩,⟨(R u119 Z2627 119),Z7338,(R u119 Z2627 119),(R u119 Z2627 119)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1011,(R Z5099 u22 22),Z1011,Z1011⟩,⟨Z1801,Z6518,Z1801,Z1801⟩,⟨(R u121 Z2933 121),Z7634,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4304,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5451 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u44 Z2235 44),Z6775,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3149 121)⟩,⟨⟨Z685,Z4700,Z685,Z685⟩,⟨(R u27 Z1402 27),Z5971,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2442 44),Z6954,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3309⟩,⟨⟨Z823,(R Z4847 u8 8),Z823,Z823⟩,⟨(R u27 Z1564 27),Z6296,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2676,Z7389,Z2676,Z2676⟩,Z3613⟩⟩,⟨⟨⟨Z176,(R Z4004 u8 8),Z176,Z176⟩,⟨Z1031,(R Z5151 u36 36),Z1031,Z1031⟩,⟨(R u101 Z1890 101),Z6592,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2951 57),Z7679,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z508 74),Z4424,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1254,(R Z5545 u36 36),Z1254,Z1254⟩,⟨(R u101 Z2313 101),Z6803,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3195⟩,⟨⟨(R u110 Z713 110),(R (R Z4753 u8 8) u22 22),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u21 Z1455 21),Z6016,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2523 121),Z6991,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3359⟩,⟨⟨Z887,(R Z4889 u8 8),Z887,Z887⟩,⟨Z1610,Z6340,Z1610,Z1610⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7431,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,(R Z5018 u36 36),Z933,Z933⟩,⟨Z1645,Z6451,Z1645,Z1645⟩,⟨Z2804,Z7485,Z2804,Z2804⟩⟩,⟨⟨Z287,Z4092,Z287,Z287⟩,⟨Z1136,(R Z5315 u22 22),Z1136,Z1136⟩,⟨(R u121 Z2106 121),Z6680,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7771 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z592 74),Z4544,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u74 Z1353 74),(R Z5716 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2383,(R Z6858 u104 104),Z2383,Z2383⟩,(R u119 Z3251 119)⟩,⟨⟨(R u71 Z770 71),(R Z4786 u8 8),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1519,Z6068,Z1519,Z1519⟩,⟨Z2585,(R Z7299 u104 104),Z2585,Z2585⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,(R Z5078 u36 36),Z985,Z985⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6492,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2876 56),Z7535,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R Z4216 u36 36),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u71 Z1180 71),(R Z5380 u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2214,(R Z6723 u104 104),Z2214,Z2214⟩,⟨(R u57 Z3106 57),Z7845,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4628,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1390 91),(R Z5787 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2420,Z6932,Z2420,Z2420⟩,(R u56 Z3282 56)⟩,⟨⟨Z807,(R (R Z4810 u8 8) u22 22),Z807,Z807⟩,⟨Z1543,Z6236,Z1543,Z1543⟩,⟨Z2644,(R Z7345 u104 104),Z2644,Z2644⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1015,Z5116,Z1015,Z1015⟩,⟨(R Z1817 u103 103),Z6522,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2938 121),Z7640,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4320 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1232,(R Z5461 u22 22),Z1232,Z1232⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6781,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3173⟩,⟨⟨(R u110 Z701 110),Z4728,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u91 Z1422 91),Z5981,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2452 44),Z6971,(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R Z3315 u120 120)⟩,⟨⟨Z827,(R Z4858 u8 8),Z827,Z827⟩,⟨(R u91 Z1580 91),Z6304,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2683,Z7399,Z2683,Z2683⟩,Z3619⟩⟩,⟨⟨⟨Z182,(R Z4020 u8 8),Z182,Z182⟩,⟨Z1035,Z5158,Z1035,Z1035⟩,⟨(R u101 Z1899 101),(R Z6610 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2955 57),Z7686,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4444,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5605,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 Z2358 110),(R Z6821 u104 104),(R u110 Z2358 110),(R u110 Z2358 110)⟩,Z3199⟩,⟨⟨(R u110 Z717 110),(R Z4757 u8 8),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1470,Z6020,Z1470,Z1470⟩,⟨(R u34 Z2544 34),Z7006,(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3376⟩,⟨⟨(R Z906 u22 22),Z4910,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1620,Z6356,Z1620,Z1620⟩,⟨(R u101 Z2732 101),Z7439,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z5026,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1649,(R Z6461 u104 104),Z1649,Z1649⟩,⟨(R u119 Z2850 119),(R Z7504 u104 104),(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R Z295 u69 69),Z4112,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1140,Z5341,Z1140,Z1140⟩,⟨(R u44 (R u34 Z2131 34) 44),Z6698,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨Z3052,Z7787,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z605 74),(R Z4560 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1377 27),Z5736,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,Z6874,Z2392,Z2392⟩,(R u56 Z3266 56)⟩,⟨⟨Z783,(R Z4792 u8 8),Z783,Z783⟩,⟨Z1527,(R Z6072 u104 104),Z1527,Z1527⟩,⟨(R Z2591 u98 98),Z7308,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3512⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨Z995,(R Z5088 u22 22),Z995,Z995⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z6502 u104 104),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u56 (R Z2881 u55 55) 56),(R Z7542 u104 104),(R u56 (R Z2881 u55 55) 56),(R u56 (R Z2881 u55 55) 56)⟩⟩,⟨⟨(R u71 Z384 71),Z4252,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u119 (R u71 Z1184 71) 119),Z5409,(R u119 (R u71 Z1184 71) 119),(R u119 (R u71 Z1184 71) 119)⟩,⟨(R Z2221 u108 108),Z6730,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z666 u69 69),Z4648,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1394,Z5895,Z1394,Z1394⟩,⟨(R Z2429 u103 103),(R Z6938 u104 104),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3293⟩,⟨⟨Z812,(R Z4826 u8 8),Z812,Z812⟩,⟨Z1549,(R Z6262 u104 104),Z1549,Z1549⟩,⟨Z2651,(R Z7362 u104 104),Z2651,Z2651⟩,Z3574⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3884,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1021,(R Z5128 u36 36),Z1021,Z1021⟩,⟨(R (R Z1867 u98 98) u104 104),Z6530,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u121 Z2943 121),Z7656,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4344 u22 22),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1239,(R (R Z5465 u22 22) u36 36),Z1239,Z1239⟩,⟨(R u37 Z2290 37),Z6789,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3182 u46 46)⟩,⟨⟨Z705,(R Z4738 u8 8),Z705,Z705⟩,⟨(R u91 Z1426 91),Z5986,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u110 Z2464 110),Z6978,(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3326⟩,⟨⟨(R u1 Z840 1),(R (R Z4865 u8 8) u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1590 91),(R Z6318 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2693,Z7407,Z2693,Z2693⟩,Z3635⟩⟩,⟨⟨⟨Z187,(R Z4040 u8 8),Z187,Z187⟩,⟨Z1039,Z5172,Z1039,Z1039⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z6614 u104 104),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2975 121),Z7702,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4472,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5625,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 Z2368 110),Z6828,(R u110 Z2368 110),(R u110 Z2368 110)⟩,(R u110 Z3203 110)⟩,⟨⟨Z728,(R Z4761 u8 8),Z728,Z728⟩,⟨Z1496,Z6040,Z1496,Z1496⟩,⟨Z2554,(R Z7013 u104 104),Z2554,Z2554⟩,Z3443⟩,⟨⟨Z914,Z4980,Z914,Z914⟩,⟨Z1626,(R Z6369 u104 104),Z1626,Z1626⟩,⟨Z2753,(R Z7453 u104 104),Z2753,Z2753⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33788 ok33788)
