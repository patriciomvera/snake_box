import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s38023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 846766898489557028) (lf 57349)) (node (lf 15235063971) (lf 131952670539816) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305118368) (lf 9298023799943902789678) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 110621361578709332567834702) (lf 1112518865097424988) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 110511187370117) (lf 954870333587488792) (lf 110511187370117) (lf 110511187370117)) (node (lf 4094009357) (lf 139654620758136) (lf 4094009357) (lf 4094009357)) (node (lf 1761367) (lf 9150611998930776129622) (lf 1761367) (lf 1761367)) (node (lf 16712122612) (lf 8707601867903835865096) (lf 16712122612) (lf 16712122612))) (node (node (lf 10671546515) (lf 1135014320159031342) (lf 10671546515) (lf 10671546515)) (node (lf 12416622757) (lf 8486529180390187106332) (lf 12416622757) (lf 12416622757)) (node (lf 69825498701855) (lf 639588120886624268) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023743073) (lf 8117450174931155845132) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 14832345229) (lf 1080987068958376032) (lf 14832345229) (lf 14832345229)) (node (lf 35738221977629) (lf 9150620980841263448104) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449927779) (lf 1071941381091909658) (lf 7449927779) (lf 7449927779)) (node (lf 3260715) (lf 8191075029336124031002) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204363) (lf 3424627) (lf 8707746011679214305340) (lf 1204363)) (node (lf 125905692598437) (lf 126455917625396) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 8486511182484352008250) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 70926084202605) (lf 129754385612908) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 774704907278172292) (lf 1116978478823964700) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812884109) (lf 8265105198911463276568) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120868889) (lf 9372063005305799114848) (lf 8120868889) (lf 8120868889)) (node (lf 16846250171) (lf 8781641045777941495816) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715631349897) (lf 1116994971498381370) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564823) (lf 8264916051025648255006) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 1112518859728715788) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 6051225688587089690638) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282395) (lf 1117024662070427760) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399599773) (lf 7822257251347178405932) (lf 103916399599773) (lf 103916399599773)) (node (lf 8120999977) (lf 1112519960582537248) (lf 8120999977) (lf 8120999977)) (node (lf 3522875) (lf 8117450182627737239578) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3178881) (lf 990899678751719492) (lf 11074084997)) (node (lf 11342766215) (lf 15302459492) (lf 11342766215) (lf 11342766215)) (node (lf 778319) (lf 9298239982621621616704) (lf 778319) (lf 778319)) (node (lf 2023603) (lf 630578723212591112) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 109964250382376) (lf 5570256915) (lf 5570256915)) (node (lf 1071961176664227982) (lf 8264898035527627112476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846151899) (lf 9372081023002843512934) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658288700) (lf 8781289767206029213708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618172539877081226) (lf 1144019867797536832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622761) (lf 8412490009113151242280) (lf 12416622761) (lf 12416622761)) (node (lf 1859683) (lf 846775145766289422) (lf 1859683) (lf 1859683)) (node (lf 3293453) (lf 6936714440123032567822) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843104918) (lf 125354526933016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808193998979228) (lf 1144024268058640428) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16846282987) (lf 1112496872717058108) (lf 16846282987) (lf 16846282987)) (node (lf 3211591) (lf 7231862355198526914592) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 15033524320) (lf 1071986462277091436) (lf 9597689991)) (node (lf 12416524453) (lf 131956428636256) (lf 12416524453) (lf 12416524453)) (node (lf 14698602707) (lf 8265105231896812109908) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 8191047997842755108872) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295441541) (lf 963864887586111532) (lf 14295441541) (lf 14295441541)) (node (lf 131954281644200) (lf 9297996768450533867548) (lf 131954281644200) (lf 131954281644200)) (node (lf 123709890978005) (lf 1112492471180820488) (lf 123709890978005) (lf 123709890978005)) (node (lf 70927023726687) (lf 8707583855704349605900) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521223397517) (lf 1035944475614822484) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844221082) (lf 954873083440300072) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 130307497681061) (lf 1112519959374577678) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375389) (lf 8781532962685419290638) (lf 3375389) (lf 3375389))) (node (node (lf 123705863954589) (lf 131951865233436) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819226783) (lf 9371954890327439704108) (lf 12819226783) (lf 12819226783)) (node (lf 139104127639781) (lf 990899682174271556) (lf 139104127639781) (lf 139104127639781)) (node (lf 3227993) (lf 882793496485330976) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286727) (lf 3244397) (lf 8781532974780047196196) (lf 286727)) (node (lf 29140078370853) (lf 13423181868) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 9371981913024715604014) (lf 1613893) (lf 1613893)) (node (lf 140203907735787) (lf 120958292590684) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 900803497552822404) (lf 1035935126880305176) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59927477723173) (lf 9150341748868272947224) (lf 59927477723173) (lf 59927477723173)) (node (lf 135254830145746) (lf 9150666042126304673878) (lf 135254830145746) (lf 135254830145746)) (node (lf 16712122552) (lf 8117414143935113560072) (lf 16712122552) (lf 16712122552))) (node (node (lf 14429642887) (lf 1035935128759353396) (lf 14429642887) (lf 14429642887)) (node (lf 16443154597) (lf 8855473069064303984668) (lf 16443154597) (lf 16443154597)) (node (lf 105785658228184424664121374) (lf 806232303625043980) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590881) (lf 882782501369053196) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1302559) (lf 1144037459983581280) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 9372026945722454507560) (lf 68723839311901) (lf 68723839311901)) (node (lf 1108016365720846502) (lf 1112492472791433248) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440943) (lf 6936714446720102334490) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3449251) (lf 8707854098070271393852) (lf 1597587)) (node (lf 6641602578041397330052) (lf 136351925076026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495625) (lf 9298194943326812946490) (lf 13490495625) (lf 13490495625)) (node (lf 16175194349) (lf 130853897240686) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 837756401438113822) (lf 1171471) (lf 1171471)) (node (lf 7449468967) (lf 9150593950447406153752) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248956272664) (lf 9298194966416557129828) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 70926889607277) (lf 999873892657643528) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 50031738724379) (lf 109964250579008) (lf 50031738724379) (lf 50031738724379)) (node (lf 2023575) (lf 8264979101420431556638) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 1112519959240359948) (lf 8657838175) (lf 8657838175)) (node (lf 3326211) (lf 8191048001141289992206) (lf 3326211) (lf 3326211))) (node (node (lf 105014166282383) (lf 1135043454868357240) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472885) (lf 8265006130714777223212) (lf 139101174472885) (lf 139101174472885)) (node (lf 1621361844068073512) (lf 1112496871106445348) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3350935) (lf 882790197950447642) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 10470121500) (lf 8781713136357328388164) (lf 13221601413)) (node (lf 11745419399) (lf 16913072252) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 1117010368754810966) (lf 6375989263) (lf 6375989263)) (node (lf 1859795) (lf 6936615357632695353352) (lf 1859795) (lf 1859795))) (node (node (lf 1728659) (lf 1026927928699289640) (lf 1728659) (lf 1728659)) (node (lf 12953444521) (lf 9150341751067296202780) (lf 12953444521) (lf 12953444521)) (node (lf 9224371956933029675162) (lf 135805658841139) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 6936669403027247153164) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129505521691) (lf 125357748936804) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526425) (lf 9371720700947792756776) (lf 12953526425) (lf 12953526425)) (node (lf 15772459235) (lf 882783600276701198) (lf 15772459235) (lf 15772459235)) (node (lf 3244303) (lf 8707601871202370748430) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 139648178307096) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 9298113870836938735660) (lf 4228341807) (lf 4228341807)) (node (lf 68726792478765) (lf 1112511166368432188) (lf 68726792478765) (lf 68726792478765)) (node (lf 3342663) (lf 8781388857392947822624) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 15436177510) (lf 11208351879) (lf 11208351879)) (node (lf 828755251310133384) (lf 126459138850916) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6241820755) (lf 9150593983432754987092) (lf 6241820755) (lf 6241820755)) (node (lf 16443547829) (lf 6051252706886319079432) (lf 16443547829) (lf 16443547829))) (node (node (lf 954848893111255172) (lf 1035935128222482476) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 417827) (lf 963880281889751068) (lf 417827) (lf 417827)) (node (lf 139103322218709) (lf 999897532694511624) (lf 139103322218709) (lf 139103322218709)) (node (lf 1148555360443678942) (lf 7231862344203410636812) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12684861595) (lf 1135023663659057236) (lf 12684861595) (lf 12684861595)) (node (lf 1126004372998078618) (lf 1117002670025932840) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497435301) (lf 720660610760835098) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490079) (lf 8781641049076476379150) (lf 3490079) (lf 3490079))) (node (node (lf 106113677893785) (lf 13423067166) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356260897) (lf 8855473077860397006892) (lf 35738356260897) (lf 35738356260897)) (node (lf 139104396091565) (lf 1062957276212330564) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244381) (lf 990879887542419488) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 990882086565675044) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 126455380754476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459221260487139332) (lf 9298023803242437673012) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 131407411994799) (lf 1071978764487606323) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1155211) (lf 756690508633669660) (lf 1155211) (lf 1155211)) (node (lf 11611185293) (lf 9297933715856727310360) (lf 11611185293) (lf 11611185293)) (node (lf 6510272597) (lf 9150612004428334268512) (lf 6510272597) (lf 6510272597)) (node (lf 8523833403) (lf 846751505326768136) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214797321) (lf 1144021519816441908) (lf 2214797321) (lf 2214797321)) (node (lf 1564857) (lf 9372026939125384740892) (lf 1564857) (lf 1564857)) (node (lf 140202833862871) (lf 1112492471449255948) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926621089889) (lf 990868892426141708) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 52229017165851) (lf 1117018065000661092) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 7084333445201925619756) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584145509) (lf 1112510064977739808) (lf 7584145509) (lf 7584145509)) (node (lf 3408183) (lf 8707601877799440515098) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3391869) (lf 8781650081564498575420) (lf 872488965)) (node (lf 8412526040113556504708) (lf 126456722931776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876635) (lf 8265105220901695832128) (lf 876635) (lf 876635)) (node (lf 2023669) (lf 5903588682303826657288) (lf 2023669) (lf 2023669))) (node (node (lf 9961593105864873598982) (lf 1035914785042776094) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11142328850567594819598) (lf 7895918118056491204636) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8255152219) (lf 9372026978707803340900) (lf 8255152219) (lf 8255152219)) (node (lf 70926889558077) (lf 5682236762817187397644) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10404369013426501156891) (lf 1026927930309902400) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825639465) (lf 8855401012569777553438) (lf 3825639465) (lf 3825639465)) (node (lf 6510321697) (lf 693632415926796302) (lf 6510321697) (lf 6510321697)) (node (lf 3227913) (lf 6051252710184853962766) (lf 3227913) (lf 3227913))) (node (node (lf 122606218076311) (lf 1144052853146370172) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100905971885) (lf 9371810775139363586092) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315742819) (lf 1112511164757819428) (lf 7315742819) (lf 7315742819)) (node (lf 3547567) (lf 990876589007536154) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 13087637548) (lf 8781650099156684619868) (lf 1105927)) (node (lf 1384489) (lf 126458065109076) (lf 1384489) (lf 1384489)) (node (lf 1835208) (lf 1035953272043389028) (lf 1835208) (lf 1835208)) (node (lf 8389599349) (lf 8707502788712033533960) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295441555) (lf 1116999921246863400) (lf 14295441555) (lf 14295441555)) (node (lf 16174653609) (lf 9150359765465805717532) (lf 16174653609) (lf 16174653609)) (node (lf 53332555767837) (lf 1112467182413004808) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104127525053) (lf 8707556834106585333772) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537319477261) (lf 136352864755832) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622809) (lf 7084360464600666636328) (lf 16711622809) (lf 16711622809)) (node (lf 15772442787) (lf 999897533097164814) (lf 15772442787) (lf 15772442787)) (node (lf 3391763) (lf 8117414147233648443406) (lf 3391763) (lf 3391763))) (node (node (lf 35736342732825) (lf 95667980976156) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341855) (lf 8486466138791496826924) (lf 8523341855) (lf 8523341855)) (node (lf 68726792429613) (lf 1112518862949941308) (lf 68726792429613) (lf 68726792429613)) (node (lf 3260747) (lf 8191201133424225517600) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188972292462395396) (lf 16644137080) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1342130966160048162) (lf 139653278580836) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 121510330785989) (lf 9298185950421209350228) (lf 121510330785989) (lf 121510330785989)) (node (lf 974951) (lf 8191075019440519381000) (lf 974951) (lf 974951))) (node (node (lf 954862087519273092) (lf 1135001673426501676) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1466531) (lf 9150539909450900865052) (lf 1466531) (lf 1466531)) (node (lf 1135030266232520916) (lf 1071931485487259656) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9408965512754617893054) (lf 8781388846397831544844) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 121508719730843) (lf 1035945575126450262) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026781) (lf 8486466136592473571368) (lf 35738222026781) (lf 35738222026781)) (node (lf 1062975421309026468) (lf 882803943590625306) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3277089) (lf 999877191192526862) (lf 3277089) (lf 3277089))) (node (node (lf 864779649745649816) (lf 136350046027806) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268288241696) (lf 9150666019036560490540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135039063399415980) (lf 1112519962998456388) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3162463) (lf 8781713116566119088160) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 8781713118765142343716) (lf 1138823)) (node (lf 99517145063587) (lf 139649520484396) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026937276696404162) (lf 963880283903017018) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1144046262788374702) (lf 135804585246814) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 147336437276676) (lf 109961632899100) (lf 147336437276676) (lf 147336437276676)) (node (lf 15906218125) (lf 1117002668952191000) (lf 15906218125) (lf 15906218125)) (node (lf 6510272537) (lf 9298194964217533874272) (lf 6510272537) (lf 6510272537)) (node (lf 16980598971) (lf 8781532959386884407304) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520954929289) (lf 1008913531397734458) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564851) (lf 6346436652957855711262) (lf 1564851) (lf 1564851)) (node (lf 1008928926708973726) (lf 1112510063635562508) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 116061638510497148659695712) (lf 8781713105571002810380) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 52231030431759) (lf 1117019164512288870) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557187765) (lf 6862999537914772619308) (lf 106115557187765) (lf 106115557187765)) (node (lf 7584145449) (lf 1112518861070893088) (lf 7584145449) (lf 7584145449)) (node (lf 3359035) (lf 8191201130125690634266) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 1071960073998024764) (lf 4630618117)) (node (lf 6912548903) (lf 139650862661696) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 9371954901322555981888) (lf 1925339) (lf 1925339)) (node (lf 2007219) (lf 8117197971152999383048) (lf 2007219) (lf 2007219))) (node (node (lf 95667109314694) (lf 1144001176099864606) (lf 95667109314694) (lf 95667109314694)) (node (lf 16040583343) (lf 6346436651858344083484) (lf 16040583343) (lf 16040583343)) (node (lf 14832853203) (lf 9298240003512342544486) (lf 14832853203) (lf 14832853203)) (node (lf 68727329366109) (lf 7231763265011608305676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120409073885339) (lf 1116998270033264704) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825541145) (lf 6862963506918730334248) (lf 3825541145) (lf 3825541145)) (node (lf 123710025212065) (lf 1112477078420455438) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178765) (lf 8191075022739054264334) (lf 3178765) (lf 3178765))) (node (node (lf 122606218043535) (lf 94568200896536) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 1035937877001551916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040960235) (lf 1071955128611618852) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 8781713113267584204826) (lf 3260741) (lf 3260741)))) (node (node (node (lf 73735) (lf 1638539) (lf 1071977666184069212) (lf 73735)) (node (lf 3825541129) (lf 136353804124246) (lf 3825541129) (lf 3825541129)) (node (lf 5839167571) (lf 1117019164847833190) (lf 5839167571) (lf 5839167571)) (node (lf 16980582645) (lf 6051225685288554807304) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537345157) (lf 837764098019508268) (lf 10537345157) (lf 10537345157)) (node (lf 1080969475363537064) (lf 7084387479601361141788) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 12839366271999406669852) (lf 1112477078017802248) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1139548160517701820) (lf 6936696424625011425292) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10478020867438799962124) (lf 139651400097918) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 94905178124558541550665754) (lf 9297996775047603634216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 1062927585371848718) (lf 7852564549) (lf 7852564549)) (node (lf 3244315) (lf 846754803861651470) (lf 3244315) (lf 3244315))) (node (node (lf 10625756967207516225564) (lf 117658213859356) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114341567) (lf 8412724198492798189612) (lf 17114341567) (lf 17114341567)) (node (lf 13429788191944845590572) (lf 103362683437107) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195219) (lf 8117450185926272122912) (lf 3195219) (lf 3195219)))) (node (node (node (lf 92919001325703) (lf 702645114081869848) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (node (lf 14832804037) (lf 8855446079352376918102) (lf 14832804037) (lf 14832804037)) (node (lf 2023655) (lf 6936714436824497684488) (lf 2023655) (lf 2023655))) (node (node (lf 10268893331) (lf 1035923581135798318) (lf 10268893331) (lf 10268893331)) (node (lf 11363716799950966136882) (lf 8486511165991677591580) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1135030266232471708) (lf 98415418540040) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70927023841345) (lf 8191201122429109239820) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 103914654638221) (lf 1135024766928781398) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064438813) (lf 8486529186987256873000) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 999897533902471194) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 6051252716781923729434) (lf 3326245) (lf 3326245))) (node (node (lf 1008911880453062808) (lf 13423149096) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953559225) (lf 9372080991117006307372) (lf 12953559225) (lf 12953559225)) (node (lf 69826572574823) (lf 1112511168515915868) (lf 69826572574823) (lf 69826572574823)) (node (lf 3318163) (lf 8117414159328276348964) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 8117450188125295378468) (lf 155653)) (node (lf 15235080355) (lf 136350717116456) (lf 15235080355) (lf 15235080355)) (node (lf 1614019) (lf 8486529190285791756334) (lf 1614019) (lf 1614019)) (node (lf 110620845065368920025317422) (lf 1071977664975962163) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 110512261111941) (lf 1008913529116033048) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315365933) (lf 139654889193596) (lf 7315365933) (lf 7315365933)) (node (lf 712787) (lf 8855473100950141190230) (lf 712787) (lf 712787)) (node (lf 136905708437688) (lf 8781388844198808289288) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429642899) (lf 963877534721294388) (lf 14429642899) (lf 14429642899)) (node (lf 12685058213) (lf 8855464061865049227292) (lf 12685058213) (lf 12685058213)) (node (lf 69825364418591) (lf 1112467182681440268) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023743041) (lf 8191237151226128269324) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 14832607389) (lf 1117015862219309152) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311925) (lf 9298194933431208296488) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449927719) (lf 98416626499610) (lf 7449927719) (lf 7449927719)) (node (lf 3309867) (lf 8707583863400931000346) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3506547) (lf 8781532987974186729532) (lf 1335435)) (node (lf 125906229469349) (lf 138550545711156) (lf 125906229469349) (lf 125906229469349)) (node (lf 179227241136206) (lf 8486529196882861523002) (lf 179227241136206) (lf 179227241136206)) (node (lf 8657969263) (lf 129750962987116) (lf 8657969263) (lf 8657969263))) (node (node (lf 85771370446980) (lf 1116999920441557020) (lf 85771370446980) (lf 85771370446980)) (node (lf 1062952877763625100) (lf 9150548914451132366872) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120967193) (lf 9372081019704308629600) (lf 8120967193) (lf 8120967193)) (node (lf 16846119099) (lf 990866693402886152) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635278472) (lf 1116999922454822970) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023615) (lf 8855211861385427648542) (lf 2023615) (lf 2023615)) (node (lf 6510338141) (lf 1071933684510515212) (lf 6510338141) (lf 6510338141)) (node (lf 3227907) (lf 6936669404126758780942) (lf 3227907) (lf 3227907))) (node (node (lf 122606352326811) (lf 1135039056821846128) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021037) (lf 9150422824656682041388) (lf 139100906021037) (lf 139100906021037)) (node (lf 8121098281) (lf 98417029152800) (lf 8121098281) (lf 8121098281)) (node (lf 3178813) (lf 8191237158922709663770) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13221568645) (lf 3211649) (lf 8707863109667572662340) (lf 13221568645)) (node (lf 15503532199) (lf 15436677222) (lf 15503532199) (lf 15503532199)) (node (lf 909391) (lf 9298276011418640646208) (lf 909391) (lf 909391)) (node (lf 2056419) (lf 5682236760618164142088) (lf 2056419) (lf 2056419))) (node (node (lf 10109185075051814371347) (lf 954855489308098600) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 11745468585) (lf 8412471988117571960860) (lf 11745468585) (lf 11745468585)) (node (lf 14967070875) (lf 9298276037806919712880) (lf 14967070875) (lf 14967070875)) (node (lf 114852565098911132447113276) (lf 639588121490604044) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286173) (lf 1144021520621748288) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 8486276985408123666472) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 1112492471583473678) (lf 6913040483) (lf 6913040483)) (node (lf 3326221) (lf 7231862345302922264590) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627843104910) (lf 131951596797976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592315) (lf 7896161321232462676012) (lf 4362592315) (lf 4362592315)) (node (lf 1126030764565946594) (lf 990895284127760444) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3227975) (lf 8117306070738196004896) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 15033983072) (lf 10134560903) (lf 10134560903)) (node (lf 11342749833) (lf 136354475212896) (lf 11342749833) (lf 11342749833)) (node (lf 14430134419) (lf 9150548947436481200212) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 8707556831907562078216) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295670937) (lf 1008900883859898412) (lf 14295670937) (lf 14295670937)) (node (lf 1466419) (lf 9371783744745506291740) (lf 1466419) (lf 1466419)) (node (lf 139103322218715) (lf 882803942382665736) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138711704186634747966) (lf 8781370831999322030092) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 103914654638235) (lf 1080980471888609364) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004373065261234) (lf 1026930677478359080) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 125909316706469) (lf 98415821193230) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440925) (lf 882783600880680974) (lf 3440925) (lf 3440925))) (node (node (lf 106113677910169) (lf 136349911810076) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325167) (lf 8486529189186280128556) (lf 17114325167) (lf 17114325167)) (node (lf 130307900350637) (lf 1112510067393658948) (lf 130307900350637) (lf 130307900350637)) (node (lf 3277145) (lf 8191345248612301635616) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286739) (lf 3260781) (lf 882795695508586532) (lf 286739)) (node (lf 55528357437477) (lf 116559775957036) (lf 55528357437477) (lf 55528357437477)) (node (lf 178127595274309) (lf 9298276001523035996206) (lf 178127595274309) (lf 178127595274309)) (node (lf 140203907735783) (lf 135804451029084) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 900812293645844612) (lf 1080971123154092056) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951382) (lf 9372026971011221946454) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 8191201120230085984264) (lf 2056315) (lf 2056315))) (node (node (lf 7895918115861830975622) (lf 1080971125033140276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 9150620974244193681436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105785658228184424395685918) (lf 806234502648332300) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889590849) (lf 8191345237617185357836) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 18144022454295) (lf 1144037463741677664) (lf 18144022454295) (lf 18144022454295)) (node (lf 33538661785629) (lf 9298275998224501112872) (lf 33538661785629) (lf 33538661785629)) (node (lf 135255434215590) (lf 882803943993278496) (lf 135255434215590) (lf 135255434215590)) (node (lf 3375413) (lf 7231862351899992031258) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3187075) (lf 8781641074365243818044) (lf 1597603)) (node (lf 8412526040113757855906) (lf 138550948364346) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490487432) (lf 9298276008120105762874) (lf 13490487432) (lf 13490487432)) (node (lf 1974511) (lf 135805658988654) (lf 1974511) (lf 1974511))) (node (node (lf 1215997190170861574) (lf 878307491057238046) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4228243471) (lf 9150620972045170425880) (lf 4228243471) (lf 4228243471)) (node (lf 1549304248956256280) (lf 9371981942711529554020) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 70926889607229) (lf 8781713103371979554824) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 50031738707987) (lf 954868683447631936) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361316282518) (lf 8412670147600688250910) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338081) (lf 98415686975500) (lf 6510338081) (lf 6510338081)) (node (lf 3383707) (lf 8707556835206096961550) (lf 3383707) (lf 3383707))) (node (node (lf 122606352326799) (lf 1135043458626453624) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557073053) (lf 8412580083304722071596) (lf 106115557073053) (lf 106115557073053)) (node (lf 1621361844068057128) (lf 990890335318802468) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3375425) (lf 8191345245313766752282) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1351813) (lf 13087506460) (lf 1062957272789778500) (lf 1351813)) (node (lf 15503581351) (lf 17047289982) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 1144031966519083094) (lf 7449731087) (lf 7449731087)) (node (lf 1859763) (lf 7231763262812585050120) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1035935127954047016) (lf 10403111059) (lf 10403111059)) (node (lf 16174669993) (lf 9297915703657241051164) (lf 16174669993) (lf 16174669993)) (node (lf 1810525) (lf 806221308240166920) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 7231817308207136849932) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537051025421) (lf 126457260105830) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711688377) (lf 8412499016312405999656) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 1112496869630050318) (lf 15369789603) (lf 15369789603)) (node (lf 3260687) (lf 8781388847497343172622) (lf 3260687) (lf 3260687))) (node (node (lf 18144022470681) (lf 86871887822876) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341791) (lf 9371900847131911159852) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930661) (lf 1062952873400696883) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162443) (lf 738678308409212960) (lf 3162443) (lf 3162443)))) (node (node (node (lf 747680011046158471) (lf 15436636262) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 3959808045) (lf 131956697071716) (lf 3959808045) (lf 3959808045)) (node (lf 6241820741) (lf 9298167936022699835476) (lf 6241820741) (lf 6241820741)) (node (lf 16443416757) (lf 6936696422425988169736) (lf 16443416757) (lf 16443416757))) (node (node (lf 954862087519273106) (lf 1080971124496269356) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 417811) (lf 1035937875927810076) (lf 417811) (lf 417811)) (node (lf 123709890928797) (lf 1112511162878771208) (lf 123709890928797) (lf 123709890928797)) (node (lf 1148555360443678910) (lf 8117306059743079727116) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14832345243) (lf 1008923973604081750) (lf 14832345243) (lf 14832345243)) (node (lf 1548349) (lf 7896161319033439420456) (lf 1548349) (lf 1548349)) (node (lf 134705543946405) (lf 1112477079225761818) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178785) (lf 990869991937769486) (lf 3178785) (lf 3178785))) (node (node (lf 123705863938201) (lf 123155906297886) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222010401) (lf 9150620983040286703660) (lf 35738222010401) (lf 35738222010401)) (node (lf 139104127590573) (lf 1112518863486812228) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277149) (lf 8707863089876363362336) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 8707863092075386617892) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 131952938975276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 8855473082258443518004) (lf 125908377215173) (lf 125908377215173)) (node (lf 140203773452463) (lf 1071978769118249054) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171595) (lf 774704907143184412) (lf 1171595) (lf 1171595)) (node (lf 15906218149) (lf 963880281621315608) (lf 15906218149) (lf 15906218149)) (node (lf 8120885333) (lf 9298185957018279116896) (lf 8120885333) (lf 8120885333)) (node (lf 17114833147) (lf 8117450172732132589576) (lf 17114833147) (lf 17114833147))) (node (node (lf 3825410057) (lf 878307492936286266) (lf 3825410057) (lf 3825410057)) (node (lf 1515687) (lf 9298275991627431346204) (lf 1515687) (lf 1515687)) (node (lf 123710025162911) (lf 882803942651101196) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926621089857) (lf 8707863078881247084556) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 52229017165839) (lf 1135032463510175844) (lf 52229017165839) (lf 52229017165839)) (node (lf 95507501207548606221221916) (lf 8412499018511429255212) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8121016421) (lf 999897534305124384) (lf 8121016421) (lf 8121016421)) (node (lf 3424567) (lf 8781388854094412939290) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 999902479959965756) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 131954281152576) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 181426532859982) (lf 9150548936441364922432) (lf 181426532859982) (lf 181426532859982)) (node (lf 2056437) (lf 6051162634893771505672) (lf 2056437) (lf 2056437))) (node (node (lf 96217938911367) (lf 1080971123556745246) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745419407) (lf 8264852999531353325596) (lf 11745419407) (lf 11745419407)) (node (lf 6241869851) (lf 9298276031209849946212) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492573) (lf 5903597691702104670220) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10404369013426366930962) (lf 1035935129564659776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362543145) (lf 9371909846634584522782) (lf 4362543145) (lf 4362543145)) (node (lf 70925010313249) (lf 720654009127665678) (lf 70925010313249) (lf 70925010313249)) (node (lf 3260681) (lf 6936696425724523053070) (lf 3260681) (lf 3260681))) (node (node (lf 105014032031887) (lf 1144052856904466556) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 954873083708735532) (lf 139100905971869) (lf 139100905971869)) (node (lf 8255283307) (lf 1062947929356861476) (lf 8255283307) (lf 8255283307)) (node (lf 3178821) (lf 8707863086577828479002) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 12483387450) (lf 999920072146010204) (lf 1006706695)) (node (lf 2751782921) (lf 138552693194836) (lf 2751782921) (lf 2751782921)) (node (lf 1966280) (lf 1080989268317175908) (lf 1966280) (lf 1966280)) (node (lf 8389566549) (lf 8781289765007005958152) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147990675) (lf 1135014319756378152) (lf 12147990675) (lf 12147990675)) (node (lf 16174817453) (lf 6862999529118679597084) (lf 16174817453) (lf 16174817453)) (node (lf 68725987057693) (lf 806229004821676040) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703836) (lf 8781343810401557757964) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129505521677) (lf 136352865214584) (lf 51129505521677) (lf 51129505521677)) (node (lf 9150449853405299277976) (lf 9297969753449839362088) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1876069) (lf 1112511163281424398) (lf 1876069) (lf 1876069)) (node (lf 3490067) (lf 8191201123528620867598) (lf 3490067) (lf 3490067))) (node (node (lf 53330676293657) (lf 102265050841116) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575611) (lf 8855401020266358947884) (lf 12953575611) (lf 12953575611)) (node (lf 13429788193594314408036) (lf 1071960072789655603) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293515) (lf 8707709967489032486944) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061028098481635332) (lf 16644595832) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1342130966965370924) (lf 131956831289446) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14832804051) (lf 9298194957620464107604) (lf 14832804051) (lf 14832804051)) (node (lf 974935) (lf 8707583853505326350344) (lf 974935) (lf 974935))) (node (node (lf 2080579607) (lf 1135014320024813612) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 8265105201110486532124) (lf 1466515) (lf 1466515)) (node (lf 1008927827197329564) (lf 1071955126732570632) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70927023841401) (lf 738667313292935180) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10805813389) (lf 1080981571400237142) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311931) (lf 9150548923247225389096) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099004218327990436) (lf 1112496870435356698) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195173) (lf 8781713106670514438158) (lf 3195173) (lf 3195173))) (node (node (lf 1008894837821505688) (lf 138549069316126) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575613) (lf 9372026947921477763116) (lf 12953575613) (lf 12953575613)) (node (lf 1135037413930598572) (lf 107764153057348) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3211615) (lf 1062937481580478496) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1062939680603734052) (lf 1204359)) (node (lf 125905424130211) (lf 136351119769646) (lf 125905424130211) (lf 125905424130211)) (node (lf 954873085387358340) (lf 1035937877941076026) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1144046262788341934) (lf 1071986461069115443) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 147337511018500) (lf 954848892238331932) (lf 147337511018500) (lf 147337511018500)) (node (lf 103915460010125) (lf 7896161310237346398232) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120885273) (lf 9371981940512506298464) (lf 8120885273) (lf 8120885273)) (node (lf 17114816747) (lf 882780302345797640) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805780617) (lf 1035935129162006586) (lf 10805780617) (lf 10805780617)) (node (lf 1466535) (lf 900814494077648926) (lf 1466535) (lf 1466535)) (node (lf 1144037465621479582) (lf 999897532962947084) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 116061638510497148659564608) (lf 1062926486464200716) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 86441664369572614550798358) (lf 1135033563021803622) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472891) (lf 7084360466799689891884) (lf 139101174472891) (lf 139101174472891)) (node (lf 8121016361) (lf 1071944679626792992) (lf 8121016361) (lf 8121016361)) (node (lf 3391803) (lf 8707709964190497603610) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 8191345268403510935620) (lf 4630814725)) (node (lf 6912598055) (lf 14228717652) (lf 6912598055) (lf 6912598055)) (node (lf 1794187) (lf 8855473088855513284672) (lf 1794187) (lf 1794187)) (node (lf 2056439) (lf 8190984947447971807240) (lf 2056439) (lf 2056439))) (node (node (lf 95668115988618) (lf 1144021518340046878) (lf 95668115988618) (lf 95668115988618)) (node (lf 16040452239) (lf 6862945485923151052828) (lf 16040452239) (lf 16040452239)) (node (lf 16846135515) (lf 9372026979807314968678) (lf 16846135515) (lf 16846135515)) (node (lf 68727329235005) (lf 8117206980551277395980) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6862900449933387776138) (lf 1116999922857476160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 900814494748737576) (lf 8120639529) (lf 8120639529)) (node (lf 15101321377) (lf 738668407637180430) (lf 15101321377) (lf 15101321377)) (node (lf 3195149) (lf 8707583856803861233678) (lf 3195149) (lf 3195149))) (node (node (lf 122608365592719) (lf 98966247473176) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 1080973873275338796) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906726115) (lf 1112519960850972708) (lf 15906726115) (lf 15906726115)) (node (lf 3293509) (lf 1062934183045595162) (lf 3293509) (lf 3293509)))) (node (node (node (lf 122887) (lf 1638595) (lf 8781713150650979549278) (lf 122887)) (node (lf 11342766245) (lf 139652339056726) (lf 11342766245) (lf 11342766245)) (node (lf 12470404365078758055954) (lf 1135033563357347942) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16712114405) (lf 6936669400828223897608) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147990681) (lf 878304193461829676) (lf 12147990681) (lf 12147990681)) (node (lf 131953073684648) (lf 8264979100320919928860) (lf 131953073684648) (lf 131953073684648)) (node (lf 12839492374438441861148) (lf 806234502379896840) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9335178535360133824700) (lf 7231844329804901122060) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164998020239958042) (lf 963886881576763476) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 105016045559963) (lf 8265006128515753967656) (lf 105016045559963) (lf 105016045559963)) (node (lf 6778560549) (lf 1112518859862933518) (lf 6778560549) (lf 6778560549)) (node (lf 3277083) (lf 8117450176030667472910) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207516209176) (lf 123155772080156) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325103) (lf 8486511174787770613804) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314358828) (lf 103366106546236) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3424597) (lf 8191237162221244547104) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110511187370119) (lf 774702708119928856) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094009381) (lf 138554572243056) (lf 4094009381) (lf 4094009381)) (node (lf 16443482325) (lf 9150593984532266614870) (lf 16443482325) (lf 16443482325)) (node (lf 2023639) (lf 7231862342004387381256) (lf 2023639) (lf 2023639))) (node (node (lf 10671562903) (lf 1035935128356700206) (lf 10671562903) (lf 10671562903)) (node (lf 11363716797751741530148) (lf 9150593952646429409308) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1826911) (lf 135798813884424) (lf 1826911) (lf 1826911)) (node (lf 70927023808625) (lf 8707709956493916209164) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 121506840682637) (lf 1144031962425442390) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860077) (lf 8855464068462118993960) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 1062934181702950938) (lf 843875) (lf 843875)) (node (lf 3162411) (lf 6936696432321592819738) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 123156577386536) (lf 1335331) (lf 1335331)) (node (lf 106115557171361) (lf 9297969756748374245422) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129856897071) (lf 1062970465587003443) (lf 62129856897071) (lf 62129856897071)) (node (lf 3342687) (lf 8191201135623248773156) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 8191237164420267802660) (lf 286725)) (node (lf 1017911383462019235) (lf 138549740404776) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1728707) (lf 9150611976940543574062) (lf 1728707) (lf 1728707)) (node (lf 110621361578709332567638062) (lf 1071977669606621276) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 110512261243017) (lf 1026927927625547800) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234829) (lf 9150287705672744402968) (lf 7315234829) (lf 7315234829)) (node (lf 778327) (lf 9150621006130030886998) (lf 778327) (lf 778327)) (node (lf 136905708437688) (lf 738665114269679624) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10671546503) (lf 1008913530995081268) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460773) (lf 9150611967044938924060) (lf 134702859460773) (lf 134702859460773)) (node (lf 105785658228184424664186958) (lf 806229005090111500) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023611969) (lf 8707745985290935238668) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 121508719730829) (lf 1117015865977405536) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221912093) (lf 9371981909726180720680) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407143526567) (lf 135800021843994) (lf 131407143526567) (lf 131407143526567)) (node (lf 3326251) (lf 8781370839695903424538) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3539315) (lf 882808889648119868) (lf 1597579)) (node (lf 125906229502117) (lf 105565599039546) (lf 125906229502117) (lf 125906229502117)) (node (lf 179226167328774) (lf 9298185936127558189114) (lf 179226167328774) (lf 179226167328774)) (node (lf 8657969261) (lf 135805524770924) (lf 8657969261) (lf 8657969261))) (node (node (lf 94567463469188) (lf 1134992877333479452) (lf 94567463469188) (lf 94567463469188)) (node (lf 1433647) (lf 9371909843336049639448) (lf 1433647) (lf 1433647)) (node (lf 1549304248956272724) (lf 8855473108646722584676) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9372081034554964132026) (lf 8707863076682223829000) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1269787) (lf 1135009370007896122) (lf 1269787) (lf 1269787)) (node (lf 1368215) (lf 9150359766565317345310) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 1071955127001006092) (lf 70925010329693) (lf 70925010329693)) (node (lf 3252619) (lf 7231817309306648477710) (lf 3252619) (lf 3252619))) (node (node (lf 88521357582479) (lf 1135039060579942512) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138605) (lf 9297996777246626889772) (lf 106115557138605) (lf 106115557138605)) (node (lf 1621361844068073572) (lf 135800424497184) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3277117) (lf 8707745992987516633114) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1155205) (lf 3309953) (lf 8781650085962545086532) (lf 1155205)) (node (lf 11745419427) (lf 16107765872) (lf 11745419427) (lf 11745419427)) (node (lf 647183) (lf 1008923977697722454) (lf 647183) (lf 647183)) (node (lf 2056403) (lf 5903597689503081414664) (lf 2056403) (lf 2056403))) (node (node (lf 1237139) (lf 1008898684836642856) (lf 1237139) (lf 1237139)) (node (lf 12953444525) (lf 8486258964412544385052) (lf 12953444525) (lf 12953444525)) (node (lf 14698569883) (lf 9372063014101892137072) (lf 14698569883) (lf 14698569883)) (node (lf 139105067180253) (lf 5903651734897633214476) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143888236557) (lf 116561655914580) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 9150359772062875484200) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 882783596854009870) (lf 7181492323) (lf 7181492323)) (node (lf 3162383) (lf 8117306060842591354894) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843072142) (lf 136349643374616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592303) (lf 8486457131592242069548) (lf 4362592303) (lf 4362592303)) (node (lf 1941613) (lf 1112510066856788028) (lf 1941613) (lf 1941613)) (node (lf 3260743) (lf 8191093047033168429088) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 15301959780) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 138553498501216) (lf 101716168319113) (lf 101716168319113)) (node (lf 8043744303020015894674) (lf 8412724220483030745172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549813) (lf 8781343808202534502408) (lf 16980549813) (lf 16980549813))) (node (node (lf 14295670941) (lf 1026927928967725100) (lf 14295670941) (lf 14295670941)) (node (lf 434227) (lf 8265006121918684200988) (lf 434227) (lf 434227)) (node (lf 123709890977949) (lf 1112496869227397128) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138711704186634616894) (lf 720652914783420428) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506840682651) (lf 1117009265149542484) (lf 121506840682651) (lf 121506840682651)) (node (lf 9224227824150620029082) (lf 1035937876733116456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134706081079493) (lf 720660606197432346) (lf 134706081079493) (lf 134706081079493)) (node (lf 3490077) (lf 8191345238716696985614) (lf 3490077) (lf 3490077))) (node (node (lf 123705863954585) (lf 138548935098396) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325151) (lf 9150611975841031946284) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091621) (lf 999906881429028932) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178845) (lf 8707854082677108604960) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1161947396767268868) (lf 3309933) (lf 8707854084876131860516) (lf 1161947396767268868)) (node (lf 55528894308389) (lf 123156845821996) (lf 55528894308389) (lf 55528894308389)) (node (lf 178126521409540) (lf 7084387492795500675124) (lf 178126521409540) (lf 178126521409540)) (node (lf 132507192058031) (lf 1062971569863491678) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 900812294652502150) (lf 1116976279800709144) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723149) (lf 7895981166252251250712) (lf 59927477723149) (lf 59927477723149)) (node (lf 135254360342678) (lf 9372062999808240975958) (lf 135254360342678) (lf 135254360342678)) (node (lf 8523849851) (lf 8707709954294892953608) (lf 8523849851) (lf 8523849851))) (node (node (lf 1253401) (lf 1116999922052169780) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 9150666010240467468316) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862875) (lf 1112479277309526028) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889525313) (lf 8707854071681992327180) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 18144022454287) (lf 1035953271707844708) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810925) (lf 9372062974519473537064) (lf 68723570810925) (lf 68723570810925)) (node (lf 135255904018598) (lf 1112496870838009888) (lf 135255904018598) (lf 135255904018598)) (node (lf 3391797) (lf 8117306067439661121562) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 990895280705208380) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 13423345728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745551) (lf 1008916280579457088) (lf 745551) (lf 745551)) (node (lf 1974509) (lf 5239505895649074839560) (lf 1974509) (lf 1974509))) (node (node (lf 1216014782356905990) (lf 963857191004717086) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7449600047) (lf 9150666008041444212760) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 9150666049822886068324) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 1062924287440945160) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10404224882845128286226) (lf 963877535526600768) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515577) (lf 8412679154799943008286) (lf 1515577) (lf 1515577)) (node (lf 70925010329633) (lf 135799082319884) (lf 70925010329633) (lf 70925010329633)) (node (lf 3178761) (lf 8781343811501069385742) (lf 3178761) (lf 3178761))) (node (node (lf 122608365609119) (lf 1144050654123114616) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472861) (lf 9150449846254446313516) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925227) (lf 1112510065246175268) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 8707854079378573721626) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1613957) (lf 10604339230) (lf 1071964472044535876) (lf 1613957)) (node (lf 15503515783) (lf 123159530176596) (lf 15503515783) (lf 15503515783)) (node (lf 16175079625) (lf 1035951073020133472) (lf 16175079625) (lf 16175079625)) (node (lf 1728691) (lf 8117206978352254140424) (lf 1728691) (lf 1728691))) (node (node (lf 10537345171) (lf 1080971124227833896) (lf 10537345171) (lf 10537345171)) (node (lf 16174817455) (lf 8412490002516081475612) (lf 16174817455) (lf 16174817455)) (node (lf 68725718605853) (lf 1112466082901360648) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527037) (lf 8117261023746805940236) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129237069837) (lf 126457260564582) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416524441) (lf 9297942731852075089960) (lf 12416524441) (lf 12416524441)) (node (lf 15772475619) (lf 990890333842407438) (lf 15772475619) (lf 15772475619)) (node (lf 3293455) (lf 738668412804562958) (lf 3293455) (lf 3293455))) (node (node (lf 35736342749213) (lf 92369446043676) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341883) (lf 8265105209906579554348) (lf 8523341883) (lf 8523341883)) (node (lf 62129722662957) (lf 1062952878165819452) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195211) (lf 7231970441589584003104) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 16107266160) (lf 1122313) (lf 1122313)) (node (lf 7181033517) (lf 136354743648356) (lf 7181033517) (lf 7181033517)) (node (lf 7852499029) (lf 8486529211176512684116) (lf 7852499029) (lf 7852499029)) (node (lf 991351) (lf 7231844327605877866504) (lf 991351) (lf 991351))) (node (node (lf 954862087250788484) (lf 1116987274916986924) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1482931) (lf 8412670146501176623132) (lf 1482931) (lf 1482931)) (node (lf 139103322218653) (lf 1062947927477813256) (lf 139103322218653) (lf 139103322218653)) (node (lf 1148555360443547838) (lf 8191093036038052151308) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 103914386186381) (lf 1008923977362178134) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 8265096200508301541416) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008066820260036) (lf 806234503587856410) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211553) (lf 8707863079980758712334) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454621) (lf 125354929586206) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862567457) (lf 9298194935630231552044) (lf 70922862567457) (lf 70922862567457)) (node (lf 1135039063399416036) (lf 1071964470836232243) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293533) (lf 8781650066171335786528) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 8781650068370359042084) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 136350985551916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 9372026952319524274228) (lf 117111478853765) (lf 117111478853765)) (node (lf 1144046262788374758) (lf 1112519964743286878) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1269899) (lf 837755301926486044) (lf 1269899) (lf 1269899)) (node (lf 12684992653) (lf 1008916277895102488) (lf 12684992653) (lf 12684992653)) (node (lf 5839167513) (lf 9371972933313251541088) (lf 5839167513) (lf 5839167513)) (node (lf 16980599019) (lf 8191237149027105013768) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780631) (lf 109964250529850) (lf 10805780631) (lf 10805780631)) (node (lf 1515671) (lf 9372062967922403770396) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 1112496869495832588) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926620958785) (lf 8781650055176219508748) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 52228882915343) (lf 1144039662764933220) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919622172) (lf 9150368781461153497132) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6913040425) (lf 1112511164489383968) (lf 6913040425) (lf 6913040425)) (node (lf 3506487) (lf 7231970438291049119770) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 8781713131959281877052) (lf 4630585349)) (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 9150593972437638709312) (lf 1794243) (lf 1794243)) (node (lf 2007267) (lf 6936606350433440595976) (lf 2007267) (lf 2007267))) (node (node (lf 783713206178758790) (lf 1116979578335592478) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16040452263) (lf 8412426952121298173980) (lf 16040452263) (lf 16040452263)) (node (lf 6376087579) (lf 9372063007504822370404) (lf 6376087579) (lf 6376087579)) (node (lf 70926889492541) (lf 6051171644292049518604) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10404369013426501148690) (lf 1080969473014235200) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543129) (lf 8855464062964560855070) (lf 4362543129) (lf 4362543129)) (node (lf 8657838113) (lf 806232303759261710) (lf 8657838113) (lf 8657838113)) (node (lf 3293449) (lf 7231844330904412749838) (lf 3293449) (lf 3293449))) (node (node (lf 122606218076303) (lf 86871619387416) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905906333) (lf 963880282963492908) (lf 139100905906333) (lf 139100905906333)) (node (lf 893035) (lf 1112518861339328548) (lf 893035) (lf 893035)) (node (lf 3195205) (lf 8781650062872800903194) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 12886040640) (lf 8781713149551467921500) (lf 1543577607)) (node (lf 3825541157) (lf 123159664394326) (lf 3825541157) (lf 3825541157)) (node (lf 1966304) (lf 1117018065336205412) (lf 1966304) (lf 1966304)) (node (lf 8389566517) (lf 639585922467348488) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295474323) (lf 1144021519011135528) (lf 14295474323) (lf 14295474323)) (node (lf 16174817449) (lf 7084360458003596869660) (lf 16174817449) (lf 16174817449)) (node (lf 68725718556701) (lf 1112473779482869768) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703804) (lf 693631317019148300) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 51131384602653) (lf 138551888011388) (lf 51131384602653) (lf 51131384602653)) (node (lf 1531963) (lf 7084387486198430908456) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 1062927584633184270) (lf 7315693637) (lf 7315693637)) (node (lf 3162395) (lf 8707709957593427836942) (lf 3162395) (lf 3162395))) (node (node (lf 10625756950164884652056) (lf 13423050780) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575599) (lf 9150548925446248644652) (lf 12953575599) (lf 12953575599)) (node (lf 13429734148749317144620) (lf 1071960077420576828) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342667) (lf 8781496943784004911136) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1188972293469052934) (lf 16913031292) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1342130966965354530) (lf 136354877866086) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14295916741) (lf 8412724221582542372950) (lf 14295916741) (lf 14295916741)) (node (lf 2040055) (lf 8781370829800298774536) (lf 2040055) (lf 2040055))) (node (node (lf 5838675991) (lf 1144021519279570988) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 9371909845535072895004) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520860) (lf 1071931486091722760) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70927023841393) (lf 7231970430594467725324) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 12684894365) (lf 1117010364661170262) (lf 12684894365) (lf 12684894365)) (node (lf 33539064504365) (lf 9150593959243499175976) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074083391570215076) (lf 990890334647713818) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 1062927585975828494) (lf 3227941) (lf 3227941))) (node (node (lf 1008911880453079196) (lf 139648580960286) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421857) (lf 9298276000423524368428) (lf 106115691421857) (lf 106115691421857)) (node (lf 1135039063399366828) (lf 135802840416324) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3244383) (lf 1071944680835235872) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 8117450201319434911804) (lf 1335431)) (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026930679425286276) (lf 1135017069743407162) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974385) (lf 1071986465699643500) (lf 1974385) (lf 1974385))) (node (node (lf 147337511141389) (lf 963856091493089308) (lf 147337511141389) (lf 147337511141389)) (node (lf 130304812884133) (lf 8265096191712208519192) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967253) (lf 9150666047623862812768) (lf 8120967253) (lf 8120967253)) (node (lf 17114816731) (lf 8191345235418162102280) (lf 17114816731) (lf 17114816731))) (node (node (lf 12416458905) (lf 1080966174479351866) (lf 12416458905) (lf 12416458905)) (node (lf 1466519) (lf 7822194193255813709854) (lf 1466519) (lf 1466519)) (node (lf 1144037465621446814) (lf 1112511163147206668) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 116061638501487749844697152) (lf 1071933685718958092) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 88521357615255) (lf 1144040762276560998) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399665325) (lf 9297969755648862617644) (lf 103916399665325) (lf 103916399665325)) (node (lf 8121098341) (lf 1071955128343183392) (lf 8121098341) (lf 8121098341)) (node (lf 3440955) (lf 8781496940485470027802) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 8707854102468317904964) (lf 9463472261)) (node (lf 11342766243) (lf 14362935382) (lf 11342766243) (lf 11342766243)) (node (lf 1925259) (lf 9150620994035402981440) (lf 1925259) (lf 1925259)) (node (lf 2023651) (lf 8707493781512778776584) (lf 2023651) (lf 2023651))) (node (node (lf 783713206178758790) (lf 878296496611885096) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 900812294920142876) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832853147) (lf 9298276032309361573990) (lf 14832853147) (lf 14832853147)) (node (lf 68726792364093) (lf 8190993956846249820172) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043492070650799079562) (lf 1135012668542779456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 7822194198753371848744) (lf 8120639513) (lf 8120639513)) (node (lf 15101304993) (lf 806234502782550030) (lf 15101304993) (lf 15101304993)) (node (lf 3244301) (lf 8781370833098833657870) (lf 3244301) (lf 3244301))) (node (node (lf 7010483411371519295630) (lf 13423018008) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401632412) (lf 1117002670294368300) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16846266603) (lf 98417297588260) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 1071941382300352538) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 14228676692) (lf 1062971566440939614) (lf 188423)) (node (lf 92919941079177) (lf 125359358771296) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430150867) (lf 1117024662405972080) (lf 14430150867) (lf 14430150867)) (node (lf 16712114389) (lf 7231817306008113594376) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295474329) (lf 878307491996762156) (lf 14295474329) (lf 14295474329)) (node (lf 131954281660588) (lf 8412553052910864777244) (lf 131954281660588) (lf 131954281660588)) (node (lf 12839492372788973043740) (lf 1112479277041090568) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1139544861982818492) (lf 8117288045344570212364) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10478164998020239958028) (lf 1008922877850550356) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 138001528627387) (lf 9150449844055423057960) (lf 138001528627387) (lf 138001528627387)) (node (lf 59930162274341) (lf 1071934784022142990) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293467) (lf 8191237152325639897102) (lf 3293467) (lf 3293467))) (node (node (lf 88521357631641) (lf 125354795368476) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325087) (lf 9150593961442522431532) (lf 12819325087) (lf 12819325087)) (node (lf 132507057873125) (lf 103362683920444) (lf 132507057873125) (lf 132507057873125)) (node (lf 3178841) (lf 8707745996286051516448) (lf 3178841) (lf 3178841)))) (node (node (node (lf 110512261111943) (lf 878307490654584856) (lf 110512261111943) (lf 110512261111943)) (node (lf 3020201997) (lf 139654083887216) (lf 3020201997) (lf 3020201997)) (node (lf 16443416773) (lf 9371954913417183887446) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 8117306057544056471560) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 1080971124630487086) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447589) (lf 9298167905236374257692) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 639588116323221516) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808609) (lf 8781496932788888633356) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 121508719763613) (lf 1026943873429831776) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860061) (lf 9150611973642008690728) (lf 68723570860061) (lf 68723570860061)) (node (lf 909415) (lf 1062934182441615386) (lf 909415) (lf 909415)) (node (lf 3195179) (lf 7231844337501482516506) (lf 3195179) (lf 3195179))) (node (node (lf 303139) (lf 125355600674856) (lf 303139) (lf 303139)) (node (lf 12953559201) (lf 9297996778346138517550) (lf 12953559201) (lf 12953559201)) (node (lf 69826572574767) (lf 1062970470351863900) (lf 69826572574767) (lf 69826572574767)) (node (lf 3514795) (lf 8707709969688055742500) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3195245) (lf 8707745998485074772004) (lf 155655)) (node (lf 1351717) (lf 102266124582956) (lf 1351717) (lf 1351717)) (node (lf 1859779) (lf 9150620984139798331438) (lf 1859779) (lf 1859779)) (node (lf 110621361574202983892762670) (lf 1112519964609069148) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 756688309476966532) (lf 1035911486507892760) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538124849165) (lf 8264898033328603856920) (lf 33538124849165) (lf 33538124849165)) (node (lf 712727) (lf 9298194958719975735382) (lf 712727) (lf 712727)) (node (lf 136905708437688) (lf 7231970428395444469768) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429708439) (lf 1026927929504596020) (lf 14429708439) (lf 14429708439)) (node (lf 16443220149) (lf 9298185919634883772444) (lf 16443220149) (lf 16443220149)) (node (lf 105784551419033653416149022) (lf 1112473779751305228) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590897) (lf 8781532961585907662860) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8117414157133615939724) (lf 1135030264486920288) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311917) (lf 9150666016837537234984) (lf 68723839311917) (lf 68723839311917)) (node (lf 135255904018658) (lf 806234503990509600) (lf 135255904018658) (lf 135255904018658)) (node (lf 3408175) (lf 720660611364814874) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3252619) (lf 8191345264005464424508) (lf 1335443)) (node (lf 125906229436549) (lf 125356808634426) (lf 125906229436549) (lf 125906229436549)) (node (lf 179227241070598) (lf 9150620990736868098106) (lf 179227241070598) (lf 179227241070598)) (node (lf 16175194349) (lf 130850474541107) (lf 16175194349) (lf 16175194349))) (node (node (lf 94568470126730) (lf 1135014318951071772) (lf 94568470126730) (lf 94568470126730)) (node (lf 3154436111) (lf 8486511163792654336024) (lf 3154436111) (lf 3154436111)) (node (lf 1549291054145634328) (lf 9150621013826612281444) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2072701) (lf 8781650052977196253192) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 1144021520219095098) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023591) (lf 9371720695450234617886) (lf 2023591) (lf 2023591)) (node (lf 53332690051105) (lf 1071933685114978316) (lf 53332690051105) (lf 53332690051105)) (node (lf 3318163) (lf 8117261024846317568014) (lf 3318163) (lf 3318163))) (node (node (lf 122606352326807) (lf 1144046259834699888) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138589) (lf 9371783753541599313964) (lf 106115557138589) (lf 106115557138589)) (node (lf 1621357445350457384) (lf 882803944261713956) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3309885) (lf 8781532969282489057306) (lf 3309885) (lf 3309885)))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 999906878006476868) (lf 11074117765)) (node (lf 15503515811) (lf 16644636792) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 1035945575461994582) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 6051171642093026263048) (lf 2056371) (lf 2056371))) (node (node (lf 1269907) (lf 1008913530189774888) (lf 1269907) (lf 1269907)) (node (lf 16174669997) (lf 8855193845887406506012) (lf 16174669997) (lf 16174669997)) (node (lf 16846119067) (lf 9372081028500401651824) (lf 16846119067) (lf 16846119067)) (node (lf 139105067180221) (lf 6051225687487578062860) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537319477275) (lf 117661167542358) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526441) (lf 9297933724652820332584) (lf 12953526441) (lf 12953526441)) (node (lf 15504023779) (lf 882803942785318926) (lf 15504023779) (lf 15504023779)) (node (lf 3211535) (lf 8191093037137563779086) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140077751713934) (lf 138548666662936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 9150539918246993887276) (lf 4362592287) (lf 4362592287)) (node (lf 62129722712165) (lf 999902483382517820) (lf 62129722712165) (lf 62129722712165)) (node (lf 3293511) (lf 8707601881097975398432) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134610055) (lf 15302418532) (lf 10134610055) (lf 10134610055)) (node (lf 12416524425) (lf 139653010145376) (lf 12416524425) (lf 12416524425)) (node (lf 1744981) (lf 8486511196778003169364) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 693629117995892744) (lf 16443547861) (lf 16443547861))) (node (node (lf 810733705035399300) (lf 1035922481624170540) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 483379) (lf 9298023790048298139676) (lf 483379) (lf 483379)) (node (lf 139103053766813) (lf 1112510063367127048) (lf 139103053766813) (lf 139103053766813)) (node (lf 140204578824415) (lf 6936714439023520940044) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10537361549) (lf 1117009268907638868) (lf 10537361549) (lf 10537361549)) (node (lf 1126003273486450842) (lf 1080973873006903336) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 134706081079461) (lf 806232304564568090) (lf 134706081079461) (lf 134706081079461)) (node (lf 3440927) (lf 8707854072781503954958) (lf 3440927) (lf 3440927))) (node (node (lf 123708011454623) (lf 94568603549726) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 9371972904725949218860) (lf 1581121) (lf 1581121)) (node (lf 132507057823917) (lf 1112511166905303108) (lf 132507057823917) (lf 132507057823917)) (node (lf 3195229) (lf 8781641058972081029152) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 8781641061171104284708) (lf 1106053)) (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 178127595151364) (lf 9297996781644673400884) (lf 178127595151364) (lf 178127595151364)) (node (lf 140203907735727) (lf 1112518865231642718) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 900812294652502148) (lf 1116999920173121560) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12684992677) (lf 9150359763266782461976) (lf 12684992677) (lf 12684992677)) (node (lf 135254830145686) (lf 8486529217773582450784) (lf 135254830145686) (lf 135254830145686)) (node (lf 8389615675) (lf 8781496930589865377800) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910025) (lf 1135014320561684532) (lf 1677910025) (lf 1677910025)) (node (lf 1515699) (lf 9298239962830412316700) (lf 1515699) (lf 1515699)) (node (lf 123710025195679) (lf 846775145632071692) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889394241) (lf 8781641047976964751372) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 34636831121435) (lf 1080989267981631588) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810909) (lf 9372080988917983051816) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108016365720846502) (lf 990890335050367008) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359031) (lf 8191093043734633545754) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3375485) (lf 8707863105269526151228) (lf 1089541)) (node (lf 8412526037914533249156) (lf 123158187999296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876623) (lf 1135017070146060352) (lf 876623) (lf 876623)) (node (lf 111830139851395718072385586) (lf 5682227753418909384712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1216014783430647814) (lf 1008893187278503966) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7449468943) (lf 6862900449926877265948) (lf 7449468943) (lf 7449468943)) (node (lf 6376104027) (lf 9298240002412830916708) (lf 6376104027) (lf 6376104027)) (node (lf 68727731888189) (lf 1071931486695702536) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 10404368998033204142098) (lf 1008913531800387648) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543157) (lf 8486466131094915432478) (lf 4362543157) (lf 4362543157)) (node (lf 8657838173) (lf 693632411363393550) (lf 8657838173) (lf 8657838173)) (node (lf 3211529) (lf 693632416530776078) (lf 3211529) (lf 3211529))) (node (node (lf 87421577519247) (lf 1144050657881211000) (lf 87421577519247) (lf 87421577519247)) (node (lf 103915996946589) (lf 9298023798844391161900) (lf 103915996946589) (lf 103915996946589)) (node (lf 7449976939) (lf 999897534573559844) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 8781641055673546145818) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 8707863122861712195676) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 125358553464916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16107962568) (lf 1117015866312949856) (lf 16107962568) (lf 16107962568)) (node (lf 9224480056518695862450) (lf 8190993954647226564616) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147957907) (lf 1116985075893731368) (lf 12147957907) (lf 12147957907)) (node (lf 12953428137) (lf 8486276978811053899804) (lf 12953428137) (lf 12953428137)) (node (lf 68725987057749) (lf 806222407751811080) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 8191048000041778364428) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569883) (lf 131954818703472) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622825) (lf 6862999535715749363752) (lf 16711622825) (lf 16711622825)) (node (lf 15504007331) (lf 1112510063769780238) (lf 15504007331) (lf 15504007331)) (node (lf 3326223) (lf 7231970431693979353102) (lf 3326223) (lf 3326223))) (node (node (lf 35736342749209) (lf 94568469331996) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228243487) (lf 8412679162496524402732) (lf 4228243487) (lf 4228243487)) (node (lf 68727060930605) (lf 1062952874139287612) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244363) (lf 8117414157129253093408) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188963496369373188) (lf 16107724912) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1342104577880981538) (lf 138553766936676) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 12544308438262509879364) (lf 8855464092651374805076) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1040503) (lf 8117288043145546956808) (lf 1040503) (lf 1040503))) (node (node (lf 954862087519223940) (lf 1116999921515298860) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1532083) (lf 8486457122796149047324) (lf 1532083) (lf 1532083)) (node (lf 139103053717661) (lf 1112518859460280328) (lf 139103053717661) (lf 139103053717661)) (node (lf 1148553160883421374) (lf 8707601870102859120652) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 121506572230797) (lf 1026938375871692886) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026797) (lf 8265105207707556298792) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008066820260004) (lf 1112479278249050138) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244321) (lf 8781650056275731136526) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454617) (lf 131951999451166) (lf 123708011454617) (lf 123708011454617)) (node (lf 11806208975238779568160) (lf 9371981911925203976236) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1080994218402152620) (lf 1071964475467087940) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3342685) (lf 999887086797176864) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 999889285820432420) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 138550008840236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125907571875973) (lf 9298023806540972556346) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080995317913796782) (lf 122057804218462) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1155085) (lf 878307490923020316) (lf 1155085) (lf 1155085)) (node (lf 15906349229) (lf 1035937875659374616) (lf 15906349229) (lf 15906349229)) (node (lf 8120967255) (lf 9150621011627589025888) (lf 8120967255) (lf 8120967255)) (node (lf 16980599003) (lf 8707745983091911983112) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893321) (lf 954865384912748602) (lf 10268893321) (lf 10268893321)) (node (lf 2023609) (lf 9372080982320913285148) (lf 2023609) (lf 2023609)) (node (lf 1144037465621479638) (lf 990890333708189708) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70926084087873) (lf 999876091680899084) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 52228882882575) (lf 1080990367493259366) (lf 52228882882575) (lf 52228882882575)) (node (lf 95509714816837451367415836) (lf 9371729710346070769708) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8121098343) (lf 1062947929088426016) (lf 8121098343) (lf 8121098343)) (node (lf 3522871) (lf 8117414153830718210074) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 1062952874743267388) (lf 2483134469)) (node (lf 3154452519) (lf 138551351017536) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 9298167925027583557696) (lf 1925315) (lf 1925315)) (node (lf 2007251) (lf 7231754255613330292744) (lf 2007251) (lf 2007251))) (node (node (lf 86871016292486) (lf 1116999920575774750) (lf 86871016292486) (lf 86871016292486)) (node (lf 12819226767) (lf 9371657643955939688476) (lf 12819226767) (lf 12819226767)) (node (lf 14967087323) (lf 9150666050922397696102) (lf 14967087323) (lf 14967087323)) (node (lf 70926889361469) (lf 6936615359831718608908) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 102815008792731) (lf 1080971125838446656) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 9150666011339979096094) (lf 8120705081) (lf 8120705081)) (node (lf 15101321437) (lf 720654013691068430) (lf 15101321437) (lf 15101321437)) (node (lf 3326217) (lf 8117288046444081840142) (lf 3326217) (lf 3326217))) (node (node (lf 122608365592731) (lf 92369177608216) (lf 122608365592731) (lf 122608365592731)) (node (lf 7084401006900703232156) (lf 1026930677746794540) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 909419) (lf 1071946878650048548) (lf 909419) (lf 909419)) (node (lf 3227973) (lf 999883788262293530) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 13087801408) (lf 1062970466929311836) (lf 2617319431)) (node (lf 2751766537) (lf 126458199326806) (lf 2751766537) (lf 2751766537)) (node (lf 1728595) (lf 1080990367828803686) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 5903651732698609958920) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295670931) (lf 878300894926897196) (lf 14295670931) (lf 14295670931)) (node (lf 105564794618024) (lf 9297969746852769595420) (lf 105564794618024) (lf 105564794618024)) (node (lf 12839492374438441861204) (lf 806232303356608520) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1139548161054572732) (lf 6051252709085342334988) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51131384569869) (lf 138551888470140) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124059) (lf 900822191330246696) (lf 4094124059) (lf 4094124059)) (node (lf 7315693605) (lf 1062947927880466446) (lf 7315693605) (lf 7315693605)) (node (lf 3195163) (lf 8781496933888400261134) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919820312) (lf 116558702215196) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953575583) (lf 9371909854331165917228) (lf 12953575583) (lf 12953575583)) (node (lf 13429788193594314407980) (lf 1112519962461585468) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162451) (lf 846764699466301472) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188972293469052932) (lf 17047249022) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1342130966965370914) (lf 138553901154406) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 134705007206597) (lf 8486511197877514797142) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089207) (lf 720650715760164872) (lf 2089207) (lf 2089207))) (node (node (lf 5838725143) (lf 878307492130979886) (lf 5838725143) (lf 5838725143)) (node (lf 93091568025198314593337380) (lf 8412724189696705167388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135028616763703452) (lf 1112519958971924488) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023841377) (lf 8117414146134136815628) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 14832378013) (lf 1117010368419266646) (lf 14832378013) (lf 14832378013)) (node (lf 68723570860085) (lf 9298167911833444024360) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008066820014244) (lf 1112510064575086618) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309861) (lf 1071934785230585870) (lf 3309861) (lf 3309861))) (node (node (lf 1008911880453079192) (lf 94569274638376) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575585) (lf 9372062976718496792620) (lf 12953575585) (lf 12953575585)) (node (lf 1957999) (lf 999920075568562268) (lf 1957999) (lf 1957999)) (node (lf 3277151) (lf 7231970443788607258660) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597575) (lf 3391859) (lf 8191237177614407335996) (lf 1597575)) (node (lf 125906229436579) (lf 105565196386356) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670170696942895236) (lf 8412670162993851039802) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584211053) (lf 1112519965682810988) (lf 7584211053) (lf 7584211053))) (node (node (lf 1206988891270258692) (lf 1008892087766876188) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130303739076749) (lf 9150539907251877609496) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510256153) (lf 9298276029010826690656) (lf 6510256153) (lf 6510256153)) (node (lf 17114816699) (lf 8707854069482969071624) (lf 17114816699) (lf 17114816699))) (node (node (lf 12416393353) (lf 1080971125435793466) (lf 12416393353) (lf 12416393353)) (node (lf 1564839) (lf 7895981169550786134046) (lf 1564839) (lf 1564839)) (node (lf 1144036915530088606) (lf 1062947927746248716) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162371) (lf 5903651735997144842254) (lf 3162371) (lf 3162371))) (node (node (lf 88521357615247) (lf 1117024658312331376) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021045) (lf 7084387488397454164012) (lf 139100906021045) (lf 139100906021045)) (node (lf 7584129065) (lf 1071944680231256096) (lf 7584129065) (lf 7584129065)) (node (lf 3506491) (lf 846761400931418138) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122437) (lf 3539327) (lf 8781641078763290329156) (lf 1122437)) (node (lf 11745435815) (lf 15034024032) (lf 11745435815) (lf 11745435815)) (node (lf 128657491771530) (lf 9150666030031676768320) (lf 128657491771530) (lf 128657491771530)) (node (lf 2023635) (lf 8781280757807751200776) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 878307491728326696) (lf 1204243) (lf 1204243)) (node (lf 131404458745999) (lf 7822176177757792567324) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967070931) (lf 9372063008604333998182) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419772) (lf 8707502790911056789516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043618171440365453450) (lf 1135014321366990912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 8264916056523206393896) (lf 12953526453) (lf 12953526453)) (node (lf 123709958095008) (lf 738668412200583182) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260685) (lf 720654014295048206) (lf 3260685) (lf 3260685))) (node (node (lf 8191075032088930599054) (lf 123155503644696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298010295745849426076) (lf 1135017068803883052) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16040943843) (lf 882808893070671932) (lf 16040943843) (lf 16040943843)) (node (lf 3162439) (lf 6936714450018637217824) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 14362894422) (lf 1071978765695696990) (lf 319495)) (node (lf 11342766217) (lf 126458870415456) (lf 11342766217) (lf 11342766217)) (node (lf 14698586323) (lf 1135043458961997944) (lf 14698586323) (lf 14698586323)) (node (lf 16712114357) (lf 8117261021547782684680) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147957893) (lf 954857688331354156) (lf 12147957893) (lf 12147957893)) (node (lf 131954281660584) (lf 9150422815860589019164) (lf 131954281660584) (lf 131954281660584)) (node (lf 12839492374438441811996) (lf 846775145363636232) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2089087) (lf 8191075021639542636556) (lf 2089087) (lf 2089087))) (node (node (lf 10805813403) (lf 1026937276360065108) (lf 10805813403) (lf 10805813403)) (node (lf 138001394393243) (lf 9371810772940340330536) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307497681093) (lf 1071955127135223822) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326235) (lf 8707745986390446866446) (lf 3326235) (lf 3326235))) (node (node (lf 106113677910173) (lf 126454307012636) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325179) (lf 9298167914032467279916) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091627) (lf 135802303545404) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211609) (lf 8781532972581023940640) (lf 3211609) (lf 3211609)))) (node (node (node (lf 92919001325701) (lf 109964250251288) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315234853) (lf 138555109113976) (lf 7315234853) (lf 7315234853)) (node (lf 1098999269653364932) (lf 8855464093750886432854) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056889) (lf 8191093033839028895752) (lf 1056889) (lf 1056889))) (node (node (lf 14429659287) (lf 1116999921649516590) (lf 14429659287) (lf 14429659287)) (node (lf 12685090997) (lf 9371954881531346681884) (lf 12685090997) (lf 12685090997)) (node (lf 53332690001951) (lf 806222408020246540) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808577) (lf 846753704350023692) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12684861581) (lf 1035951072684589152) (lf 12684861581) (lf 12684861581)) (node (lf 35738221977645) (lf 8855473075661373751336) (lf 35738221977645) (lf 35738221977645)) (node (lf 843815) (lf 1112518860668239898) (lf 843815) (lf 843815)) (node (lf 3244331) (lf 8117288053041151606810) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 126455112319016) (lf 11208532131) (lf 11208532131)) (node (lf 12953526433) (lf 8486367060699206123566) (lf 12953526433) (lf 12953526433)) (node (lf 69826438291503) (lf 1062970466325332060) (lf 69826438291503) (lf 69826438291503)) (node (lf 3178857) (lf 8781496945983028166692) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p38023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cca8d5c0390aaa42da8d4c4030841469e29884d8a34b044403a51a3832214ac8d0c11103a91cc600f843e80ef209c398807580ee000403a519f88d613628cec1572331466e0da8186a33311ac89750d38122434a8cbc47708e246328cac403009a1082246c5170cf6041c246519390561eca8b7c09322ba146405b845d22dd0d8e17783628eab1d54415876aa32301848625141896e45028c7d18d087d44b633d912ca31b17042df864ea31712dc29c817709e9462625b910f0a35461e29784d6a30b14f42285183821a03a28c0c53917b145fe34c8362a2fb101c3274b5396b20db45a947a38ef620ac3d1517b8a4a136a406c42d100a203441587f90eaa1d040978003013d45e608d8088a2ef100c2149146a2eb119c07647a590321e923a1c7a90e8545ce40c8770a2e320b43f3516f80ce12328b6c67b091945ae85784daa2d3198c36a516782aa136a8b2c09522c7031c36e51618126018405b515f8062026a8aec67b0cee147a8adc67b0cee145a8acc31b0c9616228abc17d03f1455601880708eb720643ad5153a292026a8a8c6bd051a055c2eb914fa0e602728a6c9ad0fd9452e17982f10059452683985d6a28f013423c841a936306940d4832a935b1fe44064941869a048a49ec4390a311e3e34e86770a1a1ba2304c609087d1bb6081848a873b19dc1ef878e86c319dc376430b85de0e74185836100960874063802c8f330bbc3cc4939935a24e449e86f3128124e637f870b136124d649a893913521c344cf514583fa41c28a1c0ad0e8b01bc3a2882b0e59450629c84f4a27f014c89ec09b22771cec416872f00dd1f563ea8432907314f427a479987ba0d823b0c79910721d840ad4b75904e1cc246cc67516e9225633f88708d1319d4344489391b222541bd889291b30df41c888d8900f20b440351398a8e437a54fc0250046004400c80ff153d0d66173812706b144de1738358a26b02540498315062206f241bc839106d1a1e33a8686a26712d40ca812e8f6b20b43da51318f7e2012897c03922520262896c45d091944ae04d9129881a1d0c3d487bc90f7238c47684a310f5449e3e188270e914496222805b013a41f405647af8f5e1ec441a512390721e6242ac84910aa2132890c14d1cad447e33280eea23b090c2c546838cea1a0a342c6750d09179633085e50da5446e11f82c0869f19d41a78684a2330f8c30b41c38cc2070a17cc2e505f1445e33b86930dd121560e68854a22b02540488021002203a407683b3030d268e2f286d8926b268c38587071269268e4d187131279444e2f486d8a223198436b510f8d261b520e1c5e50da906fe0df8321038544360ea910b8e764426416876ca20f19842f2856d0c861b4a882cfd106ae3e02881c6750cb643fc1898682a20319d432f83450d0543fe2a3858a8f1b20cc3c6478f8d3e1bb2395c72b0f1e0c3287ec24b0c1a163287dc64706551eae3d583eea1f319dc1f186ed0dde191c15a832aa1ef1a4c36990f5852e1b5a836c2ef20d943ce17786770d3e193a878c2ed061526b64d489ad0df224e2836c69f20d943be14285b50bad43b634986eaa1d705dc0fc50e983fe093a36ec4bd02791b6636e86330db1439e177869906cd439633a865b0d0d2dae321856e96bf0bbc1b048c58cc61b6a461c8c5119e12744614b5d8cea2daa2bbc679048e153c2c445718ae218d42bb4b5b96be2d6c37e8b5ca1c700042578157210f10cc04f90870f954386188831f04d130fe61f8cc30df233125ecc17708f213ca5e7cbcf092e2f6286fc6670ad943761ec86eca1b705cc86cc091008a028a401c123035a0caa393c72710050296048829f008e029286bd0b521ab42e4404c8090f6f209c3db50d3808a06040514b7586961a22543cb750cea2a1a3efc7b5105a1f7a543ca8716da2dd23c4c2b1061a1e244148792a19f19d486750d18122012405250cf869e1a22866c5550c4a32b2865c6330c8a11fa864c2910149431e1a68b6f81fe048a554c2430b191a1e1a78686953f03ec07c8519087600b254eca9d153e2a8c2488aa896db0d443444b6b86a21a1a550caa116de124c5b64aa1892e12745b54a9d95362a842498a9c9537125c24e8a9aa18b024c05c50c38496151c2c450c18cb61a0285fc091014942f6415877aa1771ce43d9840d08ce027c0a184f6a173155401a840ea16f026c392c73d0e4a1edc20750b58aaa1752859c33f080142c639f90af90321faa856c55d081d42ae2ae803b081d42a6019825700e11e0e3938782a14f00ac01190a58b7210fa851c11b01cd42863168454a13f00ec2078215213b1eec3bbc7f90eed426e25f864ea133055c26d50978c4e16e42f7477d905a1df283ad0750ef94256261843ea0e300dc838809aa127016403846858cb21a12848c833103d1efe41587bea11f1dcc416872ea11b0c343c588390f1d422e131808aa1131dec843c82b0e71421602d80aea107189c22950818afa2ee283fc3e50d26036283ec73920f720ac3a2507982320caa83bc82b0ea941d64168746a0e720343fc8740a0e3084c39e8775904e1dd206cc6770a2a1bb2066c0cd01b200b2837c67904860caa836c3df06d10d961ef869f06c9184e33b86130b1f092c2c7506b970e32dc2cf8b80970f16442ca8b86a0d3164462e506784861622832c0ff0915418e33886731909) (ReplayFast.packedGroup 6 0x151c2c44a9b88962a6a94bd08904e14a564d880b70176019c15b832aa52702dc033832aa5231174245528f8c5217ba946c4b302654326020862904c60b6c8fc82e1056a04848645079895e1362090c12120f149662579258a5171ef4944c74301314a1e39c8098a50b4a0c206527d8ab649f2941c7bf0f654a062ad840ea4ff082c207527d881e15f43d987bf084d49ee0ff82c0a4f3141c93bc7f70f8949d62d4820b0b4949ce3e08dc5013149c633186d6a4df1efc396526d806a49ae3db9238a4d3011c14880a0a4cf1e0c1385265820204140165263a0f602b2930c75b0e9602b292fc74701594976058907504e113363c884cd0bb1496e0fe8270a4b3148c26c52578836199c2b7525588ce46a2929c5b50f294946396924f8f7e1092924d24904e149363f284d8a49747dc04352498f0a1f52923c0490145491620980eca487167c038524182be486a91fc2af04e148f615b8362a47700e491cc46b081948de2598130a46b11d4327483f8f4220fa919c43109b548c60af8832a45f158c2b5864e82330464413521180964842916c81b0c0548ae2598790a45315f42135227884e4896301922390361f1a90fc041243d4886029806ea43f098c043521d86aa09d290dc0c7027948061fb9200a43300c404c51cb8236472a90bc04d08f246a290ac2bb2189472601c840ca2ff121441251638b6a1e42899c053015943269008086a0d3045408e832a970f0aec05d4a9b80a60abc057484580a602ba419c0c701d120c625c84bb0ac6193a416c69f07be0d8a415c195226620a600380ac904f097c133832a904b016c2124823815e0024138482185de4722401c0fb1005207e04890c89033128c54d46e58cde1b92371c66f0dc520462c98b868ffb164c83442f785ca0bda17dc2e505f51f6e0af91628f630bbc8bf47a18f621e823e7c8290f9d1d4e41487528f5320a43ed47298f521ca23c2c7a90f091de63d487788ebf1ea43af474f8f521d3a22dc82d08b51e564168794801b20b40064773905a1dca061c7fd01851d963fe8764900320cc40f472190661c823fcc83310611e6e419879a8fe31fe442247a78ff21e9a3f1c8190fc51c8e41387228fc3209c40047d9904e1f823e1c8270f851f3641587cc8f2320ac3c8471f90561c7a3ebc82b10211f4e41587f08c5f209431747d1904618ba3e7c8210c5d116e3ec845a8f9b1f5c22d44338fa210ca3e5c7cf08651e563e684328f271f4c21947918f9610ca186c79506191d4e3c9830c8ea31e4418640c38ea6030a390c75101850036390800c8e531ca400647238e46003238fc71f001905860b080a2a10b111484251598086107288ec67922391bb623186eca1db19dc87650fd8cf243f287fc67921fd437633b90dc8dbb025436e4b6d8cea2db2860c6752181430e33c90c2955319e4554413b812a04ea09fc095027d050604a8140817b024c05e46e98cee1ba21b4c2ef06d10d9e17783668de319dc37846eb8cee1baa09ec095027911962028464814f024405340a181220282340c6750d011bbe33b86ee8b1719e42c5458f8cf2163a2c3c6790b0d419e33c90668b1319e42c4458d8cf2163220cc4030831107e201841e883b100c20e420585e2081205dc093017502de04980b68147024405150658cf64192244c67b0911122e33d848a891f19ec247442188061082320c64122b1418e3369062a427119c27948178c0a142440b87f790321fda908c32b023a0c04073520f8f6a1cba210c04f08ee15ac210520d8dc233128f0c4bb23c1482e33f8a78816b046c8e6826704be26c405a81f0a2c7024c8b15209890a10cc21287cd105a1f02903c2b30655206e3fc881aa40b1b8430240b59362024c1fb82c90656019c05a520382ee046c0fc51f1823647c2900c3ff23ed47fe01c828b0aba42da8fec72f0e8e01bc056810d031207ca8fbc06323ed47ee142809aa3f30fdc15c82de8e7720b439d91f2a3ef019419551f1a3e203a28fac57d0b4947ce142809ea3e3006c04351ef881e20242ea417b812205ec01e80a2a3db125403751478806451a8f5c06f0e6f1ea439b408f8cfe313a046c08d001e023a8f4c6610da9479e35e84daa12301648aa42bd80b24712119c30d0c5e42443c8422b8466005411540b9812601a415e80b8a3cb117c26451e3835e0caa8f0c4b90c9d477e0058132a35b1e0c3ae4797861a1ec43cb4757905a1d5a3b8d1ad0ee1442601380ec8fcf44243f3441b8806106a8c9c093098606d48c951dd9f2e3b6476481491ded3e5e8ee814502a63e5a8eecfcf029a3dea8edc72f1b8b20b439d4dc39b86371419551d9880a10fa8ebc403009e10728ead01d0d6640921b2c2ef06c9474e49789430dfa24ea3f5c7eb10321ee28e8c4b709e5473e24f84dca32704f400d80b69f573eac785814f1d9d3eae0a581571f55458e0cf9162971f1a741b04b8b97162ddc37e8b8e8ef7464c3bd51cd80c2472e01f8086a39345fc27a51c78e7620b439791c5822201ba8e1d1c302a2051c0aa8ecca387470c0ab814f1d89470e76e814b1efd28be51c8a2f0dfa28d28e0c53309b546fe327918d080e10fa8dec6b50d7a3fa28ddc00f236546e6132811f010d207e40f862ea36346c409951b7808a059c06380eea36b007411651b3803a08a23b4c7fd0ed146c60058274a35f001413a51ad9032)) (q (ReplayFast.packedGroup 6 0x39aa25c001015951262da8274a88f01642125445829a510e01c8098a8834404114543f8dde1ba418886330d0550f6349851121b91a5e28890dd0c8a4192122c02d2296091419546958d2a1a5c21f543b801e007411842bf857e50e60d480baa7cf00dc2ab93e6a86f14f422a54358d2244daa19c65309aa1b02a18c1ed074e1002371c68d0dc550be31986370a22122c1908360a85b182c377542ba8562da45b2859316c550aea1585a10b363142a15cc590b2a3152a14c5b90be1509e3498360a2f712bc8bd5425896e10faa11c0370516026aa10c6290c2d4b3e04d8009259d169e2d387270f8d507e23292f6a83b09e404f541b80b602b2a0cc6a709e1505e2d686a70be1505623292f8a82713cc27c84ad0d4e1e4440285d6a823011c40f493d927a145ca07c3e50dd54cc62dc9331087d4e6e9cd921aa81b12f4993813ca81710e42f7540982ca12f42795407808a0604050523588fa48d2a02c1672435500e018940182a60262931d2630e594ffe3be8dc50b6a0a143ca809b095a001490e813ea35f1df46e285b5050a1e5404e809b025246ba9fec433215e135a9fdc15f0346486a97bc5f50bde1a5497b52a184fa07f495053f98e461cf29fbc1ab016d4fd615280ba8ed31da40cd53f38b7a16ec23b84710c9d203e0c680ac8ef31de440753f1a45216bc9d747218e421d428a2c27d228941c612b827d20e14d462b49350a7df1d0439c87770f7e109c2cc859104254fb60fe8212a7d74b4c8c653e980624f9e2ea93e5a0e6026a9f1c1ab170d4f863d9907b27614f7e26181c4a7bb00d491c53db8e8e4f663da840ca7af16e430c53d58e9e1f529e6c25727994e7683d939ca7a74dfc16180fb23994f463bf8775042548b69168792a79f001c8e253ad8f224eb29e6c0330aae4c7c9e5d08f04254f262428506a78f427410953c5806a11ac8d387eb08194f0e12882daa5bb110c96e53c18e6e01c29dfd207277b06e405b53bb803603b29dcc4c1097e4e329dbc03b0aba10429dac4b3234d4ece3c18276a763016c22280aca75f1f0c3e553ad8fca469a8c1c035081a01bc2339182a75714ac0c9844900b6121428387fb27531d3c999533b82224cea9d3c5b504e14e96359853309bd4e8e1579084a6bf4d7c36e53a189ea13cc33186950c9d4e7e34f83df0dd54e760c49132a7370f7409f5399853242fa9cbc18903a94e563f187c4a7271dc40ea5391855e49729c7c4c7098a4e362af85650c9d4e2e8578432a71348fc83a9084a70f0634899533b80a64cea8d3c46b234d4dfe0309207104e4dfa9c2c743013d4e0e0d781b3104e4e06195937f823e47329bec107091d1f7e20687df094d493625993570a4e41dc926537b896a4de62238790a6d301849b4936ea6ef051425a81910a0e1fcc3fa87570f8604bc0038424a40f02dc90390c4a6eb1c9404f537382a646629b8c47325f14dbe030921ea6db12540ea536b837206ec1955369816e431408f8117240f0f84903536780820184845446388c645b283cc52720f14d960b59363818e04fa9b0d2190579494615e805908821214928535f83664d7621f813f0d420d8a9adc4b709e148663978dc52431087e10f802ca6b30c440e05357832212d409753558b6e09c29a9c04f098e131491791a8a453110c91451e38366478a3d8c0c70f62486a9a8c29304554d3e97c843e8f6304fc0d987b0a69b0a4c116534b905a147a3aac4b3031a04bc3aa81d4a693014c8e3526189660634930812ea68f047c8fb5345803a08ba9a1d18d21294d062da828504ea422404e533fa3b60af299ec18901594cee0c9852b26664ce60ea91730e954cde396907b266520ce0b58832a66b045c19553338892064c0565331880e4afa997c05b088a06340a2932d815a41f404c532b8d9611ec27b53298b72425604a90948f631ec427b532789ee04fc992c3dd0f614c8e969864ea64315a4947531f84ae424a98ec34302454c6e0889220a63300e42aa93178e4a02628d5c28523554c5629284d6a62700f40515311890a4bf2987c485261b15f4623530b807e0222984c0e70cd603a2983d0f101cd4c160d59160a607121492c92ef25f94c064d89160a5ff0d0487852fd888615f421152fb8ab642da97cc5bd25ef16ec327520d8cfe483297ac0e701d219ac87852f38236487a978c427054a15e430b52ef8f861fa2976c48508494bae13e923f8b6e07f491f52e98cfe14a463d50918e7a2dd484852e7a3c2193c2de843ea5cb154c20752e38f2a1fca970c403087d4b7e221857d084e1f0496ec5b70f294b6e221927ca5b3188c33f8718a5af112442252d584a201c2959c44925654b4e0648464a24f009c11640f1884e449c84240eb81e2004c07552d184da2112967d1db22a94b3613e809aa59709e404d52c98062095c940920f22a94b1e2af85650826478427b92c58bc210fa961c4c50c9d4b068ed809aa57f17b495ec6cb23b31b148f091d90c9d4aee0cf9240a573012c116802701d14ade1ed87b0a4ab013492a528f8b720a4c94752b5a3b6457a959c19501594ac68af873920f62a6a957c569242d4ab624c84d8a557371404f52a98012109a953c06103ba06a40d292a5904e021a411c7410e721e0c83d8822a1930a4c86452a38e8e371404e52a18e3e4a7294fc29921a14a7639c809ea537013c2b491a8a533) (q (ReplayFast.packedGroup 6 0x7402880690b1a48a422187c710361c9c2d485a504ae154c803822f045a440416995050b6e1802a83c7e11d2e18ac824861d054a16dc912c443244a531aa81c53514c51f863159049209600bc30e8de91bd615f4a8182a5058e53dc78285b72a0e3d7c33f844300c245843018813102a1df43e187e1084e108c2d28009090a154c138904304fa06e48039207243e0d0c115550788960a9402d92290f921d3c05755038c5641248c88f5f055e540aa82cc3d0e0a325aa81d1911ebe18ac824805b24521f243a7844b015d20763c2881caa03291ca7fc44d14c553f62a38586a9f7011485f54f9a4de01ca510c037259900be16a82d104a218ac8259049155215f45188a11005e3a5c13190070ae229a41078a21220229d438a8a5f089a290a017d4f5005e00c485f8f04a9ef00f485f54f580b2424c9379228a2af0ff48ab54f3834207c2a78c78304e904ce1ab814f026553be0b79312a9db032c0ce813ca9d70c0c11454e982d2464aa73c25d03fe08a2a72c0c5022e03b2a71d0b10139538613182e0a96716dca5945678ace158432754df8cfa44042d485a504a2154c1154817816e43140c482a5102d537635e85af2291536e0c98bbaa8f31114a3c54d98b7250945c7843ea5e3016c83d87bf25e202baa6bc22d04560804182864e8f2716d4141835708661e4c3ad87830266002ca2450ad807642b43dd8783135a15740fe827f0b6a427ca2485d905ea0d5435383bea9ab0a8405353a9a2fe016c9d487c8a9a701642429279084953462598149025d533e0aa8527095e479aa66c151013d532e83b90bd026209bc0c493f4a99300d420654798f7e41ec02d8825015a1204a3c52c980a64b22a63c059084d531629b8450a427050c90954c382860262a60c03102a64d82a5fc40d0fd6135aa5ec4db25134a243f75475a8ea027aa5dc7e929731edc2054277854a09daa5bc3f904c20b82a5ad475013952ce3708600a96301248d454af80ae1caaa56c027002a03b2884c04b221208c2a55c035263552a629a85291fd5529e1ec8a9ca94b0d8c09f45438a8608ca9a2c14528852a761a4840093f703fc8b649b786420c440914385870a13b44db86cf0d9640dc33186590c6e27ec78d853d0a6e3fcc832815113b3278c4eb849313b127ee27690d8870b1b3c33086630d9619941c289b713f63ab481b9345153a52940a1814b09e612f47dd54a5821a00c404f873d16ea00c402c806ea27b014c018913c93f71b2c4db811b1fe6198490b904b070a1b3c81b86650cb2434c78d8151153a00e404f873d0f6e00e408b8637081a103ca5289fb0b42298aa52c49d092245b452c54a193c612744ed549f809603b4a4dc027045d26de36589b7268b434c78d49bba68a021a4dbc6630d96199436794a1070a1984075921702ee05ac8258fbb0072026439c907b20ee4eec756949f01da012c80d949b136e26ec10689c0a93f3fcc81b801b017e527c7ba80b703120d5c096549f831a44cc216812ea77700fc9dd8086953b09e4143822b20350e1686986630d9619941c28f1b153a3ab401894a101321cf45ba949e953b198c33283850cb218dc075803f01da13b4062916d1539528e2228824a60318e43189300a943050c075549f8716526e075817702223fca03bc0770e792ba62498ae88717094403a43858d96526c75686610d9e40dc128810d0cca01d43978dc5242e412c01a86390c62434c78d809902a2026c0a1814b1fe60e2c1c282871f76045450f901b018e096c1fb9210a93b0a1c04f549b8d9e1b2c81b86630cc21964042807f083e412c08d8ff321a63c6c01c815128861cf43db840d148e275424e84ed147d526627494978cc61b4aa4ac51507ca1bbaa49d4931e8615547a454938ab6155c7af40e181c203440165485a45e2da602791a896cb52145b4859716c9498e14994289777014c9318070974b2eec5db859d17792e7e14082831da12e766828d1b032a33fa5cdce8d0296398a5cccb99175e2e741b68ba497332e645cf837717352e661b98383173103e607e80f9005952462cd8a42a91f05dc23c804d01dd4c5e01a806ea13b00e404d474580a61d140574c4593fa168c535482ba0ee41ec224882a842f427410b4a9980724c5a54ac59b148d02ae02980aa8ff31a3437186c10ff220ea549ca93188a2a5424b8a98988b126c24c8c4e9527311454984a3189152361878682a917016c22280b0a913166c5845487a24620baa42c5a30b323162895c0392255520e21c94818cf219dc30a547f80a601c2a3ec04b01cd31a606280e698c710d421d831d00d6452a630c5550aae369a54eca9d1032127e24f8499092a31a224fcc63093e31ea40cc4a11032126c6304b6396c651f462985a118b951f62cf85a318a92d8e5b38b690b3a2d8a17dc397072a0cbc17d547b836a4582a3cc1890a3149ae935873ca8ef0534259812ea8eb42c426c54738966136aa38c46b09ad51be02d8426a897054c0ea876d0ed6371483d944b013151b608280fb011151ae01c9400a8d300f49cc4185830a519e14a80a6a8cb0d341345149a292027aa31c3fd05b951860b286dca8bf130c0d1851889bb1fac26e545d888212149bb545b823a0ffc0fc545988d6515e20687eb09b1515608d803f07ee0ff41ff92f523ee03149525453833e02daa28c19f22c1513e08f944d85fe) (ReplayFast.packedGroup 6 0x40dc40f95952049566640f9025070a3f5c29e902d2b2b11acaca54a1903e40941c28fd7225e528429e9598a9430e147eb881f204a5284accc46b20595286233817709f213cc25d86d50cb25282acbc4672b2b0a148955405819e00b29cbc4e3087d49b6936873ca6bf119c895532780a64cca8c1c16b23050e161c28453103e01b4215507183fa156c83843858c5a207c8129037264e0e142d7861d21ad4c9e99382851dfd0e1681c862b2072207c81293271dfe00d46ef8ddb26be40dc2dc93970f7a1d0c04c809b2806051413c902d1f3e50a43628385012a12f49fdc43f22fb10148be5397a6be40dc2dc881f204a4c9c77f8035081e154c2f78279267e026a9afd3271dfe207c8128035050a026c39e87b721714c9e99390d320594c9e40f9025264e0114088853108d6028c4df80dd14994c9e869932720594cde029933723894c9e088881f204a1484022803524721ee43de91730e6e471402880531eb2028c05b8143272d37760288189016d05be0b784bd0122028c009801726bd06060c080c7097a4c9ca02481fa7f6012440f900103fa434413c8ddd279a40daac9c65d0d015646aa4872cab1f1efcac6c0592451463e201847109c2463a9e1c2a52785562e1518a08a7f74fec77f55898afa290aac2c62b08a54fee0188ddd206e0164142809b0e721cf43df8b7525da48a481990390c56115415e853b1fad4f1e25784410f2148f60cf84c7017648f4ab553318c2e186c1f285c101b14c7e26193faa59b1b7c30a4ddd9bba4a7c77f4ddd9bba40b40188ddf1bb64b3481992df0f921cdc98f90010ad210845b4862d052611c497b52df80b24bb2966cddd205a00c46ef8ddb096e14dc957900104fa4c7c12b872f0e5a53d43b9947920724fb47ac86270aa6024c9984ddda59a40cc02c8ddd207248a46ec87c1095a12cc6e28f9f28064fec7eb4ddd8062100c2dc90951f3e053404c873d16ea4c7c6ee52cd8062016425792ed0f921cdc6ec931f2072377699090009bb3016496f476380b21ce43df92ec879f18b42294339a78e103a0cbd025006a065c39787b52471065e2248053015e02b40cb83cf031213ecac29025006a37646ee807100de0ce411b87530ec64f743dc87bd215e1d0c0868f9f1fae40940af846b0ffe49640258159259a4002ac3c0c70281561605490332aa2560e22480aca7834f043de5581a1b63bfaabfc537089d55f602d93f0aaf71174244557980c24584021842908a2079404455778b5e187c2ea55758c5655ce2148452aae3018490a556f8aa6485aa99c06122c254cc8c8556d83c62a7295bc3a3256d55ae063813aa5db110497646c18d1e1b02ab4c095012247768e191dc8f5f1d0404d46bf860608c21f8c62d0bdd0be632a82f8866f0cdc32883730d1e0fc43d786beaacf0cfcab2c66521e1558e1a58684a26b44d407d8122aac303ec0de555f84fe3b82aaec2630459556e32c8680aab33c6c13f8ef2a26f1a3c89b555787c61bbaaaac3bb2aa70f6c1b455519eb20654819554f87b61862aa6c0230022552e88090cf045d477e0d381ad254909ce85e907704e609bc21891de8c0b112c30246e5a7f2026a348c6910dc948660188053243201c2931c62924c54aae01892aa8cbf0f5c2004345868a197c8785549888a4bc2aa3c3b109ed55160a58357013e0e5c3d2873eaa8718aca1b5541885a02b2a9fc2a505bd54f621d953b8a7a13caa9cc6d10be122b627e8501115954de20289fa90c3218c430802caa6b0424896553387c20224045946d023e08fc19553bb8d02433c880865d277554c632e8b5caa5f291ca96cb6d219e0232a95c48f062a1a22a94d0cf16da021a9e4c4af2791549e0a9809c8d9f1b3c3275521896e5482a92c145013152be02a94aeaa4713d4279843f0d9e1b24239917caa4314dc28d551f82ce0282a8ec17f21b10a6e0b390d8808f011c14d90bea99712cc1ab81330016532aa8dc1b3018e4d72a8cc821027d545e0c480baaa2b14ec22855138b26280a40ec5b703fa09f4301881d04e1181630280aeaa23016c914550f886e00b2a86c053021a06248a1550b84f20b5aa84c11b0119541e27480ee945b3c1414090208fff031c92084c50dba1f86984847f01d100be315904b0fc23a5c3ff95092a1600bc7af82b70cfe28b429d8fdd0222291c5b689bc945b412c82490430dde1e3e3708a4a805f1f8474b80530c564124225950b059a0b1c15295090ffe412c017885b145a21644fc80af04ae1d1c3a68749200e371440d8b7528223c14018806f2a0e16b404c843f03a21e3c7ee8a4b0a761b84821550793f21874301859b2a0e291aa85c7ff0fc23a5c315950aa7471f243a793a2aa1741242be94c70f921d3ca8593a31ebd542e86280690b1a290aa84c7ff08a1541e88090c1045546d600791b48c0b1d3440d86048fff412c33f87fe946300cc98f47ff8c5641242be87e11d2e18ac824861d14623c14a08900704ae16a43ff94df8f7e531e22194c6946311343f08e970c564124825861d0062541c7af844b00a628c415282c7059a21143a3874d0e9237143938b750b5201bc12b810d0132401c0a194df03f2540c7ee4a31aa0e3d7c226862b2092412ca8488d90d121a0418986350cb2162453b8a310e1e297aa84c2af1435541e22687e11d2e18ac824904b005e1874a8390c5001e)))) (q (q (ReplayFast.packedGroup 6 0x2be3728d23001a37b401c82eb05d2050c02d871f0e461ce43a4809b026a36040578189015a112470881a31b3651ac0a88e031ba614dc09040af826a36043728d23001a37b401c82eb05d2016c38f873901361c8c3a487290286486c25684c31c2211243ea826d015d04d63728d23001a37b401c82eb05d2016c39187590e921c7c3d98739288a05147018d9b0a7a04d40ca8e11096e376a09ac2eb05ce550409a4121897a13d43688e26801b1b94691819d001a33c42148db7043610a402181211d220272090ccc905c6050c0a6815702a636046e98d9b018e048408d944f23ee02226dbc00d19e210a48ac86e51a460bac174873922ee380c02d871f006e36dc2b48e1b204a050c6ef502585ce0ba49a0421ba28e380a006c6e51a464094701803100a60bac174800d1b364fe4a01400d888a1b94691803100a60bac17493f90dca348c8128e03006202648af814d02ae36046e980c70436384425786e51a4600c402982eb05d2003439487d50e8e4b42812c6e51a4600c402982eb05d2111438f800d0e5a47146cd853d02ee47f27ebc4b71f3f14e42794f59818e04fc90d83dd007e046ca7692a49dff012ca754e919d2209f46db4e9184c60a046e98303045615a4713c2851c35377e0a6815702a636046e98d9b018e0c0c08d947c9bb7472490994428dcb53ec0cec19d19e2014c13c82eb05d2376c69180310dc9376e13c82eb05ce0ba414882991b6e386c01985b504ea1c8c3bf47a582d645920cec27905ce0ba43d28d23033a380c6ed8db70526386ca2487830e82026c01c91771bd9376e3d28d23006e09e46ed47af8f061eba3d1c42922b106763d28d2319920b8c3d18db71bbe050c0ab8153029a374c6cd8d8107fa046c01f80c703e2513c090819d104e492a3d1c27905ce0ba414782931ba6386ca2487a31d21377e3d28d2304f20b9c1728037013e1d043d38ddf1c360a5c6e983970d6e389a6efc78304f20b9c17494488f4b09e417382e905ca51a414a82911c36374c6db94490aae1dfc3c087750f4a085401d8ded21a6491c70181431bbd3a4617382e502ae377e35e83969bb7016c17582e90dc9209625d938c8bbb016498b4277897a05c427b412182c60d6c0d0813a8233048404481190115048603280630242209c046421b8346130c0b1813c80ef0a8485f403d904a01dc7488277204a10a48ac80430836199c201803d1bbe376ca8a84510a6e40b493e821b00ca43fc4ea8a43030e15f423a93432071086e81b803d1dfe209413b902500ee3a4421484510a6e40b429095151fae114c6ed8ddf008654cc7ac91590836199c201808901160434a25818d1f3e0254261843f0bba15242b7821b01c140de13b902500ee3a442148ddb1bbe010ca998f59089655d481c482580ee3a4413b9025085240dc41290338a7e1142412d03300ee3a4413b90252af23d642249037205a49f402184290836119c92c84850fca1efc412527d80ee3a4413b902508524564021841b0cce00f477f814302a605347eb8f9f0236031c04680e704464bfa8bcc28b013d40de03b8e9104ee45dc81248218a6e2082266c55b153109de03b8e91281a45e42168431095a13348198485095e12d48168f9f02d6031c93e813f0f761ecc1aa87830f7e20949768f59001209dc8c844cda81a45e4218842d00ee3a442668fd7007a3bfc01c941b1f3e051499784b31eb240b48c88537054a115430e809926321d0481b881b0c4e40e42be8602a83750348bc842d00ee3a4493e947b0f663d6483d941aa81b01dc74884cd1fae00f477f8039031245847ac932f03263e7c819927d09861ef490d8743298545e603b8e91099a3f5c8bc8f9f24fa1ecc83d87d3251640cca3d93b11eb14a2e29584850882141a93ec0c7007a3bfc8e4846708d640b40b5940ca2f313347eb803d1dfe00e40a29179081e47242aa846b206e40b404c873920ee1efc097800724524bb481c90330c4e47b629b8454a2f300f477f84cd1fae00e40a2928a899b01dc7488ddf1bb613347ac9161034a06a49bf5001807e45e2266c0771d2200f477f80391bbe376c222805b24fa40048f687bb0f661ef44d687bf0e8648a481c862b219250dc81b902d0aaa16d414284cd23e549f602d8445007a3bfc01c928124fa1ecc81c87bf0c5645fc81993b58a7611529a6c189054a02c28f6c0771d2201048f6801d25e5422e020908aa3db00f477f803900ee3a44940840f2002154c2aa8263269a40da51ec143233128ee2be8a72807b00f403b8e91085240948698a3d205a1fa423587b7081615542ad8a3a947b00f403b8e9108524094989814323da3e7c86d90d31fae4ed48164a3ba06e0294800403da3da3e7c03b8e91007a377c6ed8a3b02f640b498995152a6640ccaa8852313d2078451f4a3b9fae47b47cf80771d2200f46ef8ddb262654b4a998a471eb206344f481bf08a2144c51e8493093628ec06e89bca3db059c03b93131d210e168f6842480ef0e147eb80772b01207e22482a51089065e235925880ef207c81283851fae00d403b853d0a7640b48199199247205343d98f9f20f61efc0cb8f59033e02dc02892ec80ef428403b51ff8856114203bc81f204a00d481b91ff200252840a195992b2a40b4acb804b09f213cc25d86d50cc2199407580ef021a009c118822f04f2094403b809aab2b) (ReplayFast.packedGroup 6 0x3ec0fa56758b5e187c86b5673851e56aab38c7bf22fd59be22582af1047208c04d566d8e921f0c8bf50878966421ab35c0392cd311ac0ab9128accf0a3c17053f982ae4fe2b32c28f1dfd02ae0c482a50155589eb1387b2a53b0d5c0a58273253954fe6e287b51bb52116029872f0e8e455442282512a7d598e1248244acc3054c8e0c6b32381597e01c84f109ea119c0a19128acbb12f40b884f4ab870c0cae147b182d612f43d8438580b20e12ae5c16b2b954d6e29b935aac0300e420791c90aa65802b2dc09f0aa61c92b2cd5db091218dc22e95e5223205d48785657828607c2b2ac52b2bc54db6248936caca705140ea5651829605147e9564f8b5e187c85a5607818a581a061c0c30fa159360bb84f8ac971acc8a4510988824422b24c407040200b2b23c5a11605591625e8140ac8719842ba56418aa60e2a19fc33f065558fe2ad8338ac6f1edc93e5483a90645720b0d63702c1137623584dd27b958f63d993dc8fd71fac0cb563b819211fab1cd14d0bb558de0079452ac6b45b428f5633854a575ab18c30106a551860cf9460ac5f199427c562d9a3a346c4d8562b8b6a1762b14c40f10121762b13c7bf25bd58960c487a4ac471d5c9ab5621804e51f2b0fc5af08861e42b0ec5af08861e52b0dc40d26f21ecab0cc77d0ed9585e1ec86eeac2b01bc038810d04a2527ab09c4af24a5532e0a794caac2310fcb07c6a106cd58360c884b50a11582e0a3960986ae55b2b03c0c7038158163da93dcac074f748064b6f8dda03bc074834316dd5806233949eabff4f7481455fd8b5e175aafdc0ef004e08c2afcc46b1d3d4d8e0b39362abc3047caf055f7875e08baa68c00320ee5342afac7bb135a176aaf9c55d067149262599248abe30bb4178822eabdf0bcc17680ecabdb000ca6848678aaa219aaf5d0352bd305fc050524d80064932af3c2ed05e218e4325856d045d579601f8117018a03a2132c7a51da10976132825d0655501e23d864ea37305a409f41b9837246e4a0355e3890a571aaf0c30128f9577e1ee83baabbb1efc91455db822e031408555d9830613caaebd0ab0f761e0caeac5b504fe496aae8c5af23dd1e4e259814f0f25501ea1a81c08373010403081b9280d46e602080612372478aaa3c0270451501e8dc832aa36f12ccae847798b6a4fb43bc85d88fcf076c3f384de830346dc0b384bd280e551c0c055d386060ee2ae8c14909b1573e9c594ce819703ec06586dcab9b4f1c3f294ceab9712f427b55c9935a1762ae3c191096a141aae2c79b0ea1570e063816928f9561e2619586ab83059cab555bf86ae5122a73c4bd29cd4d9625e9364ab7b14cc1f681d8ab77018421555b9856e02ec1eb82dc843f089c10f51278026449aadbc2ed05e208c2adac261060208aa8e1c05125aa46d27cbc09723863e5aad9ca6914d6165c53655b180720534ad695afa162027a9dec067277956b6259814d09b556ae18181752b530ff41e055a7887217c294ac04b252a08aca1d823104b609840d482f125254a561768301252a0c94ad2c069240d568e15b80ba9f3b3e740a581571f5d3e767ce814d205556867ea81571fcd44a6894809e9ba700e40a583571ba6027aacfc27d05023ffa0d4c2b7035202f2acec4b3095e3982acdc11b2399566614b86d10be953ce36894f32b29565e2ad81fd0671565614b9538ab033f0c7f3935583fa4d5283cc15320f1442625a879087170c0c884822b021a0e2aabec22b28760b2c8625379895e16dc9bc42fd84c20bf29dfc061277d55b625a81910261559e17682ef077d557617982ef027d554608080fb28f955367e1814d1ef15326025822b04620944013947d01de04342338075241e5322057c53d097a031c0579518aa8b11ac8955541836a02daa96c01b016d546e063816900960c0c07752c3898e4b0aa79c43909e953ae21c85f2a9cf024c3d2816b2a35539633f84aaa9bb06ac05d54db8afa4892a69c017005608a217ec2fd0455533633490f0a98718cc3218572a52726c494954b388560f3aa50c67b020e0caaa37c17520d207c2a27c2db05ba0d1c1345205888e481265dc57d0c461b8465d544b8cc215caa22c3f905c150d608b91cc9477188c51d543182ae2a6219cc03b0671506e221957c8fff057c3ff540d850255129fcc28d29b94a8601b92a0a4c30524930475582921d529bbc44126ed0cde3858336a7cf1104a6953a9888a4ea29c6c44929b54d0622394b2a62f0a2c9f352db80764b6a926c14924994bfe01a91c4826712cc09952d1a18255328bfc44522fd4a9601894cc9033043440c528d807e513a631c31b18c54a0619f9430a4fb00ec940521380664a02061c2eb01851b962a886e4a2cb0f5cab65119807e5392844c04129cd40e6222946e8d230f3434850378cba1a0a816c3cd286940961d495669d2303fc89646ed8cf61bb26aec00d1ab9389e31394289c3718b42f84e11860608aa701c5b704e92a0e5408a390e162a0a6f6c3fd05c1377e84482749ba71d042db94f09b6f03ec0e24d9b8a7642826c0c4bd02ca13d2691c6d104ed332625785068dcb1a842e142e9807e400408d815f02324804a7942e3807e046c918421b85d60b9c946419da232185209ac0412ab9048633f8c48815f06841fb81f4801b1b9469182eb05d200346f68039015e510c39c805b0e3d)) (q (ReplayFast.packedGroup 6 0x112499e87fe8c0b032c0558279292e46acba0817704f2525c8d5803900a618142a9840f0f6a14f4aa191fd08960a0481a460584f256d429e94372a861a24140861d206a00f42db867f055e286c30282cd145d525e204817507fa56ac18196cf2d7e0edc12d86992d1e012ca4b80272cee08c2a4bd49701dd5a3e0ba83fd06060edcb4791ab00725b443de87372d8e33bc29e81f522ae0f7483456b380724c6a055c27d015559769d496851f65503e3df917f2d0a3faa055d1ab019602ac01c8fc7281e0264897873929925436235900ca9934ea4b429012a81f46ac0558fc70196054c0a2900d1f2212f43d2818927524ec480987470a6e54fa3f5d00d20261fac91d40ab819602aca07827d235646747fe540fa81e46aca3582871ba23734b9c9028a8d736d46d997392019503e8d5940f25920a1c746540fa3560a047fe40ab819602ac01c91ab04f20ff40ba811b03e20624b98803f2e2614ec86793e1081a49f4233901b01d219fc37689c5092a2962055c0cb2356503cb7d83fd02ea09e401c93dd0f661ef483d87370155503e06591ab281e3a7c964900ca81f05d406591ab2df646ac01c92c907170ff4aa1853d2032455c0fa844b2a19032e8d580cb1ece503c79d96f502a62a642a9838b1ca2098cb3e973e871746ac0658f67281e3cec0a9912f08ce2a642a9946b0e7a2dd4b7a827907165cfaa07d1ab01963d9c13c96f7281e3944b4e91b30aa60c0c54c81571ea9503eb7b91ab01963d9c13c973f235610240ba83032d7e0944a648039081e2a643de814d0e6e3cacb598074819709e48d584092dea032cb9f81832d9d032e8d580cb286e09e48d5862b1ee63dd4a078f3b2cba00fcb7a82630afa14d433f952f089a297c531857728815b3e13196beacbb46ac315940f01975cfc8d5840901962a6489784672d9d032e0c18f3b04f20514b7a8f2b01965afaa07c2792e7e05dc29e8f752cba0ff4b9886c903ea2db4517867f281e2a02b67c5532d9e524aba2c00725d90926122824906555bfe14096feae870a0401e573b86265ceaba0c2811d195cfe1408f54ae7b18b4a1b56858a6e5a12b9dc311058120a61ab818d085e20a40965323a65613dc3629322a83f4bdc064941eae73046c0bb853d2d3607e2217c42d085e46c2b9bc4e90bd95cd614b85f50d9a4bda7cfc4b702ee3e7ab99c15302ae3ccab98c17507fa07e2b97c3ad05c15cb635b917aae5714dc8505729890a14a43708c7cae4f10e427b569b82365a6ca2a51f1a86e05dc29e91f105aa07e2b37c5b72cdd47c601f91f0ae4b11ac7b3527b826a425c93d5703807e046cb815723a6920262b90d28322fd5c7e35b84deae3b11248a1571b8da25664aca95a70b764cac2b951d18a6e4742b8cc1451f595c5e0af80e6a5731ed495c571588fe03aab89c11b07fa37b40469711889a07e2b87c27d1b695c367f2814d1f05483e90793dca83f502ca0f570b873e03bab84c27d20195c1e13e8f90ae0b09f47e35703810e480417040cbab86032c4a057018f7a1cdc8e256ff84fa39e2b7ec27d1ff953262a994c8ad8f00e4b63825128fd5bee13e8e80adf318fc23f5121a24239bab7bd1ab2deb09f47a456f383264ec29a3c03f01164d1c04656f185b60b841ea8a9ca70b4e1407756ef86565b5c16f96ed87b2186295cc40f081a154c23392b8add70a8c16d47b188ce1ec2b6bc2b52dad5ba6131965aadcf4efc18a831126fd596e147803908125afcb3e81432cb55b962da90b4adc705a490d56e18cfe4332b37c0392cdd5b7e02082632dba59f477f93690a965b52b6ec2ed05e208a2b6dc11724955b663d2818927615b5e15c832aaaa3554409156d58c6215b2b69c04b05c256e454e8401060208a4a56802709d6039ab68c40f081a154c23396ce8bf742142fd9038ad9f012c1478303030657eab66c15102a63a221cbc2f5072d5b2e12b93ecad9310ac22953258f4a4d9499295caa307031c8c1433f85da0cfab63c0392cfa0c0c77f8553004e103ca3e87bd021a5b1639b9220ad8704448a156c1851e0e2ab5fc04b060659f477f80270402437c07756bd83fa5122b5dc7bf0e715ae60888535028a0754b5bd10b01315ad61ab9449001604b2972c7b525c95ace08695c2945f1b7c51786ff0e0a298ab58c19f02815abe0b181f0ad5b16bc2aa861f23dd58f6264843ea6f34de4b1e56ab8ef64d52b54c42b2b0948460af9210ad4f1ad4b4142fd851e0bf29c2d385081d589eb1393dc9b6336bc6d89292a5771574b14523da576057c91e53fd88d64ff2b52c4490f215a8e3599682a7cb4f942ed56a18c8a1b4ab3bc6610da542d631290b4accf0944b33565d87fa14f40fa83bd2cba0f7429e967703ea45040e3569f8c5647e2b4ec263236a4bcab4dd201243d46ce025811b04c646cc90f56998b5e18842e956978b5e187c2e940ab80a648848aa810d04a207c405582d6a287014c8a156958cee186ab49c53d240558861819620ad23009c00a80eead1f0bb417783b6ad1b0944af9568b895e3a2a908c0c724215a260f78454ac43588477f56878c424fe2b42c4b728f147c60bb91f0abeb1574afa90aaad071884afe55d18aba1884ae85681935a43bab3fc4672461599e1fe9666a16f154c85b526ba4d6027a9c2c7bd02864e12b3ec28f1c2159ee3539148acf30a148af567783f2) (q (ReplayFast.packedGroup 6 0xd8c3759365038212dc29b85172cbe54dc5785267807e3e7c8c882b7054a45848d58039239a099c16584550a6e581c97a814302d6027c39e87b7259d3e7e2049191054a00e431690a113be098c14996d32b2a5b4477f85ad0f7607ec93349dfa2c2464415b972b2c0e42843168f9f266603ec08f81c102d6277a999c03f239a099c16192f51d0213ac07652fbac6e1cf2967d27d1ffa4a747c8526d850237428fece1d1c3e0caa8f8c19f2d5d46ce2428422a33b1b845335121a86a4e023bdd7051f8e1dec890518384fa36ca6cbcd971b320caa890cfc726aa3fc287dc18329e53e7e14b81832e353a06a6695650be91dee3bd927c9bb7206c3004d5981f607026aac141027a058c1b14b9bad5649f25b3c48f261d1b3e36486ce96cb18ec87d49df80c212f44ef4af18d2a10fc36a8a2f8c6a170a4efc13f2aba0d8c31d9206908b0a14578482982ea0c0c1db442fae663cdc0a88f5087d311cc06480e885f70c0c17d4397a242054c0a28e5e87272d9462e8c570b362d9a17dc04b2aa102b6333847f0c9215ca055c0ab05f60e4c056400b825a04c4005843104e90e4e1c9803901361cf43db840f24fa1ce43df912b23560e5ca86826308d6277c31590390b22165450043978072026c39c91ab281e41ec99792ce872700e404d873d0f6e49f439c87bf2256119c8d5803f023657bc1c9839704c65804180846b1c02277cb4f924a872f11aca354393823647c21c5c591207107661f6853503b102b617d838b015644ac8d58397015a57e48d592b9007244fc08891991fc902b61cb83e9225646acafc804b0072026c39e87b7081e154c5ba912b08ce46ac029913f2c2a043417a923107d620a405691991f5902b601c913f021a014c04d873920ee41ec3a087a70f0637148d5882b2cde0d5c1c9842f07ce02b442281890c5607dc29d905a905356ac1f5c3eb0296055c7d643eb9f360534814439787d2012c01c809b0e821e9c895846723560fac5178e8d1ce646cc4148e6302d6031c9b295cb01de0d5435383969053026c39c907720f61d043c18828945f012c01c809b0e7a1edc207855316ea1ce489584672356014c89f961523060bd42ac9333145e04447c14a2f88ce20ac0888feb281a1a9c9ad4559aca23e6c0a88f8287d744ac23391ab007205dc29e8f9f09e613e425e84b909761b5432c866501d60434832913f173627621f4c03901361cf43db927d16ea37148d58ffd1d025acc7e383e9233a40321f4c05302ee14f4aa191fd0896406217dc38b015646ac01c8f5505f659a47b342fb85f646ac1c58f551ab6355c05580392e723cec0a8809f0e821ce439e87a720ee1edc20684671eaa356c6ab97391e7605441f4960906ae3db49ad86a71eea0fb41ca42fba35602ac8959725235628bc1c58f551e76054454c85590812524c2ad8553015600e404d873d16ea1ce483b87410f4e44ac2338e5105f60fa69928f2a85f705446aa8d592c120d5c7b6935b0d4e503417d839505ea1e2c1f583e9295e5852517d1ab1ca20e2c7aa80ab007228bc7b3815724da027a517d1ab07163d5405580392a863dcc2db80af1e56052c04f87390e7a4dec3db8f6d081a119c7cf40af82ee02ba1c5c0ab07165ba46ed838b051e28bc6ed838b051e525a6edc38b01565ba48d580ab07160a3c7288039013644ac39e846716ea1edcb20840e871702ac01c8ddb07164bec9c654c9a7be04fa9c6d1ab22564e34a8653db875e03b29c6c03923563f1c04d94c90e714b3eb6c965c8717376c1c580ab23560ff4967938d0072156c93e87bb0eee1ef43a1809f0286046c01f81fd27da427c12882f5010e006c073538da01a05d408d81f90a7648ecb909012a59f0e2c1fe96929bb702ac8d5803925f63d221c5c0ab235600e46ed838b01361cf45ba87b724fa3a04b598fc68717376c05591ab0072026c39e87b724fa3a040ba838b2c05376e05591ab007210247288f492926095c967833895e30a04b7e4aef8a5e539255fcabf15de166c57849dfaa2241524e6c05b25b51816b4285370e721ecc6ed43dda942119209ac46727b5032e130825b065502ae30280ab009609e48d580cb04c60f7454c8553026a46d4115820103fe021c2c580db104327342ca89de87bb012c13c82632dba10240a196cf2ca24ae41408dd11f364d943d283dd06c618cc321856d2b6a04d48da81ff0656045c90f40cb8c0a02ac065882104f228bc8d597410072026439e8b7523560a04999c053238a3f4a410c279019602ac3028a2f235646cc41092b9a57205440ab8fe4a5733f4c0a99028a36739cc0a88e8c904346ac3029651028602ac065827900720a040298fd31f364d9425e87a507ba208481781c5271a4ccc07d825125721d1a517d1ab007228bc8d98a99013244bc2a9873d08ce2dd4b6095f8a3670c0c02591ab0072050c8d996c70e5e1ed4aa8c40f081a154c23395faa36739cc0a98e9e945f0c0c8d580390812060cb6896bf0f7a094413087430e6e51fc04c8e73028a398c3d295512b851816055804b04f21024302811b04c65a748d996dd011a154c1848a990ada050c31e97032d365c42302c279019602aca4b8605145e09e4a4b91ab050256ae8cc9028945f46ac5178e9f02ae3a32517c04b23560a040298039081240a4aff814d0f661ef47cd907b0e6e4c7c910902f021a) (ReplayFast.packedGroup 6 0x4d9c01f81a503721024ab8919122c2504415982b70b1a579c6da94a10c6218f433a8d210ada155430f857d2cfa32946538d11089a0b1c1418bce82e700fc0d2957103f6434c0b98b4115e23f2480c8dbb1b72403c2da8db504ce4efc80a93c70fca533c7ff8c6d852a57a2578cb41034a0184ab88d0518da2bc470f4d059a0a3872636c03b03f62d0401f81a52ae236d41288c6d0aaa42ac3dd91218eee3a0613f93ec98db07f4b1f827904f657aa0b9c17326252d060fd803f034a10240309571012631b42b88b411d0219e48c894f70aaa187c2be82c719492d06320914b0aaa2d02740cdab03f536d603091cd286a047c9034daba3224584a7b82b727a53416b19919098db07ec0d2919129ee0acc15b82c318da36d46d9912098db09e41528b9a968315f44c641fbaae206e40fd80611de2069478c8af1ac6643120fdc1fb2ae24644159858d034a10242b882b7054a06e4aeb8d0d1a1644842be85550c3e0b2c65241fbaae24644159858d034a10242b881b903f63bba3f5c813102a1ed43e1840f000248a212fc2832d6907ee2be855b14d106960dc806128d207ec0d481a525e6566c6868d0b04ce097c94941a580c207ec0d4930528d206e42048093040e46448b0862d2142514415981a5286e14840f0803f2b361fac13382c30b6e4c04b1689df1b62085c22384b522961a9c05a93fd1a31277e6838d05065507eea3481b9081231b48508af104c607ec4ef8b4095e3464415995710b1a18b463682b7054a018405b8af104f251a40dc91cd286a36ac08f87eb26fe52842db8675088615f45b884851a3a06d4b958d071a3234b4642c4b30c4648b25b8cb711906168c6424c6d807e464415b82b300c22bc413c946903721024ab88093040e18b485089df0b1a36c45a0914b0fd64dfc318863d0c7e34642b9847f0ab615f42358c6c9b63101c21b85f1289617ba6d5cd0b1adf0104b6e4d6d8afa2fa633f8623196d2bc6a3481b90812464485082a515e2094413189df16821fac0fd81fd26aa00ec2ad93d096834ef429f4af1a3220accab8858d054a18b4a3481b9286a1fac5788b9b03f52bc6a3494350fd600fc14996dd26d219d42be8beb1686168c5f447eba3220adcab88d291a4a4dfa0fdd191056e3434685937e837301848d5919122c20adc0dc81a503f61fac979959b23065c3c41347eb83f645840dc81a528a24c148c882b7056646ac01c806125e6566c13382c905860b2c5b29301286e0da4578814307d61b4c1de477b97c62d042cd8be483f745840dc81a528a24c148c882b7056600e431690a1286e14840f281e726de07ec13c82e104ce1dec6d88d6d1b5612bc235814d28ad1dee13e81fa842f17c42fa85bb0ae507ee8b081b9214207949b781e103ce14843169437034a51448c882b7056600e4204803f2b36094413382c316ca4c041b481fb076e0ef417a86a7042e35b4ad88daa842f49f42ad821683f74bd474080c92e2906e68d58409007e06e43bd826303f609e4b6f96dd24da4da20fdc77b04c606e401f81fb235600e4b2d92b9013e1cf43db840f0aa657c49b48e012cd637423bdc1b923220adc8d587eb277a1dec8c1970f26fd1dee8d581fb037255c48c882a50ef61faca3d865f277a0adc01c922a8fd755c48d59191054a06e43bd81fb1ade5c240a9827d0fd5467e295945c9adf45848c882b72c0e55c48d582a503721dec0fd80391ade06bc8cf922b813e4bec6d98db526fd467e03081432572054c9468dfd1c02481a6b7c0390cbe2bc604f92fb0fd5197e0a99718837300fc0fd91610312464415b82b300721024ab880930c5a42842908af104f235bc9b782632dba043408f81b905c218c431f83e708fe14fc32f947b0a1e0c0cb3e8eff29a6154c013843f081e03bc2d687b30f72050c8b981d71ad636446d08443245535be850852103f600e4933947b277a49ac6d58f9f233e35b68c882b71ade35b49bf526b84fa2bc28cfd23909661ee4857919ea4cf42840fd853e95e318b401f81fb23220adc159916100721024578936f04c60a4cb6e811f03720b84318863f08fe197c181967d1dfe154c013938495e342840fd80390a7e51ec9de8af11b5649ac7cfc1532a992bc6ab8919103f6428429f947b054a00e457892390f761ef43c1874326aa027c0a9814d1f092bc601c8af124fa1eec3c193552b0236b60a28fae9b57464415b8dab1b5a4dfa578d2fb013d07ee2049191056e0acc8b091ab15e209e401f81fb1f3e098cb6f96dd24da06e27cfc1fb15e209e48c882b722c246ac01c884523065c14b87818326fe50d49de81af2bca0b24165970708ce11540a2840d09d21ecc1de907706aa55b413e901283f72bc413c840923220adc1529161007218b4850972b13be4dbc13180fb2da60704b6895951dfe4d943dd85ad03f60d549d94af1a3220adc15991611f3e2bc49b7826301f6047cb2d8b6506c64d940e084b70a6e456cb2f93690c721b52578d191056e0acc8b0957115e2060c93380fb023e2d9437592cf096e14dc28b912d09e54b3e204926716da458407d8af103063e7c2b8803f23220adc15991ab00c2024cb0381c1097a55749bf863d1b6a3894102855b0cfe2644016526795e2060c8c8803f056e45848e682cb08aa14dcb03935f01d12bc6ab891911f3e0adc15991610126499c07d811f16ca))))) (q (q (q (ReplayFast.packedGroup 6 0x30fc6638c40ad671bec38186f51885331e38986ff198d310637d86f31881331e3858cc6986f1bcc37e8c36ad57016c75c569f8aae3ba2b4ec5550ab63bbab4cc03f0ffd5a4e0bf94d4830311e40c0568f897a05ac27946118c22092c9f8568b8e8650028dcc4c7237159be97692772515580eb018276acd7119cae5566989865b8ab2ec04322b2106c33385490add460625b9180acb7530c2f655d98a6e5762b2cc4812ca3193c23a8464ac9f10a4a8a564588525312b20c75f0fa958de0da851aac674f74ae7c03500a65c028cbd1972b9d58b629b84b70da2060c27a56118c4e11521b3c3670d465842b0ac031013d153e123854f0b1558260c693b0ac0b02743a0873f135a42bc919d2330bb1580e0c180c72e164d9293cc449090a49e4a5140ff81fe048c231858b00f60204123802cabff1a04344863506261622a52c0c72bc20254b0095ff219601048fb94a501c6045c195825d03fe08bc016866722f9529606390cb2612570c23f845f2949580631896f8abff193431c847eabf315a43d146bf80961afaaf5c0fb01fa02daaf4c6f3146d574e8c896c8ab9f100ca1255b1a18a0f8405b55ab8a1a10faac1c14d013146c6029818d24c2000c8a1478580a6560a3afc75f0f0a46c2acdc57d1a095606a478e04aae300fc17682f302365c5aab6c6390c9a0bb4179847f01dd559601f847f2ac9428e01f90a2a8d7012c117416582ca51aaab2c11b2bdd5546242885eaa9b0a4c6ba407f8b2e168c4ff407980fe01e4016553388d21f3aa86c04f053a35d26c7c2ef02ae052c6c793651acd497602d925c944b0bbc1768a1f943e28941bb8a36a9f7024420180492295460e1459182a9f30bbc1799644a9e70a446b754af830652ba9efc319063a0bbc179813b27be5572a69c2812cdd533e1498d6e9aeb0bc4176856904612b9e17782f31aea2b9c6fb4d6f84c635baa57c6d12acd508615d85b9284152860c8949d896a4f9a573c4c302812b66573837715b1525e0b8946aa8f70c3c18e8122a8d712f4aae544b81d20d0c0775445a5ee1b2c2fa5419ad163a229c9d39300e946e6063835f237136a60aa8da8a81f0a3cae9540d851a5a9a9fed29109ed4fc62a68588a7a75ab4b2780012bba20129e8d36b2b460caa9dfcaa929fa4ece2bb822ca74f05147d0538d8dc2376e6ed87c6a70b120496952c78806060c8a392c7242d4cfe018933f23f54e0eb0287c08dcb00ac372843ea3d747ac3de53818502027a9bfc2831db14dee210804f2352154c2b185d323c25062412c4b910494dbe1aa8140a683206c9a053698886121496f86e126cf1f143fb8504a5eb09ec97a535f898606d409e5333853253ea982c1b52b0d49b6019926ca60309f49aa52fb818e46e297ac35703f54b3e259814923814aa602c92a788864fc2936c25729e94926257919fa75e4b7a0b9c03302e544c685c8de3a50656326e0c6b32d31169e2be861f04ae155c2d394c69b77016412b94f9245136ae91491310ba936a635e84de9b1b02d48ff4c85a5be3c5a0d4c4af27cd05ce15e828b258102d60d48c852ae202d49b38173085237c26b8c67f090a31ea508ca110135321605a806125e602d49b38429190934162d784430c06204c40a877d0f864aa49d34c85835205cc2db8d051bd606a40b984430cea19e433d80b504c6464431682a50afa2dc42428de728f65cac6b98df5190a378a682c5c5035205cc2db84431b1a18f431880b504c64644a0882a51a2a15b4b3e82850afa187c6e08dbb0c06054440991f30efa00149d34a1180024bb20d4c061012606a405a826300824da43d7d6dd0526579a133c67f0b4906a65088dd6816b05ccab880b50352099c6f841a98352099e05a863d0c6210a43d183cf0add06a605a817323220a946d486750c7a18c433c857303523454a3494f71bd60b0c1638d04835315f4221881d0c4637d205ac17300c255c40498267016a28446f740b59bae099c0b99571007e5b9c05a90451fbe11040d48f0721a651a4636903f2092408c25785b52b9d06a6ab881731fbe5b9c82281a9233e3e9a133c26702e6024c0308a111b4e110c01f9191054a16dc0fe87af1a26434c05190bf1bc2059c13c92491ae11ebe1528da7006e09f43d74a118806010c8a542679b5602d450841a9a32245841599382816b5b9c01f80610352566c05a882704ce4a9cb2c4a119bae28427ffc1911ffd49ae01b949ca4cf2db464b50198a56499a508c17314223b6c8c8916105660adc0c4937f27064ef47658fff1e0528460b995712322458415282b3056e06249bf93d30b1a4e0c9de8a11200a3f6c7d1803704fa051480c4a118afa284413e8fc11ffe3e2a933c48518ed295e2be848514ad48b640285d4a45715242e186330add481e31682e0a39b19fc62c47fb8ebe1fea7ffc4b51ffd406604f8dbb8b6e1d0439c87830f7e36ea3d7c5b70f5e496a7ffc485251649dc97e4dd7808610a4a994dbb84e200249144db584fe0a147744bb78aae2eda688c5570ef534162ab861f16f632942cd8cac979f235c10688e49793191436a4b4181fe123a578c2a526a907ee0fe8e0283730a341458ff6834b0a5ca224173aae210240dc81a502e6098c0fd8af11b6a18c431d863f1a52387c869804705221b6c23f8e071bae11ac35e828317912bc6a088d2483f705cc9b7811f04c6) (ReplayFast.packedGroup 6 0x22b44c4896b0a0622ba456c8ad12f613fc45c4b1f963e2f34590850317c12c7e6078b1f09fa2c9a607c4ff0a022f5a1bfc36f070e0dfc60750318186211413f8ee6a05f0c4c1928122a053100c2af92e6a04f04449c94c3f8dbe30fa61bc6ff186d4086027954c9b63100c6d84819851e52da19bc3c3066d127e40c849ea03f031c9cd4d75809e35d26c7c1511b1d2ef603195da88c7041c5de41038206118a7fec1832a45205e22388169ff702549ae4f5982be3d627e9d5f129ad3e6e21c93a09eab16dc9d7958c9df756342be93410f8d3a3692787389b9f1a6c21f4dcda92a555c05d47358e4e1cd26e5c53129692d9e0c68a558a6211ac25991a728ae53443f2457b818e4e6ca5244b18cfe54ba109d10b2885030e10990211b9e372c52a8e8d016a3d54055805b1df64c4ca0894f702863ff413c803b03fa434c814846b081a1eec3d987b90eee1e0c3df871f215e48fc9769039294640d40308487090618ac9da84550ab63f4c290857b042a469c26f8655096612c40614a55842640840368a5500c22d9c8148d8d885653125b3c05900da084c8108b6701563beca088ffd08564b6cac2903496cf084c81093dd0f721f8c2358a5500c23634290853b1fa600f408894e494ab295496f93832051084e5b38fd31b9a3a3408880591f363bec868941104f23ff412b80331b7607f403990350e5e1ccc31587730fc6115410985210aa652c423396f69f3700c492882bd00c21cbc3968dc50f7e500cac69029206a374631591ec9b7700cc6dd4dcdaaea40d43d1842929fa56226e3d34928052d9e6e38f5516ce3a346e680610a7653749f18455054a40d430e85b729b5373652a92df20521f0429184af27ce06245c392dd2069371e6e690350c56550c22a90290db200f429d80610cfe1214b5a87b114f229fc52c8f9b1b8e4df49204dcd96ce3a349d1958c96cf37446e6804308521e8caba964f023240d40308321063e4a645b34fd1897a013423c87a517b207949184d43831204f2078c6190c2a0a942bc80f094ab295401890d31df5295602c92ed0f921cdc24284fb24a201bc7e9810d0a7a05dc0fc81f311b24df452a84a314b1350629484b526d11d9e7a08d431a8248ba0cdc76703353be601a8b750f6e49fca3f4e8b8c2a06745c74c4d8d66292210cc27922550606359803c80c30864817806126663be2030cc4d203e0184813818126e63f42626c219205e06047e88061204e4a7c77c8e8b04320f3c8174219a11e407c10c8ffb28223be40c08fd100c2409c6268e8b885253047454c4d80c20604847901f204e3f4429882191ff6475cac294fd206215f429f8c4ca11f08647fd941123563be27ccc03300b204447a9c073211e5b2a6ebc03b0aba09fc2da81fd215657cc8f78dc98f660f763df8599207108660309027007a1acc2e286d9040e16d413f821900c2409c35981811fa20a6c7cc8149096647043f689ad0c4a175a10cc2a3142d06060c090db1df106060c080b50432407c8d594b3205d08660c08dc9009a0f7410c903087bb485431582bb170e02e400d845503c207940f380e72dea0b7a10cc181016a3a2c02c92290f8237140188dc907ba49b404d8ffb04f215a494a41819ea6016c2228219203e060474583dd0c5a00f433f87b114f2188c81885b925e24c8439690a91ff5371e37a870d150228d434e90dc8f634304ac9919487bb0184813902f07ba00f436c83e18d66189453d43dda05e0184813862b007a1b6481886b30cfe15f453b95ff14fd08667a98061204e10248d5846b205e18b41e791c90f661efc6e48dc72a2240e421590310af243242dc8615033a509cb2d83608303018481395750852456481883cf205e1b6401e94fd0d6615f462d406180c23f4486d8ef90432060480f421980c23f44a1b853d17b211e490b84bb038659320c0c0611fa214f48d590a1205d018686980611df102be31680aa80c301847a980af1f32060480f8039265d06060308f53015e3e640c6914708521114745816f80625b0a030c0af1f3205146e48dc700c2407c6eb8e8b00624d82030c0af1f320514a21873f22e6024c0e4816f1d1600fc8c8916100c20f840c4937d153244bcb0381c126da217c2ad8467005a50d488c82191ff505be0578f99028a510c39e87b716ea00e42048dc91b8e4c649098a99225e40bc7fd855308ce18b414995b52386574ca0594452b7202dc15980c907b904d62148450815f04d47a98181203e05bc77c8039015e3f4405a8e8b00b2471439787b50f62472209ac181203e02bc25e80a9267a3a2ca778ef900721e94063816b273606240e293b1026a579299ec4450302407c0578fd1006a0444b129142830302bc7e884bd012a4b848bb8e8b02224cf481885b9205e539c7a996fd03023be2b7ec031050a44faa73c40329cd4cf60578fd122ee3a2c02c933d1ea605bc77c8031238a5beeac7872ca67b110c8bb8e8b00b254443e4874f267a1e92b7cd3a32a215bde25592918cfe00f25dec51325212ece5d98bbd09262ed2b7ac2ed068226c2b74ca13142e172c50756e7823605d40f856dfa202039ab69c15724d55b4601b809aad9f5444911d2232d815b1e33f852f0c4a3272b60c61f0afa16bc2218602ad6b12cc29196b3832a49e2afbd5f70459331e30783e30dd5005600e8015011531065418c3fad66)) (q (ReplayFast.packedGroup 6 0x2b741bd8acc9567091c5594a77863e29dc16a906f104e100c21589490ffa253253bc02b003e29dc12782cd140929de12585870c5610dc2f68a7695e716842ce88cc956f23444d0859f132129de86c96ea940b28148358cad14ee329a559c24d19892ac60aa82890d7a45aa526c4d509a62932281c4d509a6319a280cac516860e445c141e987a607a454e44ff851a1af4b0241e983c607a41e984ff24362d7a27fc435247d13f627e84ff15e6140c57f44ff8a0213fc57a44fd95662ac427e8ab694a719fc64f49db80d20acc05e49d78482276c26789d68483279452984d114c908f61a182ed0656090411e8cc581be501210dc24104351e1e3cd8786832f065c97792ec970f14a48ce4a6f84fa4fb23c0c11b2d311dae0188dc68ebb064c29384af24f11d66311867f19891d3633f86b3193d1c9621c86450d3658d2391c5c1087d1aeeb4587ee8d6312cc8e795ac8d5f14bc35995ac8d571acc8bd460588fa521219cc55b04ae0ce22d2c1932e39160e33f8cb68b03108436a4427ad0a1cb2196c4b70c090a6e01a872522bd09ce2dc80b90576508487f80bb0c3241fc2f640f180b6111407842338d02430432c85ec843708f401641fb8a9600b20ebc69b0dd1074e2da94f0831f121429484a4831700e40ab93748303187cb4b86f30b4904ce04990a4826302dc033848e82030e741f281bf038a2e3c080813e8183062c099818103a6030435e86b521b601149cc90d3217e09e47449411031e40441ab81fd2892114c098877f08521edc8559040831f18ac7b5901120b207f40c6844514dd062e099818103a6030435e86b521b601149cc90d3217e09e47449411016a04c6751901106ae07f40198059022251243bf8b75026104ce0c081d301821af435a90d305363ec2098c25700e504b68bf928321550306022939921a60a6c0e9818101823eb435b8fba818301149cc90d30146050c0e9818121b642fc13c8e8906ae47bc94581fd026637ec7008dfd1bfe413c0968f67016a4ef474f803300b204c40c4818b031e02ec5c382a5056e0acc82a826f0656110c3bf9057065a1f0c39184270d621aac0608232826309e40fe812d1ece02d474f8357012204c415282c704e611543b5852124fe415a098c0b51d3e07f405d90c5003e04c482a81fb0efe1f0cac641318c56115482b85210a1e0fb421f81110b5a075cb0c8274825b0d5c0c6844500b604c482a821b0c560a9422a90570a420fb4096421ba91641d413741318b6e4e42096c445031a04c413a877f0f021e0c3db87c30eb645cc3a694a3025a075c9c38003092a3a7c2069575207904c621885ad0262185c3ac85790f8640e2099c1fd06ae09e404886b709661aec357813302621d743ac87830f8607ec137827526660a942d6821b1eea40e42bc861720c1086e22a80bb0e62143c82e413386ae09e40c4818d0316063c7ba80b5017602dc5c382a5056e0acc033826f0efe1e043e1875b0266086c0608e231c4a388475690610656531c19682338b02160c11953338c564182945d411201a1adc80d51ef830201149cc90d303a6436c74491bd8322582c25a87570fe64a2a537c5b714dd3a268de8fe50d6e3fca0c0c1d3008a434ca8e939921b6030c74481811f9d3a2699e80452732547406181d3217e09e486994111d12060480e8ff9007616d48f7862500793a2699e80452a3a074c869939901864ccc9cc80c3217e09e49a48f991d1202d4aba8f5120564d3e15796cea68314ac25a9340a6934e640c080c2a683064422095e32cde1fcc0039622a6675044999533d808a4e64a8e80c303a6434ca088557266706047fc53198aae3efa978c40308554b9e25992a896d718cc5b542058a960812289c51326f94aee3248643099148ce8b8880724653e6612b8f98a53300ccb65529581860d5c7c15281a50203b226fc46b2976137a93fc3ed0222075a8b5d0ab24e61ee4218916aa4e700ec95d525d8b6a4926220924896fb00ac10286490c861544b1e4b7b8c9218d423f4b7981f614540e04a778b322df2398c731218929be157925c940b28145378b7b0b262dfa537c5a10b363292502c5a30b2e16745bc41d3808a434ca8e93990db2074a4c4c403010e10aa1b3c6ed005a042424741d3931229fc0e98a7b06ce28142ce859714de29dc927c54722390d9e0e98a7b1312168c53f41d3931229fc43a829b2a3a02440e9836714552626a088045217e4e644c48a0505a229ec9278a7721ca1644537524fa23a18d43434989931229bc2cf859514f629dc31595fe93131ec42b841d3808a42fc1698a3701460a6ca8e90db149211345328715007a26241b681d31446036c4e3523f96be0d8c06384c71ff51dc620193b9269d1d7e3af87ee8eab05243aa818d000607543b8931aa38711d423e92f6a3234ee4a054b27900e176a590c2572b2d1b2e36285df0d964fea0d5c53b03564ef405d845516422c9c8b65119806249cc81c510b8b724b82847c6190c2a092c2c545e1896e485c23c84032bb24d6c97086610d2a178436a5035837e27a2415c145105535664db8d58905720ac39c9344998306440a2910d2689321e0189250981f14aca504bcd935a58aa593c645097e331c28d4b218a3214742608cc693130d5c7c3497b85da0d04195496b87ae079c0e248b9990e330427e8c98915f0e341bd8c0c915b) (q (ReplayFast.packedGroup 6 0x273a424c6fd162d1c9657d8afd0de62bfa2bbc21f0e0e1bcc588455991362284249889c847b0d0c19f823d2cc60b6a281c1ff04590e460ab814b1aed0de62ac8aca8613048c113c827268d088e1118225a3aa030a111c6b70d6a40f210fcb0f16261bec58b407ba20201ea10dca05045a425c2bb41e983d2086c5628597158d086e2d1948883d32b245868599161503fe2f895a7282901fe1eb8a7680f7089431680e3044a03fc06d807b043e140c1848227043649a41a181e900fe0b4c11182ed06f21b6433f8725007a230c1c8833f0b3619ec550450389f2070c25d84f286f34594ab5926905a60c9c18f90e90032007c8fb8503085618ac2b1867f0db200f41bc843f0e4a0e442cd8aa108c245b21c8c849093a2f141c88c72909332641be8c208e4b2afc24e8af90b362b021bcc5c30c8a1a6c39289fb1092166c1bc8abf093a2be21bccfab163e0e4445c422781b60b4c0f480e30cf2089c1fb811b067e4bc4559843b09e619fc01e89a3112623c449283791149089e2a38a9d063e162a10fc07b043603fc33480db019e089c0f4822505a60c2411180e3144e151c5288955043e100c9df86290ad9255621d841b09e619fc883803d11262552528c24d0b15289e5288acf144e2af42cd8aea959f306c2cd8b5694a32cec2cd8bb8944f0de4948407b843603fc33480db0686089c0f482250612088c0718a2714a201ec2804a5183de2a7418f90ff14a245b4324862d083615b2528c2d3159e2b6c528859b16c12b6e2498c190cfe00f41bc8bb2959f2ba455f4a7188ca1a943274a2783de0d0c10d8123089a422a07fc1e9043608941698309044603fc07191b501be036c11681ff157629c451381ef153a113484589b6944f297451386fd159e12745764acf85a600f41bc8a0e957719dc1ec833e844b01fc10d822305b603fc1128c45061101fe1848223059a2adc03f85a31043166c539407f80fe2802184c22306120b3455b882114092ade1ea867904960cfa410c309059a088c1a182ed1042280c53c8a878b3229d2410c6792dae430a184c1e914520c244108a1494ef2bd40de48c387ae0fdcab591dc904309ac50d450389f21a540e1450183de048a184c22301fe086c1a182ed044a0b4c4328991140a19e4559858b0b1a16fcb7742238436098c98e821b04460b5407f834305da0fdc83795b281ff086c071834305da154c07f82d504c60c241fb906f0a0613f65b4842a861303fc10d8263263903fe2a9821b01c62da428083090aa6086c07f821d058a0b4c502867909223314559807b067e01ac1eb80ba8923154c5798ab681ff086c0258501092203fc22696f081ff086c2808491061207a48b28a9d06460f641ea96f101b6154c8da80bd224e592411680e306860bb4934813b01fe2084b178a7681ff00ac2bb80ff0c52147427e88c3150e2c7c55d855501862b2e76881471dc12aee0178ab985063bd2461c51d015615644618285163d230e03081511fb513f628e84fd00c22a1c055904711863e8a543cf030aaa3c4a53bc82123c213ca410d1dd1041230e1ab8ada912346ac061449184360fdc2a980e316d25a2416984909093212455d8acb06f62ae2424c51d1f562c7c1c8837916b1140652385a113f1124606f811b045a07fc19f8679085650aa184c5530436004401180db0a0208b414982d3140a19e406d843d0876086c071834305da0c24b44956909ee2a7436a831f0c865bbc2c4421b81c60d0c17694cd21e20d1481280db0c62086c00c80230876219427b8491109214045029569059a0fdc12790689093038c812821b01b610ec27b82d52d1255a4424449181c6409410d80db087613dc1a194cd10ca10f487886350c6e0d14176849105aa0b2483796ed20cd124606d80e30a0255a40f788c30b42260c4b2849122da25d2280c8a10b42224210dc34321e218d431880db204a0d14a6681e904360cfc1ec850114ee162c5438acf18462c046538ca919560de4379803c959f319c5364a87985200f454385952a252a1e53a85a117061bcc5c24a77868643c431a8345299a0b54134858b010a1ff62818c5518a2165c62945038ffa290a280c343068a533428082d5059e09a40428ba48a03036c06783d702760d0c878863501be40941a294cd0b160fdc50282d301421dec28085030c5a030c2ab93191dce05147c4450395a2164c567421b868643c431a863101b6033c06f9025068a53340f482ed063e29dc10d8ab3140a0b4c050850323ee01a45718add150e1dea56ed03118522b72571c62d14092a1e50282d3021a1404543450381be036c1a194cd068a033c17680e303d2409487886310c6a29dc10d8ab3140a0b4c050831f0c6630942818ae30a032e342c985a10a012e365fa8ad106fa2e8a571c2cd021a2a740f19455017a2a1e543862d01852b7e59f85a117b92a1e2ab8ee71cf244f47a04503985240c43148a9d021a07bcb26803d0dd62b7c2818b8b0b42165465e4503807a140c33f8a870dee2e32281c5950416140c7fc4adf8cfe2c2c2ca8ac895b72b6c56f86fd15c530a6614837b07222aec2d08ade985330a41bc8acb0b422c4a614cc290b2a2d62612ca0505a62a740f7877b196a2b7656e839106f2309265ac77b140a00f481886290dd632cc6338a68996732d465986f71921319e2cd89fc95eb532409d4add960e) (ReplayFast.packedGroup 6 0x22e032808a81bf208453c407f91be238c24e88ec80f701ec18182030cd2038c06f807f0ae610a44eb407f80f6080c1a1807f059a06f431e85470a960fcc176833f23ee093a03fc07f08a906f604282d5042d01fe1a1807f05aa2834229407f846a113403d80e301be0c0c10181bd00fe19a420d85730a8e524219dc4c325f506f60de8235840619a403d83a507520d0c18182170a0208d411ec4290ae108d62f884290a9215ca10bc0df01c6106c03d8303040619a41d283a903d3085c2b841bd889a27e2067d7272a7101fe067807f220201ec1cc8a1b04d628a207fc04f0835033e880807b075229fc0f481ef156e06f403f910100f60e9c1cc80ff019e173c1b586771b4a3894a6a8d2d028a2a0453a883f145107a6166910114f103fe88086f5019e19dc54040cf87aa0b340719101040619a403d83a507520bb406f80cf060603fc438823c837b01ec1d39101037a0b340f441bd80f60e9c4e8807f00f60e9c1cc826b13a5049637a8b1480ff01ec1d283a7139e01ec1d283a9142e440403d83a5142a01ec1d28399140e01fc1e6807b074a27dc34782e70cda194c26a807b074a0dac19d812507960d643ce87a1106a1b0437981bd15761a5c11a875301ee2f4c2268bb4837b01ec1d28bf3089a2f02092c65309aa01ec1d2836b037a11bc0928a1888df1e8441a86c10de628620dec07b074a13444f341258d1e1bcca19882f106e0494591844d163501fe0f780e3220201ec1d2839906d62cf45e38ba106761a3c0de8bcb0de601fc265846f205a05240a6951d1dc911be3cd883b0d2213ec29f41bd81c601ec1cc83a517420b9c8808bc70cda0dac55d869709a208d45e18b1d07960d6407b95c480ff07bc071807b07320e945d0868f22022f1c32883a706d60d0c360882f22460d640918b1d019e13e40de94e900fd0f36071910100f60e94509807b06d60e641d2910101c628fc5138653079a1a5c268846f0e0e168c59c896b163111be3299101040601ec1d2839906d62e8c5ea82e70d1e19cc22c8b2506b21e743d087a90f9e20d42a086c30b8a19a4181846f081215d2268c3d90a2a0d848dc88b8879b194c880807b074a0e641b58a0917462fdc37a83cd0ff217f42fc84d094131c1c504882f224620dc2d18b4916721a340928359163128fe880807b074a0ea45a385a317e9289e26a8a13967a168c5e3483f879a17e4816883f0dc507a655b81e8941b02142804125a05a1a4409284fb117128263298a0c93af106c2b940ffaa6e03fa267c27d1f3d107e4eb8f0081ff100c20380ff0ae9090634e909a8407038c040c0df00f60e941d380a10406020420f83031412289c1d484cf142628fc0f78240947f3b8476d855d1dad284e1a1807b074e0e94513808114120c0c06f841f0142133c50981c905da0fcc1844a139a4234342ae8d14899f01ec1d483a70406133c0f780df074a0284040841f019e28241cc8343024602d403f956b14263b6c762846b15da2cac0938c1e9427293c2358ecb1d7205240c68ab484070204520808101be107c03d83031412080c51383a5074e02847868f010aba3baa506c6c128661a345d3465f8cbe5c32505c2852e0928261a18a0d03de048c040807b07520e9c1d28a09141628340f78203144e0e640678303016a01fcab589d502a63e7c145970c9417285c4e784d5141528260408a4100f60ea41d2808114122944040807b074a284c5044a0da20201ec1d28a0d00f60e9c1d48241147d29462e88a48947f4404040807b075228fc5248a130ba22a845364a138406289c03d83032e1125ae3478359290e1b02040d101010113465ca8ab717d5020603d83a506861344040850114190206268807b074a0e9c1d4808514261344040896b0406289c03d83a5074e0e641fe83f3016a033c1818af5016a02ac3d18a71200640f42ab8acc92d701ec1d283a70142080c5138f0d06063bac85687a31e0113461018a2700f60e941d383a914a213445598085010225ac0508abd1e223c341fe85d11dba0c0c29a8eeb04162dda55ec203144e01ec1818abd05165c2255ec28520192ace03d834307fa048a4b5c07b074e289c528808507fa0fcc0678303073202d403f8af5075225ac52e8aa1893a293a538c0ab13ad294603d83a506861404042844d05b62adc50244d180f60e9c1d48240899f13442674a13848211345098a150b4627da506ca0d142a127450543d7887a543a0dec3d7016a06f24f1d55f1dad25ae53f8a0314da278c2e8820b1f21080e067820289f302d44b5420389f201ec1d383a9040614dc832846127f9080e53884f9040619d433c8a51010a11345024a518cea19e422982d52855080e27c80e300f60e9c1d4820307b214dc5c784f6840701ec183807b07520e9c0718a7714e25c9c1cc834305da294406f83f3080e0bb419f91f7040600b253bc43b09ed29c627c81ef263929468f08a7089f301ec1d383a901c613e2526c3272b49289e03d83a5075218b42fa49d7a74e3f62120c24113ad278e4f18a29024e27c24d1c4370be5133e5838aed099e2bda1acc3cb06b11b061be86c092ab2d242d08be689a71c2437b8b1486f30de406144d192aa13442698c7092ab319426a8c92924b080432742418286293412048f18062230e140929c9173078c452c3d70381226e05a842a80ff078c03f48938502)))) (q (q (ReplayFast.packedGroup 6 0xeda09ac0c10c5a03fc13c82ef05da093c24e82d507720a1409a449d8c9618e417882ed045208ac027856c849f030407f8185850a342a09ac2831a1d03fe18786390d060c64323862b0dd6127409a862d018638843208185016a093c07f864b0afa13e416982d1051e15bc6d9942b04ae11345ad8b850dfe2e0227ccbb917de2fac22686fd17b5127609a8185016a093c07f861d06360c64187831d093a50443168e211a3e56342be87c11b8a4a946cb85b71df6489470682a529b912761b58135030a02d412780ff0c56192c18d830f0b1218b41e682691b66095c2be84f916862e0c1698500879b191c31c862d0da904d61e682c7030a4314028830f0c721a0c16882d30c56190407f85af0b8a02d430e864b088615f409a856f2856113491487c7103618042be849d0aae169c65384d18cfe33e224ecdbd0cfe541209ac0ff079a0b1c0c290c5001e0b442e280930c56187432586470f5e04d42e18553093a1cc21e6c1850c5603fc2e280930c3a192c3238639079a154c2b684030b8610fc24ec4ad0b5e587c91643cd861e18e434181850c56190405a831b05da55f4134849d079a34446de449d97ca2d142ca8bea879b061405a831b061e0bb4abe82690632191c31586eb12aa061405a831b061e0bb4abe82690c721a0c31586410dfa0f34a15844d15bd0f3618786390d061dea0c2c0ff0c56192c323863906320c3c0c2862d0c821bac34183cd1ade53dc2b787a309a2152c6308be317ce2f942ff86ff17260b345d543cd8c56190418786390d060c6432386eb0c5a03fc16382d3079a355c710857d055e2ffc60486ff180d0f360c286390c5a03fc32583cd093a15bc3d182af0bf9152e9e98df2893b0f3407f82d1030a18e43168647040e0104147854b0f5e1b542148603093a191c32682af0ecd180e1578d62893b1ad452443cd81fe16bc16882c7030a18ac320862d0c3a0f342a585530d8217521e6c64b0c7215bc3d18c61061e18e43418b4b180a166c6014185830a03fc31586470c720c6418782ef05da18b43758683079a1274027879b026a154c301879d199e33e43d082c705a60a3c66f86d50d6a0abc6008bfb06da2ff23d0c7a101fd180e18786390d060c64323862b0dd6190407f8cff1a56180c3d0d6dd05960b541578b91172e1bfc5ca460381fe112c69583190c8e18ac375861d0c720b1c168828f0daa343c15786b50c06302c2cd8b4c8f3b0f3424e81350aa603fc3cd85af0c3a4fa23cdc3cd093a013c18786390d0618b4710840306360c74035889522951a5e37f8a4a893b18b40c2849d09a300bc0558d1e893b061407f85af0c3a127486b8d132562351a24ec62d030a338c0558cca879b18b40c2849d079a00bc1278db31aae4b2468f43cd861e18ac32086390d0618b4325856f079a127631683190c8e18ac375804d080618e4325856f06360c6418e841d23521134896806b18c6145c8a5809510ca071c4568e0d0aae36ba0c2c31b063a1a5c315864b0c8e18e418d8319061e19040c28ce30c5a50442b68de90dd61a0c6f982691b4e3444a15825705a60a5422686d50f3506163258639030a081c2b9862d06360c3c0c2820704d200ec31c86830632191c31586eb0c8203fc2ad942b0ef65ab422682d3052a093c71086d504ae1e6a0c2c62d030a11bea088db2849f18b4676418581fe18742d790d72822336a09ac04f08de0b44adb40ff8c561874323863906320c3c31686eb0d0638a407f8185093a093c02081350f5d093e18c831d06360c3c8fe864b0c7215bc6dc87a30aae093c6f7449d8c5603fc05a862d0c9618e4168826329ee15bc69287a3015637ba0c2c0ff061e18e418c831d063618ac31691fd0c9611340c282d104c615bc5db8db8830b18ac316844d01fe38a418786390d0619043258647285615bc6b7849d051e0b4c6ce8dd50daa134207fc62b1c520c3c31c86830632191c375831d063618b48fe86410c3a192c17882ed19e6061422680ff285615bc2b694110806013c6928229083600c414782d3293237542e185b512721ad421f914909c2055c70240ff8c5618b40c2844d19e60c64323831d06360c3c8fe861d05de0bb416a82d104d216d486b8def01fe52641dc8b991ba906163158cf3061e0c6418e831b0c5a47f430e82f105da06141688269282216d469290d71bde013c118855327d106163158e2906320c7418d830f0c5a47f430e82f105da0bcc0c282571b7250446928031235637bc0278229051e37542da86b52292055cac08d8e830b18ac714830f0c721a0c18c86470dd618b40c282d3167e2d2437e8b44830b38a418c86470dd60c7418d830f23fa18e45ad879b0d4e1b5436981851a4a00c43ce828f1b72155c3bc479d967e1c545a2479b96b62e2c37c870b0e1e32823b8c6e1090a296a293c52719911b0e22184b31ea9180e2d786031812301c40986f3164d1b0640287d72d811a5e03594fa8d2305fc989466d91f223ec8a545fda7a6351a2a5c0412be1150617682f32145140617782ed16a20ddc5aa44f985de0bb45a982ef05da0dcc1c18b4e879b31845348a0f14da0b442cd83cc89a30fb4512449d8082579c214950888df013caf843cd940627fc2c989fc849f57d433f86a7196508d663d844d1891085e511836d145504ae0959448840715943b841bd8c2e1baa03dc07b1565) (q (ReplayFast.packedGroup 6 0x395cadc864105660aec7c2866d1efe4de47c093bd065620647bd91dd030e224a336cd67052618b46b5864105763e142db82a5214202d401c972b1f023e1c3368553081e1eec311881b240919b66b58d67288a17d431b84e909da012c5b7941e899f09e4762803923ba3dfc0a182fb099d195601c814d0966515a326c6bd2979192e12b8fc6869b0d344014641a18a019c16d95b90195180e17283c7211a19541c182f68917130428b4137826e1e621bbc1d7222e17c218cc4310a4651c2178c52926d10bbe35394bc849f16dc22187d483a7061403e80ff2d9104d6141808383fa15742da90ab24e6427c3dd837703a501f617785f70c82192c31c8185091615cc07f807d049e1ff203ec13504a20c6417785f7063602d4160864109160bc403e80830182180c157857d0cd9180e67f8d3d0bff09f4acb413585de17dc320864b0c720614245857301fe0c3c09a42f1891606140608d13016a351c1778da725d61dfc3e1951085df122c07f82ef0b8a0614325863906360c3c2ba8c610d06162cad942ef85de06141788def016a351c07f8de928d2533c6cd85b923da344c6d38d8b1bc200dca0083d7aa921ce2178c0ff08a603fc17791ed0c9a061431c847f0bfe192c18d858b091615cc17880c10c050bc631c830f01fe1a0c325831b0b1647b405a864705e20bcc0558a05010601f41eb85ef21ea17b2301c0ff23da349468b8d0b1a3e11ac2ad90a10b72257c43295ab0c2917fe24581850c9618e42e2857518c2030407f80b506360c3c34180ab0b16342c93e8a0500761eec128912085df0bbc05a8185091617fc6f78d5f1c2645fc2378db88bff061431c864d2a865592245c185299e098c02095e685df0c7418c818501fe192c31c831b061e0bbc6c98d8b09163424a79946929ee15d46c38d9704f2162c3418a0503fa5a32245c0b51a6a02aca67917f1b0e11be3e087b524f90bbe18e80b5063207140c282ef05e611bc6f28d510182346c01c932f1af253e457a8a3d15cd11be30187310326193418e848b016a0c640e281850c9618e42378d1329e651a424285751bd23184596446f8c061cc40c9864d063a122c05a8319038a11bc0c2864b0c720c6c18c830f063a3494a799469090a15d46dc91fd0aba2cb2237c1930c9a0c7424580ff0c960c6c187858b0bfe061432586390ada1d9c68f846f0ab612145964767890a15545964731816a030467f4603863a02d40c280ff0c960c6c18793a91a8e357c055858b0bff16e430a90f90c2d061607f95730309160e83e87848a0309f4b0a4185830a0c6c18e80ff00d6192c2c58639061e1a0c2018501229621b4434859710e11346029827d256a42a20e3c2690ade28120c2c1c703090f362c583610c35071e15d80ff0c960c6c2c580bb08aa03fc9984185838e024c0b2840301fe18e41878641079a114c3418185229601442c18cf30afa134465b862319f1160e31c830f0d06190407f80310b0617fc70245838c8203fc2c194031b3a15f45f48da28bff15f4a7a8a750b4629ca2c1c0310e721cf43df8b752b1a47146ce43cd838e0f342c1454ba5ba1f021e6c31b061e408413483cd0c82024c20186390c9a0c740c28d9b0d0645b48a580510a9633cc7148e131b7219fc242825716e5152e18e864d22da18e4187868301fe15f49148b710f8217fc2a592dc8bff12146fb4583879a19040e38093080603fc31c830f08aa0614290853b0d06452c02885ff1bfa3814704857d0c3e160a2ffc31b06320c3c18e854b0bfe33b470691fd26d238822ffc31d0c9a45b431c830f0d0603fc9538e291c2617f633f8625090a32222a5c4ad096612bc6bc82ef05e65ac20e3c0ff23da05940e38ce9090a03fc177943708aa335c290937726ca334a280c64b0636162c31c830f0d0603fc0278269030a0e4a0e3c5010c720c3c34180ff063a50dc0918d93038e385a280c165190e016497687c50fc60c3c07f831d05da0bcca1b8453024606146d1867f22ea063a0b2c0ff0c720c3c326831d01820f342148683199645b40b2943723da34240918d2b1a36044433f848515450596060816501fe115429083cd0852332c02c831d0c9a45b431c830f0d06192c18d858b1a2e140468d84af25da12149f387c70312206c05d82a5057634942be96c116e2347c13482c31ae914060608d1702ca03fc22a83cd0852332c31c830f0d06192c18d858b06320c7417793050a76277c68481231a5604440a4867f155a2aac54285990c4a061c5448d1f052e35d4134416581820f340c2831d0c720c3c341842908060c6c18c8cff00d6059468b914b012a277cb5a85011a350616214831b061e013c20b82690309140666580ff061e0c7422a853b1a56342409181c78cfe04444e24165818233fc1e6831d0c9a45b42148ccb0c960c6c2c580ff0c8e0c648f68d1b22fe12143e4874f264e3424aa181651a4a1bc40e38b9d16622ccc2fc8b2e89f315f42428b70893b0bb4179947b01d90f3607f8452849f18e4a46418581fe192c31c831b061e1a0c2c58a04826b1a0c50240ff81fe18b40608135030a09fc68f418581fe18b409a8207230504d606086390c8e18b407f827905de0bb409a8db31a3e127416a828101860ee41db81830da504d631686470c7204d43698135018218b407f8279030a127416a83cd01fe09e417782ed0306) (ReplayFast.packedGroup 6 0x9d63fe84031e6a0a44798803b081e1eec3c181fd213e0bd4041838d1a7234d413a835506da3ccc14b883b0771020e3fe82911e62100c79a8f3b21561eec4d68083052b16d413f85d4810718742018f3505223cc479d90ab0f761ddc3fe803b1d0209fcaeb825101060a944348f3305b20a5475947fd88063cd4148829f8ab63cc2148c291053d0fc675984031e6a00e43fe429185260a444348eb2853f0a7c2a984031e6a50447598039081e1ef439b83f11c8a016496a855308063cd4a088eb30072103c3de87430f661efc203802b002e101469c8d35045219a432788692b1a3cf493186c70d8a3ccc217938087e3098c14f8403080e00ac00b82290cd2481c2b6429f87e23acc433829f1125219e2018f3510ce3cea44ac017217d224e00b883f07e310dc449827907e221a2449c869052610dc203802b002e239411685f3223a0d3c474859311dd20de14e86be871b20dc1c68f3b08063cd42aa89310ae2224c0238eb291270e34434c40301563cd241bc38d0806101c41b89310ada19840c54837871a3cec20185551e690f4e20188371e690e361e984371a7234d4434883b0be218a41c648699e660f4c46e8017050220fe85f8eb2871b101c1c68f3c87a7100c79a829705263ccc798883f0ab624fc2f58930871b161c2be893283173cfc799818b0d6a3cec2018f35086e101c41f85f10c523cf42c3857d11d20e1c1c6837b1266242448d83d3216520fe13c829905263acc798927d03fa156c3de909f0e860e3c935418b9e66100c79a8435080e20fc13c88371e760a641498eb31e6249f42ad87bd1326062c3a185731e6e49ac0a1932a907f23cc41f82831e7520fe21b84070be218a479e85870afa266a41dc6c70d9a45f241bd1ab1d6609e414880831e6120d625786b3262920be34a9168904300e436895390bda1ff613c90b6817b51840cf801b01791fe62dc87d78c4e08ca3ead1710f2a505c26d47cf853202823d7c4af2d491ea600787a1858e43123cec6b32c721aaa3cdc2af04fe4e223ccc1fd27991dee2cc859527d109be2d7826e8ed305ac25e87a5203e0712347c68f06b11d9e1d5840086bb282c4f140c586060134b4880ef0d7e3bfc06480c5245e032c1f9835d076d1cc62be8a5e8e5303240258183060611cc077466d897e10fa2c0c581162a1c1457d45818dfe1c5457f454d88724cac9b844cfab620702255c6272d9111de2948d7088af4b7c9779258842b189c30c41818b7218a4aca407180e23e0c0c08f79042a0304762828b23563df42148e57055300dc9608a30842b06047bc80711f060aa472b80b51e3e016c0608ec5051608547be95750f463e141e5c553066316bc30f8daa842b01c410a8f8285670a2c8af42ad88ee463a154c1811ef201c47c185a72b0a3e12137c61f262d08568d58330830301c47c181811f0a16d4a088ec5050a18ac6b28d6923563df420195751cae115410a8f1f01260aec05c92150176019c15481c107ca186c13786188553143c998843f04df15342c542158062457c222913f0e72208c087811320f61efc15582a7061a4ec48bf87688423154c14293e8830301c47c1861f0b5e17dca088ec51ad6359c221857d042209bc78f80b51cae46acac692251efa1f043e382a5009e201c40d8727218a02ec9df860100d208547c38f7b03021b842a98f8105fa4daa137c21100e23e0c2fb94111d8a02a40558f7d009e4efc142807128223b1405480ab1efa084402d857d24522ee43e084291b8a457c72b42158806504476280711f060dac14688e71f0e1ad45f686d90d2a1602108c0711f0609e41478f7b04224d3c78f421180e23e0c05a8e572b1a1f0440396a71f0d01c6198826f1cae08547bc827d03fa01c419c8f7c80e308547bc81fd04fa01c47c285b7012e09bc72b80330c5a35ac6b28d691ace095c02c958d1b761f043e4810d0226043c3b9877d009a496c94c82110e520ab4154855305ea02fc390921701ce115cb9a818684df08547bc83cf00e23e1405a84291e3e27347be421580e23e14316941105263b1410a8e57016a57e41318f1f1efa0b6c17080392a220f543e092e524f50856a088ec5052618b46b58d67042a3c7c1598f7d043715a48e1929a842b50447628031052601c47c2862d15361d245ba947f04a208547be9351009e15a410d42159d8a2a6c3a387b51b8a00c410a915f2886103c26785532b31086e880821a842b534c7bd407184e63c7c1378f7900e2395caba946921423df4762927d042a1ecc7bf87bf0a6e45fc7c0433181823b12139c62d04e501c61378f7904ae00cc2dc862d00e23c7c139c273214101c602c959100e109bea088ec526423df4159826f042a3dfa137d4111d8a4a3c2b092630cc216e4149862b1ad6359caca86c523c23dec7c3917d050210fc968867f11d9085678f80390b7218ac6b58d651ad2359c265866d08d6395c8e487bb0f661ee485087770f0641ec3df87e30a4240e4a51805b22fe15e42bf848709063e0430b819d0c2a0a943738f87291619fc255810d0e623de413e81fd0ab60854b1f871f04de0cc41e587208e6301041319263251e492c33088190dad19b62658f1f0072025c6b58d6708d646ac8cc93dd22563e0c0a191dd0f7a4b2413c87371ef2498c84b922106061b1c0868567019251f2159c2930c5a025c6b58d67016a))) (q (ReplayFast.packedGroup 6 0x12140ba81ed120625e401e8383125922060bd853d0fc228f4202817b0a7612240448017003e293c0f5895b010e2204867849b12cd05ee04484031452436c0bd46cb802e007ca94417b82f628ac044801f1e221b2c4ae85231e2e4fdc76188852c223c6c2aa895f081643043d989670f7e125ca514885880e3c742c389608d97022422a8407002e007cac9811b110a021c313911d1e3a15f44aa417b945611540448407080a05ec3659593110a189c78e85870afa25fc4cc84a3092e22244fd8970910b101c20184051e36437c2aa897d1322128c24b888513f625ba365cd2d01fe10d42038403004a13c43658f1b0aaa257c51fc6610ad928ae0448467147a11ac5278a2b147d293e2358177147f436c7884a3d8112100c514d0db1e11022651e8403147e28a42038017080a007c0f5853b0112021c2449047089a433c88e848512e625dc2cb8970947b28f42018a3f208228a400f845514924fdc7b18403208218b4315904b209a506c259815f1f51292620184050912411c242852312d925862be8960948311ac32a4a3f945228fc0f5853b002e007c04390cf080a122442388730936217a51fc0b5015e115251ec177145310d400b8029145200f43f088390a7a046c07383a924051f862018017080a00a408d87e0945710d4a9d4a29909613ce21a8403003e052c0ab8a2b09e6557451490411c163d648d594b320ad28a601484350296055c515836b145213ce21b8435080e100c0128fa91b0a3ec46c188390a7a13cc23d91d9015528ae0ab814b086a100c012801f28a63ea46c28fb11b0620e4a1b86cb23563eea514c53d203e546244bc89712260df449f472381261304391477984fe1de2513cad906da0e0c5704837830620da512c6371791122ea90848b1447069c8964a1b805204f41d08140842b16e410a4a198526386a50bc0eb2c76039a509c4af0a4a52fa506c587141724e487f86149413378c2074a07863e162c0ce49ff9e223b540a48ee483f7101c0fd49f781da0a441a249e38ae60a4c2b649dfa5be5b143e449d78886489a4e9c6930cb21b524e8c6990db5271632d856c9203240438588fe9347130cb1b47cba9721f2a270c4130cce138422fc45f08fd03ce07983c70e551426971850892d712dc27a47618ec244da4aac99912fe128c44449398c2a092c30c49258ad217ba04dc037050e026a48dc54f0b16101c01648fb8a665c7a456c47308f646fa289d03d0aae400a25cc03b27d90a7e021841a85330a7c14c43bd85e200f2062c143115a12e472f81571cb6031472e8039235623ec1fe8e63052e428423582dd0a42144c35385f1077a16f4aa9490988d652fa289d3b52b3a52fa062c143115a12e406285131cce398c72f86b30a5e1ec433f8625193a16d4877853b100a4f1c7304835853a17d2289d0a1028622b425c8e5f02ae396c29d8e670f62398433f848507fa29645a0851303e103163168143115a12e472f81571cb620d472c84b9018920d60a188ad0972397c73182850c3a013448d8467121214ec2268e671cc2107435988350aa658e2484ce63028622b425c8e5f11ce246c23e8037028622b425c8e5f1cc60a1420189250aae21944848c930d2a1b4a492ce630c3a154c9f2491b806e050c45684b91cbe398c142861d232a154c47393e4921314bc73348e78d66399a25cccd519a614f44738e59286e18744848e5d08f2460425c8e611cc6110414585b528252426a1b88fb8c5a23e68d58e62897314f490b847917b21594a9e84b92051239e6698cd50a7a20c472e91ab2142398a418d21717b2108441848ad828601c41cb81511cb622b472e8cd519a646ac731862d052e1536aca854d019d22b60388cd519a6100c90b8479115a154c8e88e631cc24ea472180931172237c72c828b2da21d0439c89ad0f7e55dc9768e6500a2485246fd2170e5248ba45cc4bb0d2a13da456c6d108f229dc963483786065a4441b48958d8e1b3494d856908ea249441b40c59cc6335466983fd23560a3cb398e5d1052031434c847d0da5224e3c196bc90d34304ac991a890cf15f463b483fa9fa311a41dd2232621209633f818e8ffb163487e824d218917a62be8ddb2b1917562b68a0487e32094a7543d38cfe14a4254438d80b20e0697684410afa4e3217acca119461c2c61c42d9862a0c440e2429f853e2ebc3798bac853f1bfc37c8bf485332fe45d8870b17ed033e36880ce85234f6c0744275809a11e4b01418b8afa53f465b4077831601dc00b886918da3aca0c5c0771e76005c799886907a620fa041c27f11c901de2018f3505323acc01c8437080e009469c8d3500ee103c3de87430c5a062c2f785ed257e09e441d8082831718b403b84031e6a0a647598437080e101469c8d35031617c441d86611e66193c36294311e6d062e2018f3505323acc01c8077081e1ef43a192ca80ef100c79a855300ee268c0c5829d053d01de13a855300ee100c79a802b002e17a416a822d053d09d62a984031e6a10dc2f78293053d020e217809e80ef020c3fe84031e6a0a44798803b071a005c0fe807704ea187416c8eb3081e427c3de8db10e860a5c04f83811e650b66041829985322252150c83b0be101de13d827d1e6601dc759427585223cc40fe80830ffa0e342018f35213e09d42db8f3d0c4e263c47585eb134a0e0c79982a107e1) (q (ReplayFast.packedGroup 6 0x1f5e2cd88cc8b33166421b87d68b3310dc31494810542100c44285790c2e185441689610b32165c2c8899111a2248c16182c91c4e23bc4af893a92c318a44428579054210dc30a882d0c2e520420189a1123e164c2cd898f119a0b0c1648e2711d624dc4afc02506de36fa442c4370c5252041508077080e100c4428997223a162c248831b06260c7c49c8961131d221615081d3086e18a4a408077080e100c442911d0b161244189831f1272257c4c88961804a28643d094c321ba4ed42004885886e18a4a408615110a389c012909692bf01dc38385a31192234c012c437080e009495e869322210a8603b843708060a844af8df10c5252024afc6790afa188c3168996854318b415048cb9196266a4adc8bf0e162342465c9990e1624ca444c92912a61c2c4ab42a183a60a82440c6930fbd1e863d089a513421c2c49b484f8d261f7c4d386ff1341211e4828705122120e647a88eb0df623ba3efc7df0e061c4c4d747e18fc21c0c38689b28fc3269c37c89a48fbf250c37d893a8f431e8449f870712751e86389870d135513d6389898488af01dc148c8730e0e21d20bdd5af09b502260a68f9480ef100c060817b1e120a4474d80891fc21e848258df51be601dc21b8407080a115c01e862d0bde17c46d885670d260a0450688eb10721664474445788061e840bd904b1bea37cc31682a082f71e84060817b1e3618b414880c102f6390401a87a11e3634b46958077086e10142f785f11b62154c2b386931416282478e417b8f42115c315862d015e1ff40bd906088af1e84203801f08ae02ac86280b710de485422a858f20c252543f0445783a613d44238059007201dc21b85ef0aa6103c3d987bf2452115c3ef48478f420a4467d8ead0c5a1f7e15097428f431e84148808908061f7c7f0933f1d351f7e8d587a18182100c78485550806030478482911c8200d420787bd0e6e100c0608f090522390401a8089057a3b9227ac07710a112e6a5184812695097e3ab877d04bd002e1ab800a85230a44203885b089a1b2c43788730b46165c427911d10d50a4614886cb0947101443984a3092e211c4fd885e878312d493c42918056005c00f802910c101de14880c109723c440448ee5078211ac42e80771c8200d490782bc80ef0a4406084b91e2202247728531078211ac03b84350806005c202802908fe13d4984810d109627fc3d0901f03125294779803b081a1f7c3d9848520f63c5c9d888891d8513d60a181691daa29545b3818922c23b0a25cc077030603041488077080e10146968d2b0d9e10d427a85370912030429b95511e2d0a4644083c104f244ac23384b904f20f0484e873d16ea00e403b801700520a42444c1b50f4122061e08077052e02aa3d0c43514350a4602c806f021a0a4225cc077052e0f0405a91ab1d590f06201807701823c241e08f6304f20a3c05a900b05523a6a1e0c40300ee03047848279088a016c14b828f2096402ca1185b5006e07f49f7931680ef101c3d0895b00ee0b0c2c785fa80ef256c25c87a10c3a00f413c8089003e431444088890d9617ec13183c1119601dc7e58ff5055e2e6a465c1511532167443943c188060f02440d2f112bd17ee20384030bf6232c2cf85a3131a22044cc495f8f421874229495b8f4218740448437080e256c4af8617223a162c189831f08020b7a4afc61d080e005c00f82c3056a114c2c5888516da26224adc7a10c3a10dc2bc86170586256a3a2c0310e89256e3d085fb880e100c2cb85990b22234444088c889731e8430e8089086e17ec36584b91112185c44282c312ab165c481c59911a122262038017003e44742c58087063e092c54e82de910b187421b861713320b0c2d188ca897317ec3d086cb018202d4761805b08063c2413c84071e3a161c9e992290afa3c6c3e0899905261dcc2d1859d09723bca2fdc0c10f421874203801f1c8217ec76190c5016e485422a858f292a1f8478e45fb8f4217ec39688848bf71874060843720f61efcaa485fb1e39221606080891dca100ca558f089103196c4f14839a1224a923d0c7a110de09e420384030c56161c43588390afa413241cc62b0c5a03040578f1b27a63c723d0c7a110dd1f8643585f910ed1e8600f87a089e7263c46485a31321126601991428917005c85f83ab0145115e21b8456854310dc14b82a088af520471543c1a09a05ee2be886a811313cc29e853b02f6022420284890782554482943c188d621720bdc4050912100caa89046811305ec0448403085646120bdd0db02f6119c2018017080a00a423f86630cd612649848457091613cc0f783c089e7022420191fe878308641e0448b807a13cc2454457886a100c014904108ae05347d4813d263e079452444998806050c0ba848b2082115e04484031d3600c421a8457208e14ec0d58f6328f24a1a245c03d007210343de8743270105ee0448403002e10140148f091c82016401a817b091611fc788930927ba04348f5448b88063c240448e41006a34b46958467086e10d420380250a7a20e423d8ffd23b21b54349840d0f661efc2458c8482f705dc0a184031e120224720803500b2119c202847f1e2203740af865d27ba065c76a87b31e2e12cc3df81ab28ae3b0ca518499092e223a044c403080a02240bd853d0a76122444090db08fe3c5c3f080e50cc6) (ReplayFast.packedGroup 6 0xeae386840312160e0c1a7c20d03063fda182c16d00ee1c34182816d00ee1c3c86788c7089a230217bc16d0106212c0128077069e101c20184ed05ee590c1ccc97d0e2a264217bc407080a19d417b897d0e2e1c144c7839913290d3e0b68077069e264c386870f131e25f42268948869f100c012857082db020442b4083909602040128077080600ac00b808302da24fc36c83b3076a0d3c11482310cc2441c87286d3110224da1a7c08102da24fc01286d9076a0eac46e416d8102009403b840302da15c449885130d6600bc49b85910b3e22fa0b6c16d00ee1a9c040817f8f4224ec384892f089a24a20b6c403004a101c4e28077004a100c111802b002e433cafb40839096100c03b802502da088c04183af04120a3c0bf420992e201da0bfc40300ee0094104870d05ee05fc4c7890b041a0c1686788cc8413401c3599002837b10144ad417f804a0bdc03b8403005e1acc80190cf0a2623242018017003e2db412b80871d25020e03b870d004a100c0bf830505ee06f401786b32006155c04141bd85ee23ac4c782090ba206f4485430580ee1c2c3538081004a100c3d088ef005e1acc13f900282ff100c03b8025044600ac00b817f060a57da0bfc02b002e05fc872834e82ff01dc38586a70102009420187a111de00bc359828528223c020b6c84b0102009403b84030056005c0b684910db20ecc1da817f04621984883884f0da505fe01286d9076a100c0bf81c310a105fe012817f0db112460b6848b80ee26744c3807701021e841d3c44d111105b60b683a516da100c20283a707b3197423f43a7802e00a44fb42f7880e100c17b43a5804a101c20189c50056005caa5416d8056005c0b687df069f440411842f78cb615d2104c403069e0d120b6c16d11e600941d5416d9096009403b84030056005c36c86590da61a641d983b5074a0824118816d05ee23941a7c17f03850bde1d983b50056005c32c82090462100c17b83a711ad0bde38183b3076a00ac00b8659041208c41b58403065e195c0de83ab11b60d3c45e820b20060bdc2da878b0bae448c405902d215e51ca1d5c403002e0e9e85f81c2837b100c0179007041e23aa0b6c84b004a1b641d983b50056005c32c820904621b4c349840311ea24440b689950b9a06f2104c407080615b20b6c659004a1b4c349884b0db20ecc48883b511ea00ac33e80770806005c38c89a7108600bc1a79171288223546da820902da3e2ca399002874b196401286d300561b641da869300ee100c00b87170e0a23d44d3802f069e510485f8db4873303fc36789d2869701dc21a80170052229c27b870b114654c4b6f42cf892a25ca148d49901dd08b61d490b2838736d430641bd841e401a085c66301dd040634981c2810300942018081005e23641a5848b0056005c16982d5060a08b46da88ef117a1684472408190de00a41a58081075a10d41cd813f0916009403b840307fa18947828fdd1f4a0514425408191b201dc1488437059e0d2c04083a711b2122c0128077080e100c4d289a102021bcc2b68305134e18cc88e82c907b206f2042c5150739020646c834b004a101c2018017005202041cc80e701de437c22992f1010a1242080c86b11d5020603b82cf0696559c41c8437086a0efc183917d0d4a0f64201802506960c0c2b8830700ee20e400b802907fa114c08080e90102045c978410188a6100c00b8405003e00a4071847f25e247b405a8087020212240858826859f23641a58025080e100c00b8029074a0eac07790df059e1242435c9a5131e00ac00b823108061744306cf0504fa401a1a5c4030696005c16990bf004a13cc4284401880e24ca1a5c025080e100c00b886f0696447416790cf217e13cc477859711d10d2e03b8025080621bc22a84070c4a188c82489531412183420082b50696162c4aa886a9413100c00b801f03de021cb54460d886e101c4a986170c1a1002279ca2d050a2ae2248c49109e50c1620384030056005c2b8856d060a08a2306c3130b15163e203860d0b1d241e0938f9484172f3c104820b120d27fe4ff89b30e0a261a4ffc70f0df2262a4cec70f0e2a26aa4b0c96113561c544c3499bab262db4076498d935e1be44d5498987ca43b24bcc07712c21c2c37c9495135d1666872859892e31c2c439496f8e1224ba4b0c70b0e1e2612499c60b0b0d22fe2038933223a22fa4afc3130d11256e288848892a710dc2038a06907310dca408838920716442ca88cc91ff19dc349917c91ef24ec2c98930910b166c4a947d7920223da012c62d004917ee4ad88d28b33101c201802b002e510432d8572854325242c98952804b16640e984070b0e10dc01285ef0bda0a842fd898f0b2616544d0834f119917ee2c885fb0b2e0d3c4c842a1886e16640e980250bde17b42038587132e26342fd859d069e2662012c43700ee166444285f11b6220e415084050ace00943eb4839880e161c2018df10afa188c4cb47d780ee16644428db10fae1f7e01580172202439411447d7886e01dc2cc88850be21a64203858710721f5c3ef895f11fe165c4d748ff8df6240c49182c904d623fa4afc9990df62672481c6fb12051f5e03b8599110a20e421b85f10d32101c2c389a1132e269c48f86ff126e09ac47e82c90fad221620385870806278c2f5865b0f420b3c2fd89a1132e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3432d8b5d01b21f844b1888b037a0b3a079c20900ee03cc08590cf027e1f842268958827f01dc3868437292a020409f910301b2185a09fc94f1182252430585951299042e03b870f021503ce10480770e1e03cc085c9ff0142433c07bc0f712fa036606c859881ef231c200859512fd021620184050cba02141a5847e81e70ebc10480770e1a101c20287e111fa22cc0de83c512e619cc07b810b131e439432d88cd16ba43cc19982371116247c0e782e706e603cc3d5410b80ee1c3486788cd22020ccc11b890b041a180a06cc5e706d90216201840509d60f62041c3a11059009603b870b07ce005c01481430712020c3d089610442021406c80e7111e4c24074830503a2248c1e1810b116e0f9428a942d0049042e2018405024e1d84265847e81b3050c03b808312c2088404283890e16036445b81cd02160f1c071890d065e0be43c687ad07dd042e0e683890286005c01480ef12ce0c1426a89230786049c3b040838286005c01480832a62440407740838286005c01496de804b232c0418671028601dc4b08221010a0f9c3d0846707121c2c0128407080a132c23d90f312460b9c1e1810b01c6223c19a81d10ec2049c45b897908c6183c4bb87d701ea08ec186876502ba09ac895410b8712050c00b8029121a039c19782f90f16448c34788b701b30f940f28b78810719c403b822112c20f9c3d0870b0806101423f90cb0cd650bc663890d12ee1f5c172832f05f20f1411d878b0e5603dc45b83e501b1020636592f0804b020401280830286005c01480ef2a62039a050c0a1134a1c5c4c340a18e1a1c3c4c04081a2020096439820f004a01dc04087a1074e2582012c0a10052020c0a18435021604fc040802500ee101c201893b02da1e8449f8897005e100435486b30e12232c497815b11560f9428a83610c6615b447b416d8102083c49d40a1810201dc0b6893b12861bcc49f80a105ee02040b680a1127601dc4a186f3127e0c1c0418143002e00a4a8340a180ee02040b6893b12861bcc050893e82db01dc33f807704420204183808302860094148816d04160a820b6c0830286005c014816c8523020c0a18025002e00a40b686d88217020c0a18081004a01dc00b802902160c1c1ac829104410d6603b808102160c1c0418143004a005c014893b12861bcc49f82918d3208c414843078756474a085c08100ee101c20290f3060e042c4b0893b12de24fa085c0830286009400b80290462042a183c08302860214836415b9226050c21a8403024e0d647ca8fa10f3e0eec27b876502b6072c071887c860b101c2028365060e43ca042c435005204fc042813c8443263438586ff1365083e18280a1804a08c40418143010201dc2018017041e1b641d88303073202840e186ff11b9083e42b82ed0cca23fc0148143086a04fc20180170dfe0eac49384e906e203a41a183991f2a0884878820f11750e66176866511fe100c00b83b1060602840e188f4860b020c0a1808100ee005c01480ef01ce198c74882f709d20c1438a8713075626041a2c6770d2603fc8be4305925a125c49742f781060a860a18017005203bc3318403080a11fa110c371120d05b627480ef00ee020c040893b02da13a401282310286005c014822101d108c63328699073e1b52110c3430cca05b40a18435080600a409f892306e2082c8788f95024e22dc107c1e51f9a49a40a28ef48417100c00b83b106060284107416d8286005c01483ab130a19dc349830501fe45f4331911e81070d14105816d0106212c040802500ee101c20182310ada18cc33087a112c20a844c68401198e232c48082f70bf60884477826b124620b41ef817106d10bde2268884854300942018077068a08c4203856d0cc205b4385848a84630bdc1a2820b02da020c425808100ee101c0158017045e4474118870b0542232c2c9899285431c54203911d09da0e642c9897e84630bdc105802b002e08c4117834502da020c4258077054213b44c282d106090a86203820b002e0bdc015822f223a0d144cc816d010201dc3d08961089a0a8217bc16d068a0bda1b6c407080627121a2c3a50417020c425820b06da060c1a2436d841605b417bc0831096009403b88730e1621d403b84ed0766199488783aa841f070c477420b8106212c040802500ee100c17b820b041e1e84017836d135624342e886b511de060c7fb820d05a217ea1b6c20f00ee05b43858874841f082c0b68083109601dc276820f060a13d44c043058e2e1c544d0420f80ee05b4105884b010613b41d5867709de0bdc203840501fe1b3c2488715121a0db4106820f060a0b44477436d8756100c7fb83ed06da3f04491940906c912464ae89850942124c441953712d90eae1d5898b0dfe26121d5c7150e0a26ba182c8c70e2a2342105c16d0106212c0128077060a13b432c820b0756274c34388c70e0a23521d5c6750106101c20286cf069f0c3c342420b860a1964425808309da0bdc2a9816d004a01dc201834f0c8e369c36a83b504150d3e32c8675080e100c20286cf22fa274c34c8847041a3fdc1b689190e0a249a182c2f7060a243c4ab834f219e234a1a7c083004a100c106900700ee10d43129593134a1134278430585ee05b4041884b004a01dc201870f060a0eac01786b5075e0d3c48243af889a216a1a7c403069d) (ReplayFast.packedGroup 6 0x21ce351836290df20b4aa783628f570114a8f43958d6e1eaa079c6b701e60fb40c4936f072921ae1d385ec90c7014c85444cf899e02da293c73f215e45cc39c87d302a6064c224852720f1218601f872890bf008c5be4527a6da149a42ec03f28da2ef230dd0ff0c35216e14b83f905b90456025830302ea0454634485785720fdc16e433582ee046c02084bd018e53b480f95e1066921460ab926b21624962427c157029a3c8a425d4c30d9e211e1b08a0a908749dc976446d88da54ca41cc55b044120d6259814d28e9042e08587388343010408d82e302be1ffc0d094a4905f00fcb6d480b809a1e82042c19301091f7e02d87de90034b444a846b1829a1ac23f0c19f05b11f7eb3692b28faf0f5c51047adab06500403847ab8a5e56b23d0d23523511e7e22091b28f1b054c6e5478b8dce14fa3b0c0c9018e1322395c6930dad1ca604a80c7005903c636f80f08e4702549c7838681bf037c2d18a868e2f19fc5ee4715958e2b0c2ce8ac88e1328044fe859d14051bce1d386d6881f00d49e0840e8d9f0c7c87f819c8d97416c98f8fb88d8f48d496946a9812a031c0c2804f051e0c0c34596490ac650ea342c5690d091a960a680c48d3f11e49924695851e5afa347c30302ea51f2345d1b9246a546a1b6d29b08fa11d497c856906d91a1e0a98151205516062c08ae48d0b1b4441a467388f64dc2338c7292a3646e4a03426583120634132427588f209d4992466d88f247849f592e087bf11e41ef88de8cd71b9c078465d8d6e030a238c4712535196e009949a8adb16f42b6446988da11a44004657849a246a230c46109110c3618681408ca70ff4b7344f79d0602d47a543f187e213da327c4bb070d191e7a380b51cfd18a67a280b51cf9184e94691f68c1f0a5ca3140bf8b5a07f495080bf0282070c90e460d878a0712305d47703121472304c2852a4d180e2d683868bf70d54a2445f382ae5cb22f3c4b722b6465a2e8c57d06c9168673d85571d2d166608587e48b23166c03a434f8aaa0d3a1a5c1fd0695163e2bc92cc826b3d147a881351eb515d6a7692108adb13041c34543a07e403c09a902a8a831af401e42238446410227ac29d1c2113be26085c1070d13569d48f1289474ea4776449183fa09fca24448ba5ea3ac223fc2890d7a0554919410382060502231c4af27aa5bca22cc4ad24a5115e35e9166887f119c6d4443782ce10d6063901f0741101e0aa88fa880b53a41b144038c52100a1b2c05b06c9100e14b86c72851100615c82db05be0fcc1514017802e1c8a1f7c01725890f7e00b88b887b3005c41743c7802e4e5a1e2c01724c9092600b824880f3005c03c40f9802e03e2099c01702650d9e00b83668787005c99443b3802e56aa070c01701c10ebe00b94d88757005c8a543a7802e1a521d2c0172849091600b82448743005c7fd439f802e4d0a1ccc01721290e4e00b8608870f005c21f40cd802e0332016c01700590dc60a6807086db0a7444a85f286cb0abc1acc5b713ad0b96172924a869f11ac205434ba4fa3724b1f4105807604121a2c35506750cd612e924a86674f1c402432f896a5aca186c82d0c350c2e2a99298860f19e4b4a430584f24a6217cc7371461066e259819a85ef15a42fa42e9806200d476d42e782ae479a172c11700f50b660af956a832b495c8ac412b832a11240a6932c820b16d40fe90ab0f761ecc3c1879102561c7a07dc017018e01149b1813d203e071416c80fb020a4c2418580e6859f31ec37f8c7c85431be437f8a7e853f016c222926100064cba148cd232649093600b8247049a00b2135c017171e373c1b0424194d6168453c423b96c643fc1c94077895e4822012c1452546582200fc059095e4a9a00bc85b002e113400f401780ee005c012885710de08ec38988730cb20d3c47f423b80ee005c42b886f0e0621da014c14b00e1007e03b80170052215c00f88628053009432c802880570ed4889402990c6005c42b80250e2e1c14437834510ed007e38a8872802f00940e980170cc623fc11d401790ba0094203802b002e101400f802900ee08ec33b869304822184135886f03a61c44327865910e509ae01286930cee101c20280ff0c9e19642514241804a08eca1e885f0d2619dc203840503a6193c32c849310e508ee03b802510ee090443786fb0475090612083af10c5090603b80250dfa08eeab188728473567c13d8ef0844300e49ba420fa2da041c28d420b9dea1af478042099dba1af476c41d1887224f20e7c5412d350736202866c837b19dc120417f870e22ba0b6c4412ca9057625b95d882b700e4207413f88520a7a085d077299503de01c90ba81eb05245b340f382aa56f206cc2811ba50286ab882e88103533c864402590ea01dc01280810056005c00f802910e61c24430408190b6113404080770e0e21ba040c02508ae2682012c8d9014200940408928814301dc012817e810b0654038402580ee009437c8874804b01dc1f380251112009403b896107ce11343d04025804a02044ab402580ee1c3c10480f3004a27fc0508cc70c661a1c07b402581e60094104808501b2042c226858f12b206f466386330d161a7c5ae8687118225144a4887f128e24544a683330472194c07a867308b20b9c1e185428217036403b870d080e1f844c78613132e433c48140d980ee)) (q (ReplayFast.packedGroup 6 0xa5475f972b1d7a259c3e087c50f6a1fdc208816d08ce3ac446ac4bd11a9235e46b81ce92ff14dc4b548d792fe45dcb958981139a3bb4a8882af0326235a4c0d3a91e0525fe02d896f269e4b6c77749778cfe1f1c39391f492df25dc2be85f72c8a20fc242934f1e250f6629b91d107b225aa28cc96f0a3125f625a85af1179073e0e7897d2df23cda4bed0db039e25e6b7c8eba86cb1e8c21494fd1485073e0e790d32df23aca0e7d0db03a6073c1b28e2d1a0614f4b9e8ebf24da44c475a88311d7125de9a78f0492e71c444b8c6232419244e170891305b925be4c4851692c305dc4b047358cfe1cd20e7c1770a7a434c901896f1a06073a4b7c53d02ee046c0f981892a221f243a782af29150d962be8365286d25b6b22883f090a3af21b2c61d06c9259ea8893111d7920fe09f84290f4655ec41f42958c3e155414a90aa8fd715543f5473584ae155c03987350b55258e9a78e2d0b4e3ad24b0c1cf240525760b4869492b70f6ca07440ba156102c2358eea92b31aac01e44a788d6129a2bdc1690af5184e03e803f0c25255e0c18694907b016c7b0446d88da20f21efc18307bd184e1fe96e702ea046c0d6861323bd25560c6965292a75adc0ed494f84c65422309c01b0c251d463f8871c88d311a43a84005aa4e208c0029296929b013406e841a9293130c1c34947828a0312483c8c31f790b6648382d8928b12f40b584349123224471a49439c7646ac752493f8296031249ece3923563a7a49dc2b7287124de0d683688ebf16d43af450384b6140a499c4af1bb1203e0be8fd68ddb12d4b37425f8abe22248f086ed2645051e0a3818d101e097c3a34931831a4ce49c341c38386457a497c19f27e90fc614b86d102fa0fc2496c4ad17b1033e0c180ce925309f47a24927810a1e12491c4792d1d247e1ed86fe8ebf052425982830ebd246e9178fd28f2738d471787931c791d6e0a684b31235182e25985af08661d6cb0e88130f8215f495392fd0c02001c24086df0c1524766e287572bda500248dc5b705020d5cb204249ae760922462c0851189222602691952896222407746a38d421a8a48cc3b7068607e23b7c5650edd1bfe1b186a10dfd03a6074944b205e200a48ad2c32481244e870911a92231acc2a0476fa5f21c8a097c76d0ede1d5c5ba93cf025d22ae14688aa921f5a4435f475f8ebe115a486c1fd04f64f2a21bc4c3086d242e2da88bc8ebf0d5c3af490786b641a2366c4af22c51a8e3518386877f0c0c14e951b02d215eca528b7b25860d6c36683be8af70c0c2bd49058ae227b2404c4792c990976020825d010d0a56404829488bf4c2422f80e892072db49dd49018ad61b4a47fcb6d2202433c86089ba91fb19fc2ab8cac91f71acc35a8f5091ef1b648dc86d291eb068c479c16303e923be2aa822091d711ac39248e983124492472c7d51b8a507246ec57d090a320a46dc1890f010226044901d02963e82044c1570111235e3e4874f291523560b588be91a700d499b48d18002065a466d2430bb1232e8b187b28ec70a143b148c98c3e4fe2463c1bf0e1627ba306c60d0f49231672281911c8505c625e81710f4a407c6db95c28c1b12f404a804b02d6407c30648c18286028a417c329105d22fe90d901f2bca071245ec441233d0eae18e831b00d60eaa45dc10d2cfd163e2c78504917300ec45bc46b250a45fa459c05b088245fc03b92ef06310eb61d6813a8aeb407c2ba48afa6fa04c23b1c76322bd152e2a593109157055ca7182e6914f044489e48a3ac3a225e3e09310811743fc927808a912b044429584a6911f155c80246db8db623142b591a885ef0a4c17b4471830a0a4c210856908e24bda445cfc9201e054c77848898ad253323f3c7732ade4a6211cc2392b3e3bf2005c28100151ba61f686b70fcd1a76b0591ad25e9075e0eb86e90d3a0e1a442c55309da17d22a6c2970a99220e2428c8a9103430460a8b89041a32c22c1c58322bd21fe35b887e8137026c85885f28b1316ec2c4484985020a6a37fc87316be02541c346fd90921bfc53c86fd14f921265338a630df62982390d60f109119c6a4b86708bd3110c2f4423986d608e22a6d4af0a991a1e34395a08e234304388436daa1a0db232dc31b0cb5062e2fb818a85d70bac390467d8a8e28322a6c1830a99196e1928a4c8aef19f42bb40d381a6196a43fc157297921f631a86430dad1a5e62786971859165e5228a470b2e290a43cc64922d91c4e5f08ba90df22f7a386c7d909491c2e3858f5d1fb606347d1470b810a3cd40c88f248e0f1c2c383870d0e2629fa383ca350e0e28da388d101219e08aa380c19f02791bfe38887011501004e009954687070e0c37f87130e062a0237fca790dfe29f2385ca7b14f21c2c5194849905a553c5af4373944e2b4c56b837315a90a8654182a12bd228d21f2c3e504d51c9601c912889a71c94269884916250bd617a8c37193e1be461a4875818e21d2384c91d0b3a24821c1ca33146a1bec51c42418e1209042d1859f14d9085e50f821706e60e0c50e4877809657c4117802703fe039caf093348e2b00f443b87151e2121de0ab814b1f6121d6961813c8e2b053c76a437f8e2a0dfc2d1964686ff2c342cf8b0486eb228444e849b10f105fe1bf8b9902fe30441ba8c1686ff0f9c1bf8b988af7031c025857b01dd) (q (ReplayFast.packedGroup 6 0x85c4a2839f050a229cb668ce7013a111402d93a90e72458c74e87bf2a9212b427784250b7e59621cfc945042e012c29881530ed60a14a9387390e7e1efc8578527073e13f42a9856309fe3384222805b084a458c24094190c13031c04a84c309de59421cfd5270e7e42bc298846708ea1e346d4941919c20e7a293c1530836119c9d28da9007910feb7c843f05663a6221fd6f9132610fc159869f1d4110feb7c853102a61dac747828d09fe549c2a9873f16d242bc21f41c390c6149c30481c31d2639ec9b2828b28460d5444987408c1302a40c282b304ea339c2d093a91d39168604a80f9073213bc2df92348a4f218c29881530a4e1dac73d85a1051658143598e9a8a4f18ac0c295850c12054c298809501521ce439f90af12aa46542a984ff01f2149c4d240f9a32a013406383990b7e15bc33480ed205e081407c49a5a0f6031c0309549276205a421c8d4292ab119c23e8475082613642568387231a19e418b83270cea09a450241c380a600c48e380970385218eb7c8863134a09d44aa49a5adf214c40a9876b1d060a2c2ab93a9224a13fc75381892cd23a3a4aacea102e6403a431d00902e63a62254c4250f8a1f8c25447ab850a009222fc18d123a1db44aa4437a162549a159c1112df904f615991db10c503ee088828b2279011605487ab02ce434cb499313086e031c0b3804501f6117c4db8db7027910deb49843681a3371406849a18c3e29ca09ec167018e04f443995c0933b025c0a9841e92f302a43b58978933341ccabb42c180fa0a4c31682c086cb054414686b52291034601b940080f310a409f80d12a620d9442c8078932f4ea48214365885227e454a836487ab2a6490c82510457154c9d9822a84930b6c17083d504910b060258263058126563ef8fea8acf131426385672815264e35495c306520c5c09140f9812a03e439441b7898606240db894f02860e824a7d339226524c60a4893089a7270c172c9bd089a26fa160c2e105b60f54b9d82c1064e0b94844422b8aa6134c880822a926f0a4c10d4203839a080a48cc35b067640ca487c57d15d523fe9449258912b02a4149862d04c6538416d83f725e60194160417982f2519a417c0612d0e411a401c6990da6198c330890e8ef314f44b043bf8aae00cc12b877886db0db41df410584fe041236dc3fb1231196e02786da81f7059c07d4639808223fa305c4412791002e0a5800a8c0b0c74417411996da04622bac4391d15085e31c82168a070c4c32d44d38aa62812079c15501e501de220807681f7025407d439182be15d20fad31f051e0ff4b39817510521a6449b81f485ab187c305421d874e1b4a10bc6310c6e18cc30241f38a5e19fc2be8c96835b564c8608b688317188c0c540f981f201aa0d3c52f05e904de98f9181009e2da410b95b50a0604dc1fe83f705aa1b6411580e301ca07cc0d38dc306562aec1c884d31c1504de09b810d100504deb9881f903ee1b6407281a7035a04dc0bf8dc2842f0a3c88982d105a6085c11780e301ca07e210bc1ff043a085c086811d100703740fa818910062254673421783f207dc1a981a7035a04dc10b8dc28e9b14bc3a641a38852253a081c1a30986040a4c8cfd9259239ba4c7c7490f864b7a4c6c1890f023ea24c5c523095e5ad493c88db1f15262631189878cfe1b8453c943f14f9261635988fd0aae556c6574979815640f24bbd00d2356400a4b8d14d1b810c8e2b2847d232902862be930d18b2126c54b4043803211d4021965d16d60c8c05084c9070d25be53c955b14f5194e0c4865292db38ec2d38f1292cf028495d83868207517c081851a8f9711ac2aa87ca81df533407749638c4619fc93a48d7ae6207d40868189112b00c48a1488783121e940424119a202564c0754043808610a40ca863d02311fae146809e8f3706348a140b1816225e23c7c9671c71122e21483ce839f00ec13f95d082db04446dd40b1839e05b424582930c5a5be42fb80b11d7a3b0c1bb89728efb25c472040b1891618b405884b70a6e55fc8ad8471085518360eb878e8917122c3068ebd1d7e02c430f8e2d0b5e17a43708ec28c1b122c0588e2d0222072430646e58a6a5392306cebf0c3e14dc25b85af1c5a17dc2be91310bd23ae436f95210a2e041c8b686450c92170c2c392e1226a221a2e8c095097a1834372936489171744311861f1e35112e07c8122882331040bf803c84cb064c46b40b1808217dc13182650c5a0a4cb9582e105b64efc46c9617054a02c475e8cbb1d8502c6502844b00b654443e4874f0162064c78b82af8c4619fc0c542658bee098c02082651d7e15f42d7861f088625b475c93d30fd609e4b608601277e0a9416b88d91d8614d433f86e1192e14dc75e42658822098c225805b12de48a43e4874f0916099415780b089175b3c9e982a504f20b6a208c61d0ba105b60e784112df21e6c75a8e2d09163af424292df0f8a1f8c3fb889502da119c1488eb0891700cc3168537057a1cbc3be90fb1d6e251424548d7831a3b3a3cdc79b1d6a3afc2d38e2c8f371e6c02d84a311ae044401996fb00dd235e02d88d712c5259eae790b882074e7c081473580661cd24b1ce3d1c8248a42ab897691af187c71e479b91ae016cb42872d0f3642a471e48d792c63bba208c1cf11ae3ad40e485f70afa25b475c803b0ab6) (ReplayFast.packedGroup 6 0x1404180251c72044405f806302df14d478840bf9c7234640b280a91dd600cc2d084450f363b32012c0c1000a020c05f80250c563904359816f042e06b4312867f03b3330c4cf821c82df3904359862b1c66037c3d886250cfe2614b3b8cc280c70a3c315806301bf1704335406389a626e42e685cf138224044e34025822202fc2988005010618ac0b2804d004a018c4c9828f042e0c0c3aa8d0702de076403a825100263bfc076854f16ba037a0ecc4450e5e1cb492987bf2a9212b411294a282df341c2338475231a552476a87dd15dd018e08880530a62111449880631d8e00cc0b790a880c702a42d0806300663432012c111017e14c400280830c5605940128217088a24c40db91dd1d92341c5cf86bd0b6a07648ca85530bb248cc40287c12a92528c21c8225a70a46320ecc46708ea36a48c695490fc906de31580951292031c0db84ef0b7e520cac39235105a0d8c8ca831f0572186a012c1110a6202a42228931004a34342d08ec6804b14c408884451262014c0198063004a3b2205fc005017e1d7471d40bf8a62001408880bf038e264c3ae87551d9d071e2518033263605be12b855701e71cbc3b98e80817f14c400280830c56059405f80f323ba4cec030875f1d9d03ce10b80f30eba0182079c0c7012a0444298815526763474222894f031203cc21c85c10b7e0504b2883630642123a079c3872a9212b43f28456817f04440298531094600cc2d2802500c1020eb7c80c11e1e5be471f81111a5214c405f8083088a24c476984c32dc61aa40c484991de1020eb7c8e3f0222014c29880bf1dfa055435e80251de2085c2228931129e3b4c0c480950986252490d95870d4227440418363050626dc54840838d42020c1b185c30a3e0c8443c40bfadf202fc7878ea120a20124460933a817f030404ec5312df23c5471f81930351018e261844502220af48a1872d03121efcb7184b92b0d00962ab90a908fe1cba00ac4ef0049001605480ab000a0054031809d0c5655d48f68996813b5be482496452752416a031c015000a02740a2818d00c60d6cb0493a90e963a948b98ead03b2030c23c815c80c7018c74b409d802a001404e862b017e4ea48f68ea4817f00c498d872d2d0a00c498d872d20f604442d296d91f650276b7c8eab022200c42d2931b084e416a012c4bd012a22b4b474015800a005404e80252aea0a7c81e409d802a0634002829f1d3e018e222816e802b001404b8015004a18acaba903d1f4a054c9d490430986018c13180c712ba030c279809d0e821cfc3d3917301e6412a031c05b088a054c04b9007006e500499687410e7206243c180bf2a910096b7c9049085212c48304015800a0054112818500c602540e38025129216fc02d8445002a264c10b80c325720acc677860905021204746809c856700c415e872f05024aaa0e3c005044a061400a862b002a02a401280f90b4211f433c8317064e18f433a81c6844b25e474b40639cc61dac7d64025a752413c3b58ea4802b5be4755876b20a900168d587ab0566009400a8063015218ac22f843f0b6a0a1422282630c56025c4ce8fa1013a001439c82a50f7e0b6c1479039044a061c08c8810887f18ac054843f08bf47b47d48625118d10fe7c5828b133a3e8429885572c0a1acc7d442b380c600943d582b31cb9009600a957500c600943d582b3018a4ea41428e61013a5a1439c40258f56061400a8063004a10fc1598e5e887f085c315876b19aa0a14a9387390f7e5524a5181fb8872170407dc5bf231a12043634025804a397c07d8f8c804b14c40a9876b1cb20a2c2ab88e72c09005603196f9002a1eac7d34015804a00540fd43dd8852098c046894d13a907ee0129177027e119c21496f9015259741ee818d206a063422884530a4207ec086930b011a006416883870a1e0a144f341fb831a051422f81fb0516403a1eed6f91f263ebc145878d10b212b41c34025850a00921d1cfb506b63a9a012d6f9114e0094732439f9f5e3a841adc145061b00c4b9142418c4a482a0fdd10d0139070eb7c876b1d4d018e0e1806303f655d406382630c5625741428241128a40740a89125013a062439c907b0f7e5524842903908720a942bc830c84830d6c2a9824086b70a1411242418c720902112c1530a62132c27f82252c0907ee03181c300fa55d401f80c7012a02a431581fb073e05a41d193650f4a12f48f6835b1b6e07141c3930907d20ca48c643a38ae2400c289942314d645141ee8738873f15c404b81b90546283c4a2851283f7025c2b8862b02a607ec0b48db5139e27844ee95270b8e172c39c87af13ca223c1d1833a83f7025c31581b90546132c2b886d92dd1018e0e180c72df202a40318015107a0a142da844500f240fc0b587a527fe062492f4079888a031cb7c81532a4e118c89287410e7e41140c487a722e6130cb71902301e6413200ac42904c6023400a807880c7070cb7c80632012508c39c907b03f65b6481f41fba01214c40a985710aae277427f81692045018e03e917708521e8c01f80c7012a025c0ca863d03f6018c14282271232562a0e1c095038610fc1cf84fd05663a4c67284bd128a19c42df838689fb070c21f839f02a61dac14285b52a4e1d0439c873f0f4e1ebc8b98e9511d2130c06396e31d0e03cc74d439f8c56031c04a81851326)))) (q (q (ReplayFast.packedGroup 6 0xbe43e441c3adf23a840188445057a1d14397872d0e660a946e2947922e618b404f852103b609e41f382dc813b0f840b582fb013a4ea4b7c81c2813b5be404e8f0e85f709d403c4075adf238fc03a8f1482d70014245807987c25be403c816b05f640fc783876b1d310beeb7c832900720ceca5588a70e5e0c3413c827d0f6a050c34382fb11150cee9b98ea086535be478796331c7d071e25e8095070e19cc148407982d60f8404a80052df2071c4a485ad06520cec81f8f07050201e219dc33b26e60014261836b086a050ca21873d0f6e0f84b7c80a9058249f4807433b800a130c1b5843502860f84b7c80a91e1e14c41608ef10ab63c7435b84de865302544a485ad09865be4194833b207e408c2bd900904fa01e219dc095129216b49b98e051c0e40ac1b6833b201e0d5413e81fd1bbe4272194c4c32df234a46928f0f1e0e3bf41b696e31de2062401d93e12471071e0b583e12df2071c194835f207d0ca61f096f926e64ea4828416b897a001404a80a9070e16ec0b5936505224cac9ef84730ce643cc19481050ed10116022800487c300142dc8095070e12f41d0c3c3071714fcb08436386c605240a98ed286c736b4787435fadf21d7482241c3838641420c9cfbd20be20ac826418d831a064c7da435b92221972159c03f2bce47dc180899b06a5099629a85311d4508c622291b0838b0e642df816927be1a2c2d041b7990e3e8a012c48916820fa200ac4bd292e07140128014820f199407541058a6e12dc2469520804b14dc8ad40058182041401280052df23c640e38537036e3c1cb228e3f00a611e4491815d1da6041c77e41b7adf23c6429b8f1d0aaa14d433f81b6838f5be49d48f14820b03040128dd1038e009408281d3000a02a40e281bf0462099431582451c82234c78b42458cfe0d6a118ce3d11a63c4a0e2c095097a05ac06387a526ca407c1d081c506be36dc19488ad01d608c4ae541c7804a18ac08281d3000a02a48f681c7037e099415982450cfe0d6c0618f13237a3b421adc5550c4a2cdc8608b34848b3c5c1228ed485671024159969d12090ace1318956838f025425e816b018e1e949b288bf203e0e840e2835f065222b2082c0c1020905960c681931cc23e647c74105804a0014082862b22ee47b44c04147890a12a2082c025000a041478280f309a9005629b80950029041600281051302009400280a902ca485c13a81bf04ca0acc0e381470842158c8178b4116ba43fc08893a9276234743a4866d16ea22c42c888b4856738ec7178245896a4eaa0a3c27504ca04444da4107888a051a082c0250c5655fc21580f3896e14dc23c921702ba4d6c330918901e6145c37391e881e7041c512916c8107155c13f9298804b00940e98409000a5be404180f3020a415478794110d22150a082c0c11e1a020c315810503623bdc7868f110db218e4312867f0d6a330a0d8cdd71dd5041602d8445007e18ac68c8f0d03623b340828eeb04c6206414783031dfe0b6c009801d00460ae43028244836310247868dd71dd6098c4ae40f38182001401281d301065be407980f51da606c43ae8f1483633c6423585310812130c1a787bb0f721e0c8578da91dfa0cec2bd835509223bc2079c025000a074c04182b301e603d47688d210c5611ac2988f1b0cfe06c40618155080e0fb435b87ed0fca137c3f887bf07161c720d8c4c3018e025401f840902d215ecb718119203e4a342b8969d036247dc64896d70cae4cc21a6c4490d990ace041862b08d614c415986d9069e1ee48578da907c200f21a5c6b30c4a19fc4b742b3869e1ecc3df87bb0eee102481c85790566050c08c834b04c61a521a5c555081215c450282512dc23bcc01d8e8085670d3c3dc90af0aaa03d42358409274a469c76a84ad0af605a477995590ae20d2c5814083810603043c78f0c81070304b198e3d010638ec22484af0b6a1f2a041d633199a38f42358531081203d41a78e2f0f72130c15990af1c6636a40418890856738f49db8ab104fe07f43dd88910f0617ec97d423ba29a4e92112c6250e6903e61d3865a804b001401280f92df2030478795751e0103e601280052df203e40608f052aea3c6207cc025000a03e2105c5c10b7e1e820dbca632182297207cc0c12df203e4783862b1e121acc312867f02de098c31c899f19861b641d386d30cc259f20b7cee90ae202fc78440f9adf255d43d1842908a6430478e80638d6619fc62f8951074e1792012c005004a018c0608f0c80c7030401280051e0a001471e81112df23c6429887551da2018c079c75d1e25018e04a8e3d1a42347c05484ef129216fc91a80f9088a1aa40db4025800a009403180c11e01018e0608062817f18944c24063804a00140e98e3700c63c0c2249327095e494c3a340639c6e04440298d150a621d5476580630106082c05f89b71dea3c2436c8a9d16da19fc1f68c42817f134c3128f088107130cae196e312ba40bc1a640639dd25a7c01990a904ae03ca012c0c1004a001471c80631e1601d64c7932680c700940028e390222014c0418165017e085c031902f16ba05bc0268e391a3218ac0b283030d520a3c766844501be4e1c3a48b750f8601d4a518251090259f411d891b0026104c25f846480c7009400280831c720444029816500c605be77b8445028e3b340b781b680c7) (q (ReplayFast.packedGroup 6 0x3f94737803924c64a3c029804b0cc2154c0ad829b15321ef414081430e6e3f3c0378303021a285a0b5c181031a001405480450b8a05941158edb02d639b489e915f021a1cfcae190af00e21abc7f0422b851e001405480450b8a0594055834f0aaa38c43de805305d2103c39b825100de0c0cb3e8eff021a080486f94ac831b001405480450b8a05940c68edb02d63f3473682098b6a055c35e803122be48648a487410b3e57220c6c5c5031906f635986250ba506060228005015206040e9804103273b840558fdc8083098c020862b0b7242849318293251e282c33082e10ac21e2c86e81bd0e560ea48538228830302a400280450b8a0594315818103260636055937f0319064e2e28fcd0d7a18e436c8fe10cfe1894661418d8b8a02ac1a7855504122f343dd41818b8a098c0e9828f10320b8416d83f3056a59f477f860504025b54195416b850a3b6a0b2cfd901563b72057c0310d7a23348a840858db214bc529407f80b601f62da8076808b434c00280452df201fc73a808500fa3b8c01896850e721cb45188fc9255e47ec7f84085800a0114b7c807f1cea3f7c771803100fa14dc25b953f0e5e51fc12880a925923f2405580af0526012cb16822b10923f5203ec045000a5be47f68045000a5be40428fdf1dc601fc73a803100f9021622496f9000a0114771807f1cea00c405488870f0a160c5dd87470e9209e412887b51df2056c7e480af009608aa03fd6f9000a011404296f9000a011403f832d1dc503d6b9580aa80ff5be400280451fda5be400280451dc601fc042d1771fbd01feb7c8005015202ac8bf87c10f6a49f41608fc880fb277c3ef810d00e2013423c8832808b374402240758c561152022c005008a01f403a80a901ea00c40b281bf0c5602142dc8181242e1b3c50587f916be09ac03f910510a502160028071132a001431581d3010a0a1490b84451b2a457c15487391f8a1efcaa484210ac6511c21e84810cd90216002808500e1059613a804481eb00147388275000a1f7c03840858892249c8d7874680ff11240428bbb13de168c4f8407d800a03d403a8e3100fe014cb42921701e61cb42b490a91dad01d68bb80448093025425e8386808b01d4022972b0c4e16e4002807101520604b0880490ff201e4290838701a2439c432928f00fa156c38483571f7d03d603a972b00ff00140228071000a1f7c76f4075808a001403880a90c5647b422a852100ea02ac03ecfdb0e160f0203ac0a9037e00147708edb1dca3b7c0428244808b02a400ac095097a0e1c2dc80151289001600280f5253e011403e816b00ea01fc0b2829f05710596b7c8faf0ed6399203fd6f91da638fc0b28f0e80eb434c07a8005255e11e490b807d2df201d425b935b02ba14dc2f583ef2ab608e403f4075808a01f40b580752df24ea41d1407582d601f403a416b81ea122c00240f5818203d20b2c111046103d603e8005008a0594b7c972b01ea3e9c783829f207d03d6b7c836301ea00e48cc932f1f5d03d6b7c8ed301ea3c3a0b2c0c1008a01f4b7c818d015206fc0b5804500fa5be40c680a9037e059422689e882cb5be403e8045015206fc0c68165109a27bc0c981d713e9064e37d86f513e2556c4f9416b82ca14d44f541678856113a0b2c1931e3901f60029611018200140b2816b0a6e01f431385b9008a059c28689390c2a19f42c590970bda0a5c43e41678ff214dc31385b90676425c2f682f9052e47740b3433b8abe442c010804d064616e431394812106104c50586e70a221274b2842f9861a061a0b2c00502ca584216ec3230b72189ca40921708f2157c8f080d109e10596002816b015201140df807d0a7e4c8431385b9242e154c0688a0b0d9e50a41d7827902ca21320b5c07d0956001203ec0050c4e16e403e80912d2605ac1c396110a7e1434505908f10fa17b203ed575000a5844002804505ba0be403e818723ba1fe431385b902ce17b49318a0b015a14442ac83b280fb0014b0880050b72189c17c833b061a1b3c50585150a222ef42dc862729020a5c03e9429104e5cba1aac29d2c410cee16e800505f200fcab683298b72189ca4082972c22425c50586cf0a2a14441d98bbd0042209c94696d705b50c3631385b9212e0ed42f642fb8c4e16e4068884b053a50a217cc00507160b76002862723da00148bb80a9008a06fc04ec6270b7201e4b0886c509da0f1c0688855013a425a162c62d2b310ae6b7c839e838719842a3857282d716e4048838726261394b08416790fa423c28a851107662154a53837481d30b7417082b90195034650586cf284d027631390dd058a4f5a03cc6270b72286442585ec809312ec31385b9009217b427196108093282c1b08575063e43fa022c00500f2011402481670f9d0116022807987c2025400296f9015201e40b5809d09860bec0638323009a25242b685bb05f20eac074811119ee3a84b289235088a016c240929b084a3a0c06887c081d300141f0807902d6027404a89490b76130c06382f901d214c402680a9012a0eac2dd84c30ada0c8c06396f90ed633dcb28844500b61204254867f1d5d03a603c804d015202540b5800507c20bec04e856d129216ec1d596f90986031c17c83231c0e070c91a814301d221d217cc56d06465be46948d251c7e594491a848125361114a238ef103b7) (ReplayFast.packedGroup 6 0x263493c412d800a550c81d917f0f8a1f8c8208529104a119c171832f1f41045600285210c5604540e98deb1d2e410c81e904b006212bc43f80c301d2134480341158c56001429081150cfe1894096813d12de1a9c35982232ce625da096ce93025a564c86090cf16da440405f949f1cf504b674986b319ca189433f81d3133e330c36c83a70da603a433088fd1cf5045600281d3208237d48238e9b095e04f4455900b01d200f203ec0631e0a0014aa18f01025a38dc029807d02b23c0a074c3fd051e0454074412d80c63c1400295431e0218ac05496ab00fa3c0c29d8f0902de18e4b63406381f600140ac8063000a066c0cb9543025a11ac9ee87b9215e589c7768f170d66064c218827f24e504b6775812d1e15066e78995432c4e3c320cbc0050c56550c85c8555032e1eec3d989ad0e4e066c78882830c4a19fc77b96670b55065e85c85550f761ecc4d6819703370d3478b85b50379065eb728f10824f0c643d7406380c603ec0938eef000a18ac93e87b30f7e45fc9da8f1283271acc8c34127800a049c0acc62b2769049e093969d08161ecc0d8834d1bae3bb2031c0fb00c5049eaa18004800711ac00281c9095e22dc459819700ee5ad48bf848500061af435c86ad02b216c43e0845b0eca1f42031c1271c7a018c002418fa2fe4e540c7418d8236012c0ba811506061a3cab680eb142e006cb00866304ba0fd4aef96e6824f001403185b5000a550c49e862b069e1ecc3d793b51285018e0e9862b04c64bcc08d91f900c6006c90082b280c719e4318863d0cea1752022c5552c51004e0ba944c800b5be4002801300c60114093929f1dc5049e00280132df2049c73a804500c636746d0862d126e13447e44127808a122c0314045adf200140098fdf008a03047714045800a0114b7c80131fce049c73a93dd0f7a1cdc01a805308d6018c8aa912f244209440a18687021a0d549648fc8824f018c00296f90026049ca348ee2824f00e400280452df2004c7f3846b00c6367c054844500b648ec45b87bb0f663fb43c187bf2142109481c85210906121c2bf865500e202544a485ad05823f240fe827d0bfe1c7c138825505560baa031c0c1000a5be40098ff11dc603ec7ef96f9000a004c77180631cea11140188005008a5be40098fe71b3e00342da82852dfa47ec92488230226043c39c82ab054e41ec3c8875303364ec2031d6f9000a004c0228fe70f4610a422990c100c63fd207dc0a90155004e0938013253e03ec00986270b72049c0228005031a5644518418d83a64c842dc862729023b5c7e180312a921ce43d6915f0e4609e484b40fb81f6004c94f812682d71b5c62040fb831a001409380131c62189c2dc93210fae39a2009c0c10025037e66180afa9fe317a009c00500260d740c680af1dc23f1c1548e72815f0014009835d015e014c06f915f0e721cf43df8b750b6a40e43bd915481bf1e6476b40af800a074c0c6801306ba049c02280a91cde38c466c8e69046216d401b84450b4201c41cb908680270014093804f0c56074c00991d70836158c0c98475035a02bc33f8c5d100218942778d99245d02be6d2816a802700140e9862b024e063402280a9042e064c115829b00263664770803101be07ec39c80990f5a071495c4013853600140228127031a18ac0e98217032608ac122803100a6074c2da82852dfa47ec08687410e721cf44d687bf16ea02bc8aa82510026362406f80fa8027013c14783032cfa004c9224245824e011400281ad048a3b9214dc005008a049c0c6862b03a6085c0c9822b1ce606b473b82458cfe1acc312899f198613bc369422b9b223b747378fe50062037c8fd873903f71efc07dd549294610e407d4193831a0114002822b0462064c029818d024e01140028ee11fd600c4095917f00e21f044c98dc5257202620c9c127042e00140e9862b0b6a064c01891fb0e721efc9249549294636540fd4231800a01141158e7300fe39c2115cedd1cde3f943b18fe28327492476f418daaea049a0c0c6af00e105ae06f923482cb156c1824127818200140b5812702ca3b6c73684d11f8105960c081650b72049c0b5862b008a00140c6846b239255243d9418d93223f0a0c0c165024e05ac00280451dba38c476b81fd067209e471386a704610596093816b000a02a40c981651db639b409e8fc082cb05ac002835d0152049c0c991ab000a38c45908ed6824f05ac3158045000a05940c085b9024e3b6c7e0827d031a3f341eb96d2831b42842dc862b07160a5c3fc8fe1212e19fc50588ed0765049e85085210c560114002846b024e19541d08070824f11ac29085b9008a001476b927d00761ecc45b907b0f7e3b7c81c83c30af21fe477280710c2e18540ce867f09660a943c583b306d2515ca4581271241060600280a9032605ac0b28181000a18ac2b88fc1017e3f820c0c005015202ac6eb8ed682cb05ac00281d3008a02a47ec8edd1f8609f40b2883924fa050c3d987bf22fe3f8c1e183291f2d05ae00281d30c5602a40c0816b031a064c2dc926305264a3ca4086a7047201c42598005046205341158e6d1fc200c429794bc845713741154239812a159c1f7422b807211ac73b852f142619541158e7084633b6c7188ee508d60ba42978a13297e3b7c259822b878601c20c6c16b030201140028fd91dba))) (q (ReplayFast.packedGroup 6 0x1f040c48ed322e24904063815f09ae119c8ca9353289603ba0c9c0632df200140218e3f00a6064c29d97311e3a043411281f51de1064e03180432df238fc002800300a605bc787925d1e2905be0268e3f1a4a34a429e847902ee460401288091062556c7788f1d093e089207dc4671049010e002800301f6074c214964f027e1e8c0d18043200103ee8bb8002811f018cb7c917f1e29000e001807da1b60012001c00302de5be4031807d011e03ec74c903f20921a9c0188063000a5be40c99045263e3e9cac1873d0e7e2dd485786b12441064e03196f9000a00c42248523095e22aca5e902302860ff4b7e91fb021a1ce49ce81f082df05bcb7c8063000a023c81f8df100fa091482286130db1023e00181932df2018c03e80fb1d3200c482486a7011e18741114193800a5be4031816f1be21de20b7c0fb000701f403180052df23c1c6938f1902de3c3c0c980031e2a14ec7878f071e3a556c883867f0a5e1554648419380c65be40b78f0f1e0e090478c416f80c65be478c96f900c6001429e8d2912c2097203ec16f032608c403e802e848b018c00296f90a4612bcb5a927911b63e9a03ec0632df2413433f807d207e1acc2978c9f2bfe43048678c99192616545bb407dadf2018c8268df1000a59340bb89612b264504215807d208908c6118816f00c60014b7c803904aa091482a846b116e09348974255a35608c60b780632df23c1c78c823104aa3c3a001c05b2df2018c006800284ab3c7433f82548463018cb7c816f0462001212ec0632df238fc783842b217253143d996711e29095623586b30a5e31acac98c9e849b0534365424580c60014b7c8d81065a3ee43ef905a8483018c00296f9069e1ecc3df917f276a3c52118cd811da61f7c78a817712d5064e22a816f80c60014b7c816f0a7a14ec226823101f6064a0b7c0050a7614f411880632df202a4055904502de059c74c416fadf2018c054800501564114824853d02de40fa118c0632df23c3c7838f191e2a3c7435988b2832740fc0178c4d2099018e00290db00c61fe403181932c2108ae3218693211d07160e2889e832f00844444193800a018c2dc8627032e14ec0c980a900d60344432886d0b3a21c2035c06b210507ee31380fd8b7207ea035c6270a7616e497085750a7a0344035830d10fa423c2c5831f284d01ae2dc86270a7a14ec97080d1212e15d42a78429074e08ac93891e5082a1d841d88729049a039c07e806a845714ec31385b901a246520cbc0632c2208ac04a802100c6001429d85210326189c2dc85ed0ad250a413c85c50392122cac28197052e104c37f888903da24d41188241048a44f42508870848b3aa41978e6684833c5c1978ed48463259448b8969066e24aa115c0630b72189c002853b0bda07ee50586cf04d507164508497113906c695b839d0429064e0318627000a4ed4031961100c601e40024081853a20a203cd585085614f431385b92902020431385b900f2212c84b82970325067631385b90c2a0674a13419390fa423c503942680c7001486d8062825b564c86094b080c7018c0ac8004820f1acc29786a5193e2bec0158bdc80df10941c292ad00dd03e6218819281d303a431b96a081d3013c0e983fd051e59cc0ba830310521a64369922f08fa57ea05fc6bd051a1fac8a4873f086242bc173407fa3020012031c10700fe02fc7898063000a3834707806d015218acaa1904f08aa417433f84d1202601343d880e9025a21c4061872101f20d6c7d98357185502fe08380bf0c56059a05fc10725be1f143f1848500c601fc00295431e1a3c6cb5a83d3104a3b4408680be820f01fc03181071d4a10a4258905c820f01fc2248063000a18acaba954308aa38f474f8ead0a4212bc33f917f065e49e402d81470f82398c0c4810d22e217cc06183fd2d5d03c6b4087ec80ff018c0e980f1020e18acaba845500fe06c401881fb042e07120fdc4450b6a0a148fd88230e720a94aa483070b8207ea0e2c031027a071480b42238b6a0a148a941b18996001475484450d6619fc31285b5050a175c402804d0f62458c66181b12b3907162da82850d6618948a9419b8c4a1e72096c09502be031c0d89673086a10e4263857510de153c32b824d2ad60f14035410781e2132c00281d300c618acaba845500b604b40cd8d1d1e2e19fc35986250f62041c661810d0db208940748eec836302540af80c711ee0e9ca4c911e833701fc0784197a1c247e2096c34b1c8104562ab825704fe3d4a078c063000a045431595752a86115429080f102ce04b4829416780a64b7c3e087c91b8a1cdc3a7915f22aa4b5c13c93c2825b1ec412040f1800a3a7475184490cfe016c242917f065e12a43e280f11cbd045603180050c5655d4aa18f0b1c721154788844900a61484197867f25be3b340a387c501e304343f18825017f0134b3f408fa86e0012031c00502b2018a03ec529011d018e03180050c56550c03e9043207a11242578523090a016c21280770f8a16b43fb80f10a0901f603e8063000a550c31580bf022a059a05fc0052a8618ac0968005023605bc823852f0cfe1894359819b208e18e486080bf200905be002811b0a4605bc33f86250d66065c0cdc1071939065e0028639218202fc4c54107933e330c36c83a70da605d4a4c810682df148c25780052d6a) (q (ReplayFast.packedGroup 6 0x124c54740a5a8061cfc8b980a481cf006c00780e684a7027c22084850a4612bc39c873f0fa64f1c857860b0a0a16c42d992590d56136c1e8846d0dc509262728386826b000c09680b504923d6c2fb81351d7602ac2be824d0c5249f42ad87bb0e4e3dac3118266849b02d41604249816a1e8c214813f0bee15f4a7e80031ed6564c8e64135800602d4a0894690d2204d47b3412d800604b471c8e4d0492428474f85030bee16342be91ab1d263a8c33f824d192e06b48608e7d0aae323a126c0031d46393413285291cde06ac74e412d8006092472685f708aa11443fe8ea308564344923812d0afa19fc169802b192e30f43878cbc8493000c1248e9f1c9a140c2fb8ea30c420934749858d0afa19fc3d88c59089a32da124c2490006393428185f70b1a3a8c33f86230afa18b412982a5196e095686788d905bd094e0018ea30c5a0f3c221842b0afa188c33f881d196e06b4314424da35609260608e38848b12149b392ec8483113462542318cfe30ec46c8cb6844713ec295848526fa31dc2268c8283a307441c3421192e24e92104c5af0c3e17a20e8c1d10412145a107c6450982082410785168413130434d8386839b19242e181cc831f43540c741938f221e5442088130325070e259938b259d06663108986832718042c98718831f1554b4b416fa14246ac7554167866a06820b2c04d012a46541d5938e82bf14f416e413d92b2018209bc5af0c3e0e32095d4fd15522d8a093c62d0c1d044e9f99594820f00dc083410f82ae1932083c28b0aae266404f40ef833e276c91e815f07fa0b640f840e9896a22f2054c257234a1cbc6e28500814b14c48d0408f85fe0ee2042ca9d250101f614b909680f316e4a40872280df01e48504063a38210c40de405b812e107c4ce837080a7054c1b8404382be53b2002d0970386389a001c05b0086000c0298063000a5be43168d9b03a601bc49b816709a24052037d6f900c6010c001862d000a366c02d81671c29010e001805300c618b402187a3085253f43d885968087001402980030c5a50dc0e980431b360c8c02d80632df233dc7538e831d42148c25796b524f23abc73281890136057c48a921b1d1e157c14b940a8087000c02980051b36018cb7c95f925363a9c23380431d5d016e03196f9000a436c0018053009a01bc6cd8f15011e1214b5a87c51e3a3b4c3f183d311762092029c0632df202946f78df1010a01f402d803100a6000c00280a91b3641140958fa7012a057c07490091b364114316904d0232075c04d838307fa408a074c0c702be025431682930096159c1c894ed04b60922052c05b00fa00c404293dd0f7a1cdca3f82510f6641ecaa282792332055c00180050c5a366c6f68061103e0b6a03ec063000a5be403e808500b64f743dc90af0f661eec3bb800300c60014b7c862d1b36029486d8f151de212bcb5281270b5a1a9c0b285f0814b000c0028d9b00c65be40528f15095e5a9409385ad0d4e2862042c00300c60014b7c80852e7a40fa042c08500de016c0018063000a5be4964973d201d021600280031b3618b402d806f00c65be4149973d207e41641bb871107061bf402581ef03ce0ff41ea87ff1f3901f686d8f0680df000c03180052df2436cb9e8f0e80b7018cb7c806f00b63a64741807d1d4211ac031800521b65be471f8039000618b46cd8ea70a4612bc4288e8f052e0ff46f68377219e3abc484807f8d4e310203ec0052e7a000a02dc00500de000c03196f91b365cf403e807f00b60914822405b800a000c6cd862d00c65be401c846b23921ecc3de907b0e86111402d88b7202a5b4c03083fd0c1e4d34b73407f80de001486d80632df23c1c77888b91e2901f603780632df2403c828903f08de45fa037c063000a436cb7c806f1c7e3a6401c80031b365cf475388b71d4101be002800300c62252021c67f031d0036191918108f2485c0bb83f104bd000e03e8063000a5be4021800d1e323aac0298031010a13ec222800320aa1b2c0a684b32b061ce439e873f0f7e2dd4857806e8007021403f8002810b018cb7c800d1e32010c75580530006001482d92df0fbe1f043e48fb91fa237143a7905525ae01dc136915e801b000c00680e90f62000c0029181010a018ca8a853b276a040cb7c813d01de111408386d91f3a486488c859b29fe29fc2978540820f0ff40ba88d681df000c0029181276a187429d81d3010a010c03196f9201e111409b85b5042103a60318005001a000c29d93b50206021402196f91d5e19fc8c087b11d42041c352852f051a2bec0ba8e8e801b02140018063000a5be4077816f001a414470a813d202a03a4030828d041103a60749672801b01340c984af0a4600c422496f900c600348bf848513be49249f387c10f8a1f24089810f0b6216cc0cc8dc522e21fdc39b915f0a0a424c2e4866f04a611a426b4193adf2018c018800522fe1f7c4ef87c51f5e04343f1923101f641620b7c003010a03bc00280310a7a50dc404861d0d4e088a077c0030086021400280632df23a9c224917f0f82201c07796131d4103be67b81d30a7a485ca1b88091062154c30e86a71d060a2c2ed408580c65be40028003008638fc029816f1e1e064c77e86bd01de14ec3d880851e3903be03180432df238fc001804d1a4a34a40028f15095e148c04793e7065e) (ReplayFast.packedGroup 6 0x422133c2671ced059e37581bb02cd0ac65338a4b089a29f214ac4af0a9509ee403847926f5017602e8e7084db050c8c9805284cf17dc1eb86210d66140c2c6857d0cfe32dcaad8cb8849b4b8c282424585f6425a11bd26d065108ae31582de83fb3b447898e3d1e36350478c41db9a5a347409b8ccc839738d40618efd22623bd20ded61f065d0636220824482cf0f8c05d414f8a7e11520a3c1351d4104562c5857481230244049803281f311248de834c813b12cc9d6405f8a42114202ec4af114500ce1da805f074602741e2862100ba118c02f83a3076a00cc1d48555069e11ac3dd87b9135a42bc07c81bc80670ed433f805d08c614bc02f83a30d6600cc0d680fd0ad60764084c0af043a2544226898281fb2da48eb80b1089a260c07e8c9e8163267c64e8cc3074e526204ec05f0746017423180330c5602741da86b30c4a19fc05883a9035a2da44cf8cc301fb198c10e40b18cfe18942aa846b219a564c637409d8c56017c1d1805d08c60ed486086b30c4a19fc4cf8cc30cc2087202fc03300be0f14990809d1b3601ba04ec03300be0f1402e8267013a01041e0409d890e017c1e2862700664a3c1d8826724c60a4c11c844500ba118c0a484b326420ea435384dc80fb17b4115927080bf428413383b1006618b402f89370751017e2fb803300ba09341e0846308d600d402f84870a76586c1d0405f8bee00cc02e824d0782118c9ee87b90fc611ac08886e507690176265805f0c5601741e08059286e47b422a83b5090e0e84290867f022201ce220814680bb37441d08485006618ac13183b50c7219fc02e8c8912ea2dcc312859f074603f4640405d9682123c084921e8077564caad935a806701741e28033074200ec1d483352aea0f040ed92de80bb00cc1d0848500760ea42fb80b10afa20fc25783c105e20ed2019c05d00760ea419a826707620274243803304f201cc1e295750c560f0413f8111074616e484b84030ff246441da82030aca157c33f82570042233c44690c72ca101ce03e8073078101f604e848702da0cd2019c05d013a121c0398033078101ce01d83a9091655d4b22813f085245641d183c529fa118c3338b6b0afa0ed436986b318b500ce19a8059006604447cc8dbb022a154c1e2807d0745017601d83a9066a107c02e846301620f1413d964502b20f04243956f1f31017620f803b07520174233813f078246542a98073090e02766cd814f074501ce19a825700660164088890d00e5017620f805d0746053c243809d0769053e01d83a9066a0564b2783c50b4e0f0204ec335051200ec1d4815504760f14aba83c100b20444112405d80760ea42458d9b0782121c088853102aa1ba41da403b866a00ec0a78487013a11ac91c87b9215e0ed402e8407083d017619a814f090e027402e83a1007648e43dd87830f7211ac29890af236e1ddc0b383c5031a1c9c1da857d12c506360fe8445068a380a0b3c445007617dc1e183a30aba2ac40fe85b504fe3a04a2495d52c5208dc1e491370f0e0ac204ec14f090e102419a846301620f1431591ed076a0e842ad848502ce0e8c2dc809d009206fa0b3c5c50c4a15c463f952b11f9053e0a783c502ce0e8c6cd83a100ba02c20b3c14f078a0a5419a414faa86118c02e81590741017e05883c480bb11ac29184af04da123424284b9000e10340a78001090e4bb4b3787c503961f8c2534007890a11042358523095e1ecc3dc87bf0fa61f8c85792ed0846182c28284a5094e135c003805d00be0f443468651067a4f1c3e687970a8a18ba0a7d627078211ac29184b9090a110425784cb0812103401d833502ce0634222814f083d059e204826707621e040b38189066a141c01d93d90fe512e625788d128ad08ee11d96a2874b024c1d24003800624a2258c00311f512ae001884e8953000c32344a3800613da217c003085d12860019492893b000c3c4449b800634ba24cc0031a6112560018d568927000c6ad44918006352a246c0031a01121e0018eb28907000c6a8448180063cba23fc0031ca111ce0018e5288df000c7b3446d80063c9a158c003056111a60018f5e88cb000c79d446380063aea22fc0031a91116e0018d4688af000c7ab444f80063c8a224c0031e4911160018eb0887f000c79644358006390a213c0031e4110960018f28883f000c75b441580063932207c0031c91102e0018cd087eb000c7a143e98006391a1f0c0031a7d0f5e0018e4487ab000c79f43c780063cd21e2c0031d810f060018e2c876b000c76143b18006340a1d7c0031e550eae0018f6a8753000c75c43a380063afa1d0c0031d790e7e0018f6e873b000c7bb439180063cf21c6c0031ed10e2e0018f4e86eb000c799437180063cda1b6c0031ec50d860018f6086bf000c725435d80063ce21aac0031c9d0d360018f5c8697000c7b2433b80063db219cc0031ee10cde0018f72866b000c75a432f80063d2a196c0031e910ca60018f308633000c7a6430d80063d12182c0031ee90be60018e5485d7000c7ad42e980063d1a171c003199d0b660018d4e8573000c69b42b580063582159c0031aa50aae0018d38854f000c6a6429f800634ca14ec0031a890a6e0018d3a84db000c67e4267800633fa12fc0031abd09760018d3484b7096c5468bd509422f0a12dc25b1516126c5e3425b892a))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa433f80c11c763a9c2be84430c4601a473090a10c5a140c29e858d1d3a32dc3ad90cf0d1206940304069801a010c0d58ea90c4615f4a29819f00a202ec1528358808700346cd8354801b01a420582e3001a025427d8043087212b425e938f082a031c31385ed0d4e01ac29181652af6119c24284d718f231d43f4859d0e19031e034804308e612b42a5404380d2102c171800d012a13ec97085bd0b760c8c02180c7091e5942034c00d28a6067c00d80bb00d21c040a08163123d01a627d800d033e04c4a29800f01f601a42c6862d069e13140d891a903a61dba1a7ccfb19ee188c46e41b18872067c05d845308261f842f792b70bd903ee04a86270b7204cc0fd940b0bda06c43f0400d89f60034b9e834f2e7a00341d08397028e1a941d1862d08aa148407d8eaf26064c4423387c125363714b698e8481f71adc2f9809b0fda1fa43f887d9074a3a0c07d929a874b1b8496c43a3807a0ea4747400d8742103c21a81c10882003420a83a30eb611ca1d1c1c126420fa404d82f8801b102c171800c8743074c1d083a308161054316811307e10e8e1d2973d02690e8627d83a1074a0e8a1a7c34f02650e9627d88af012609cc14b83fd0c5a0b8475781d7219e121433f8c3319121c0c64643a388e618ac201829710ae425c2dc8846874312bc22383a103820a5c31686a50a460e8a1d0c5f709f6024c1cb81d70d4a0e941d043a98a4606621d2c279088e12bc850862d0a420e8e3ea8896874313ec4578485074106663708198874317dc28182970c5a16345e88bd70bf22f4a158c6e10c3a0ac21cbc0c11c7e39041afc6e10a5206621a7d2bb022b189c05c8114811f023cb64434587f605d483482ff23e207e407580e721964314a4c9554811f023c3158e98866b1b8415842fb83120bec05b41938afa2682047c08f06be06ac0c9408f88860d7c2fb8193011e09fc72e8e9b21423a5c2d780170386363409a427fa60a4e7c4d1408f86be064c0dd93bd0bee14ec0479305098606d49cf851f22da191420241938326005c74a835f0bee024c13f84550ffa075c74d86e10a5a15f464d427f8a423a5474d86e103320d7a0c9ce95088e0d7c0c98e970c5a428474d94370dc204d42db827f05f7014403b427f895e148405b81890a11064e74a835f0bee024c13f84550c3a075c74d8193026a1f6c72e84b50dc216bc1af82fb0a52205a17dc051254d064e370861d0b5e111c26584af0a4a1acc6518193220e325213fc5af1d2a111c290853d1d3604d437084af049b1214126408f8a42005c72e80c11c6e051404781350a6e3a5474d84470dc258343f987f50eae1f0cba29356811f030471b801704fe3a6c290808f0fda1f943c184431cba12cc17d961f1d2d0bee1af81bb277a140c31682fa837706ecad142fb9cba3394671832b05f61d6c74342fb90b6206415293011cf5023e1af93bd0a063974259809319ca338cb3083952b5a3a5c74386a70ada18b414b95b906560da41fc808e84ff39740608e37002e3a540a28521088e064448e876d0fe6571c9b6924d11fd070606083c0802f011c73880171cea39dc3708529002e39d40238e7107ae066622384850afa4c443e387c510361fdc282850b086206249fa860680bb005c73a80471ce639c41eb81c10332017422a4199802e39d40238e71089a066473b41c1808e39c400b8e7507ae024c3068e7680bb1ff44578a56808f005c73a80c11c62017473791ed0c3a0f5c1d285ad0a6e12dc0238143038239b401c827f1ce60a14b3d965e84ff005c73a80c11c620174b958e6e8383005c73a80c11c62017473791ed07ae0e9466c8cd703824fcc2ef935a8383005c73a80c11c62017473783d7012614dc10784b7277a07348b681d0808f005c73a80c11c6201747378537096e0f5c9de91d112fe45bc0dd90ed225a145a00bc017066a39cc2da83d70576431405d8051036a39c402380771cdd011e1eb82bb0176140c315801708aa0124022d3310b7e162a00bc33507ae005c060862b0576431405d8067008a47b40e090e10801011600b8e69018238c401b83351ce639dc13f85b51cde0e5c35986252291005e19a8e73002e39aca088e31127e39dc35a86250679002ea8b800a802f01c419a8e73008e38c41428045068a39bc1cb82fb1cde12cc0238e31042e0d3c0278e6f066a39cc1428cd907ae335c20e841b0ac6119c91a80171ce2148ca5a434f9cde0cd4739834f089a39dc340874c869f39bc19a8e731cee076635986250cfe1a040ec4345808a0cd473983d7008e38c4142809319ae0d149ad897f0a6e179c0a188ef1cd90d160388e77069e0cd473985b506890d3e19a8e7307ae011c71882850b6a024c66c8cd7100a42d41ef8e6c868b44247384045874239b40238e31068a1b241a786a7066a39cc14285b500890e860238e31068a1b2466c8cd711bd0d3e0238e3119b2335c01c88df1cd90d1673786a700e20cd41eb8093072e0d1401c8e6d042e08721a2c3351ce60a142da9149013e187439f90af2b5a148422a433d850a453c877433584e60f5a17dc8eb1cd9001e003923a80bb0f5c02e90a1079e148417d8e6d08d6195403895bb2a810bee73b83d70a0618b42fb82678b1a188c33f857d0f6232da02ec4cb07ae39cc73b86b300ba18841368267020e39a48d58e6d035a14bc33f80fd0ad6) (ReplayFast.packedGroup 6 0x1b8431187592202433c44040f782f2042c850853704e6373431680c1058a430407b877d1c7503de01b862d0216140c1038297289e0a9436895a7058a081485090c10aa605e4229853701265cf413e93550efe42f43ba80f727da023c1288413082e06941b3844b04b505e6085862d04e6026c67b854d1d1d042e04d840f081618b42a6409b82160be411881790c4e16e4143801702a2026c20a804900d25cac1aa81bf0a5a2314024836b0e420d5c5948aaf1152092204dd6d3013614cc35b873f06aa42bc1e195ad00d10a1e085823100225cf41aa809b082905e608582f9046218b40bc83550136051cb9e80170462042c17c817906aa026c0a3847305c6102c34e815882f3042c17c84730c4608c4008804707da14d433f8179028e08be29b803b193905e6b6986b70ea21d02085c231050e0dac139822f011e003400b817903765cac37f8147260a5b4c085806882f308bc047862d04e6140c2c690a1030a003400b8231115e14fc15f90c5054a0b541a7817885ab0314753857d0c46110c40e42bf801e21a415f80c51ada3a9a15fc185069e05e400b4231818200cc13980c1045e023c00680171c7e18b4281858d0afa390431183ed046108be20494b283eb56ec22941f380223a9c6788cf5018238fc29e8007028d040e06080330022040c02341d182a610dc26d41bd80721a94a2c41ab81260e1a0bec5b90b1105e68de8159838e01a2081c0c1028605248c98e2e809f1bfc0d983db0175002e01c809f11861d0439c82a50f0641dc0054023896601a2008c53b002206ac6cd804f02b2008cb27847f08e60304081803308860b5421a40238356008c0ac853b0206366c00881ab0156036c1b084490203110c16a40db815611a205fd1ab011d013e0d58023009e366c29d8011035600c40ac93b50c3a040c25580db02020cdc22b839d0a5e02fa080c4b325520c14061839525de563206dc3af087e2324227404f9b3606ac0bc8033009e02ac06d404f835605e40198031002214ec1fe88f51b3605649da861d009e0c141d783370cfe56342be84b3029a14bc3e087c71b8a45c4393809f09b247d44b184670aa62da4196404f8a7605640d58179006600441fe88f502fa0a3c02781ad277e06f4259814d020214bc33f817515f506f624081f3087d05f60be843f0b4e109a0bec0310966053408086af0fca1fbc0de874322f10406954839c81b706ac0bc8033002214ec1fe88f5089205346cd846902b20d8408383f50a7607d2008c53b2142036c0d5801108de04048d582ea820306ac00880db08de0a1429d964f082a040421d805902b20e3410485a706621b7c18685530a36145c5118b68820300440d5964f082a11bc29d82d9054e083c0ac838d039a08242d38dd90dbe0c34256851b0a2e288ca4240db8356008a008c1ab0022008e86d803280230afc19e81d100220a1419040118a720564a1b81d1057e025c25b82d1068e462c28c80111d2254f2008c023002205f40ee80db05465484080822e868f50dc169853921d50c8629c803b10f614e44718159153e0c84ac988ed092e44b447043218a7212dc278880f144a27ec28c41d1868e12dc1c381d10b7e0afc190817707b10d1e25b81d10a72145c1c993b4864314e40be880f06420c7489641d18a720afc25b81d1070e0d1c2e186350aa2462c36a880f2a6a0384b984347874e462a148c4b703a2083c0e68290864312dc8ad8320867b06ac15f80ab230211a2190d1d108ba3e6a15fc53921410a468b6810506421baa12ac17d0db5073e71e8eef1b763c620b9c34712f605fa0b2c5b52c95058e359833c82b70be41aa86e108e504562ab855b209503d62919458818b0ce408a80f520ba0ce4049815b20a603141c384ad2552417c31582bb01760f9430c415b81823c5c07a905d02b6405c0b985a71fde550c82f415b81823c5c07a905d2356411c90b8553067222bc02c80931c32385c21083df0ac619b401e905f051a0cc207ac33901ea045605a8ea881eb03d40608f1681eb03d47f78e191c2e00c4a6082bd20a61cbc0e38dc52a4a3eda07ac3390126436c78b973d20a618b422a852101ea3aa40628387095a09cc6ec905e81eb0ce4a2895791f6e290482340c5818a0ce428184cb0a7e3fbc22a85310c561634398905e818b0ce4099905f022a563482e87c10b4e371480b80c528223c5a062c0590b5a0424a018fef02660314954857d0c3e12cc4eb892f01e904ce28182bf0c560aec2e085bf079904562de85ad0212036436180f48213492419c40f5a4923eda06cc43928a6067c00d80bb02820f6c6aa40c5a492417a035c03900d6056c8e4927d0aa6119c18c8837007a0a0414884810296036404f80092bba1ce2035c7b30f7e4c4407a833880d301a4047806b018a38bc1e794112b0a398c72c8e65039e399a062c06b00d2023c1e788f880d710ac034c43500d6398c73385350cfe01a431587fd1cca15f40cc8e61022a030472f8e2f0d6603140838e590f62085c08441158a6e00ec64b4069886a399c33f806b1cc6189428181151cbe47b473088af090a01a464482bb04a90456733867f1cc6189426586b303b211f402687b101f746a4063c661198501ae73384350a0609cc31682671cc901a6732858d0087187c46e400d808606ac006862702660454a1b80fb2575003600680430356)) (q (ReplayFast.packedGroup 6 0x106405f40b197ba556c389409d808601a402380c1013a005c31590c5001e019c0588e3f1d5e3a9c8d5852d091e023c242867f10d208d2058c069013a005c021862b0ffa43140078047016246ac0478869017a3aa42be85350cfe031e62c844d192d02f6034809d002e43140338047008618ac3fe848f017618742be84850446311a058c0c11c7639042968198813b010c30e8069008e030405e90c50176003c0288067013a16bc0588e3b07023902058c09d008618ac02380690126075c281853d0ffa03fc8d5808f10d202c46758ea90afa26c433f83ff2a0a32fa058c0b10dc214a433f8ca08163031c25a8e66813b14f4021862b008e030471f8eaf1d4e05bc0478869091e11da021c069008e030428180431c763aa48d5808f00ee3a9c2c686250cfe15f465b9101219e43040d68c1316fe32941068e7e808701a42819437008e001406096c9115e01dc2c68043219e2364aad86892b2606b443482e1062a003c26782770545010e02185fd1d5d01de22a81850a06024c15d9215060e02ec00782ad266243fc8d4400180ee0004129406985f2011c1aa8069082a1acc31280c1006616d419990ee80d30be4023835500d210d425a8529013a550c239815b0b5e111c126409d886a0d540608033002e251c9a0406980d209d40474069818200cc00280aa808f02740608033000a02c404e80690022011c17c853508e6001433f80f1082a14dc01d8983052103c629a80c1006600140a9810707d2132c30f82850d66059433f81ad01fa00041e540c7a54e3aba05cc6a306d10276015806981360304019809d0022011c31580b90a6a0e6403486250cfe031c1178414818f1acc07892ce817317042df843d018200cc04e862b000a02e405884150d660b8c2058005009a1ec491a91a90c4a19fc06381d88173030401980050bc202c204ec09d05f102c6055808e813b18ac06082bb0172485418380bb001e390467c84550a1e4cc48d581ab21fe082c047409b8a06008e31582bb0176115428780228057001404980450056026c07b8011008e051c2da80c10162023c23591ab1c7e040c221823b275a027414184ad1c5e38d40da96e281f7076465c8659196d02c60088047028e14cc35980050c4a19fc0ec87b1009a02c407d40f7828e026c0dd93bd0022140c0608eaf1c8233e467d826d050a0cac2c6857d020e187c6828e8516120a9440c919b0175026e28180051d5a0014755858d147500ae0028093008a1ff404d844d00565624755402b8c3a051c060802b1c7e03dc757402b818200ac720857d0cfe1acc080cc592ab6316a015c61d002209b414280f70afa041c840890f1d0a00ac147891118b503de008826d02c5026e008804704fe01a40028093008a051c06080f71c7a38fc72085b5013503de0028093008a051c008804704fe01a425987fd01ee3ab475582650cfe15f40de8c970f62023a07bc011008e00140498045028e09fc03481490c3a4ef42da8285041e07340b3916d0a3a06240808eaf0d66070c40690ee8137110c0e14045a3da14dc3158290804701140d5400d857602ec315809300220f940998618800b03dc149800d002e00141f480231cfa030471980f704f2428414b809b0a4204b473f81bb1d0a1bfc35b930500d21664ad6412d800a0fa407b809b04e63a0c2db80231cfa03047198279088e438c03b40f781ee00141f4862d0a0609cc741944f025a17d42f786111d0a556c6b6412d81ee00141f482731d0618b474290c1055d03de006802301ee14fc85040f78c5a03dc049827308a6140c2b695b9277a1c44215858d030a0bdc94d856924e20bf41958cfb1ada33da07bc00d002e1054171840b038218b49b98937011d008e0068017000a008c149809b07d2337466d8e8504e6428429a84a30a6e39fc22386e102b2582c3fd960c804703dc3168005004633742a640238c5a0dac01196c881ef18b400280f7007a103c73c827321423a3c29b8dcd12e6018207bc62d000a03dc7428cfb08e252ca07bc62d000a030407b8273214214dc6e6812d1c665bfc2518e7f0dc2188c5f9412da14218b4a59810b85ee13a494d40f7801a005c31680050382102c1f48151050211c429a808f0e2203dc33f8221110a2b4207bc7110e2d026e0028293052e39e2011c62d08e21a14670400d801a52ca002c09b0182001471a80230182390401982731c7e188c6658ccd0c5a140c9de81bb0656163433f81a50afa433c65b402381820014720803304e638fc31180f71c72026c71a82071c7612bc37085250c5a0a5c281944f0b6e0a949028817102a01443e19228800b026c011840f000a0a5c31685f705f2188c103867f122609f446c8bf0804709f40858503000a18b40dd801101ee04b41368047006e027c3a087430f0605e414b86ff049e4c140114179840e2bc4a27410b81ee428429f862d2142148407b8005025a00dc00681f5011e514c352959d28b1001604d82070216005c008800d011e001413981f3214100162078473052e389c002819c821700dc07b809b0216103c20a82f908e60a5c71386a70d7614cc0a9917b2b5a0d541e1806882170724316803701ee026c103809304e642840a38cf319ee3a3c2818153052e513c13e82a51072027c04787410f0614fc92d91910c0503de08582730136428431685371b9a05e407b803d00c2) (q (ReplayFast.packedGroup 6 0x54c04f8741135a1cfc85784a100c60db2096c2e907c20a6c00340f9a982000204ac4ad095e12cc1c3809508490156060805481c3038423440e388ca1acc1ea40e18d660db202bc6fd222e585c3834055815600ca004c285006247148d2800900ae015412c944904e20f2424e40dd853e0ae41e3800706b903361e380f9071502b6620893504d502468cc8053029a0044212849b0932001a046c0532331021e0a28151089d01ee0a2846c80cb00fc121824700ca021c03d809100660334989407b864e0c7c18d8243268e00fc03d813f00ca472c1e3824710c211240a29341069a257c0439561064a0234a7e85870c92190c8b686eb0a3a147c226843b019a0dfa046c24304960c7c189822b0c562a7416d828f052e1d9c11e837e80f702342148243048e019401f808701ba0384071843d026a01eca7e858716f64284226973680f70234214824300ca00fc04380dd048e03840718135064a04b4430912d062640dc18d807b026611340a380410159051e21e8939212e17b433190f6826b090c18f83272272219443b84a082670244b0881c52272197c02d855510c901ee2c282430496091c23d8075089a13a421e82db05be278c03d88650bda1282096c24300ca472a046c0652002090c0464127826a0e32046c31f06260c6c193832506120232081c3c700220d3203dc32500f651aa07dc06b018200cc15a825f0c5a5cac1cf973d090a14a407d9377038e10fa035c0c1006601ac1ce40fb87220d741ea93110dc21f0407d87b524fa0ca2080c62d000200c4023926d011e0aac238832881f70a4c38883770eb103d602e801100d2011c000803101ea023c1b840f58002011c27d80110a6e12dc8ad80f501f603f6018808e81f71194ac6926d0f8203c4316953f08e20f1a07ac0f5030a011c137861f0b5e14dc25b915b000200c427d958d011e1f0413d80f081eb011c1378001006200448d583c707ea59e43a0873d0f062dd48d291c504a200242e289570716251414295bf0891023eac6926f057901a6047807700020304019804701ea01a417480fb06ba054c05f40fb8062232403085c50996027205fc0312b1a1cec3e0406981ea0004060803300ee023c8d5804700622324008806901e20aac05f83c70d524b9c03840f7850a0592034c04700020304019803100d103d6060803300ee09bc02340f185d2004419440bf80c200441ba409d82ea0ff414783031052200cb39407780ee023e25780011bb2011a03fc257242646941e3407780ee03040198047000201fc15984832b1a1f0431687b524760d3449b8001008e0304019807f29820d74ac687c11b8a18b417496d300c20a5c1fe891280ff0044ac687c11b8a1ed4a01923b0c5a0f1c11b825d055624da03bc001018200cc018804712660cec008846500d35004ac78738808f011c02ec0c10065011e0008031008e0e3402e839100d20cdc055836108f2494415e839f0e5e47440ae8dc502861fac22b4069808e0e34000805d072218b40888031056a0e742a6853508ae05441f6895280bb011c1c6973d008e0e3429e8011056a097c000833701560d8402c8bd9101211e441884612ab60cbc24f82250739011e0008047066e53041c8801124ba0e7a023c00100ba115c0ab80470c5a00c4008839f095e148c22092df11ca1f0202ec62d000200c414b805d06c24f7423587bd0e86500c1c8801107fa37b41cf8377073a433c03f8a1280bb0a5c3168001008e004409383fd1bda0e7c11f84af0a4622f49f3844125be16b40c487c1124a1f54a329656808f53041c84043833e23ca015c4af01e9005e3708aa4800b18cc5174001800a000423f80171d3e010c011802a80870014000847f002e3a7c0118eab1d5a0d7c75240238c5601dcb6440178002001400b8ea508fe140c0118005000200ac23f4017800a000414a8eab000a000423f82bb0176062490a80510c56115429088430c1500060348043008e000405f8146800303c404e8001002e01740478cf519e2128c073c28b006e094a047c0690086011c05f405d813a000400b80f100d2140c0608e3f1c6618ac15d8557289e09e40cd8e40802f01a428180c1028601746668ccb1c7e0aec90a80bb00ce023c00b8155029238d471791e307f20bfc115894101cd023e0349215001e006c15d80bb0a0618aca2780c11996333400289b105460ffc115946500250176034800503a6054c352805d001a33dc0774001813a01a400280f70002054c0ab86a500ba46ac006808f19ee1aa474740f781e202740348005018233346658e3f088218ac15d864101760a3c2da8e350f2657340cf805c800301a400280f700ba003400040f78086072402380010c56053a000c2850b6a03c404e8cf519e20002078c09d00d2010c0238ea7017f18ac006814e813b01a40218503008e17dc09a858d013a15f430f8ea90d6602fc754867f020102fe0028ea90d6614bc33f80bd089a03ea05ecc992ab6325a04ec043026a12bc2d780692c3a1fcc29182fb0c15010e04e80bd054a011c0608043107638ea021c069013a0aec02180bd059a0b1c0239557054a187414291ab011e1ec405f82990d4e1b0487740bf9076031205ec069013a010c16382bb018238fc75782850cfe28540218069013a0aec0239557058e0b3475780c11c7e0a1475385290cfe02c422690c12b26) (ReplayFast.packedGroup 6 0x116c2488009018200cc1a684850a564ddc0e38448806f0024060803322ee115429e81008043000c01b91ed001216e419192170abe520402091e1070e00843678a0b08f2013402482dd02be509c3fc8a7703060154042893480ab0ce424083d5237a00f2020c47922ee013417982ed063a0c3caf7948f024500de0018037286e0f1c29a836c806f002400185b90092112401b972b069900de0608033090a4ddca1b83c680070024031805d0b72000c175806500da1fe41b6867f006e01042f68a0b00aa1adc14b838a80ab327c4d483b2808309e400480c107860bac22484b3006613ec08180650d4e074201bc06300ba000c00480c100da0f0c008836d0cfe0bac22484b300aa000401984fb02062674032845b0b7250a484b86a70aa6282c26d86df0fda1ddc3f8871b07ce01041fa82e1006e0944537406d80c6017400182eb00ca002406080330b720d3404a80190fca01b4a1482450d4e42641c5406d80c6017400485b900060bac032834d012a00643f28441090a0304019827900da1f143fb860b0a0a062436f8215141617b435392b709b656b40a1956b089101b600485b900ca0d3404a80190e72030450880328033110424287bf0fa6163c3cf4003801255cc000801900060d2c96f87c10ee64c8403d830d04f20a5c185807c80070a9c00480c1006655cc00080310b72520400883c306e211b415e81450e5e3714b0a82790436000a00cd573001216e4a40818500f20f0c00c807f08060a5ca14806d212d01fe00480c100220f0c2dc9481030e01f41018413032d01f600485b900f901e600485b900f60a5c03c807d80fa465203cc00900f60a5c2dc8095030a55cc0008059018200cc50580790bd61b7c25587f903f6008403f88990826222203fc0090182061c85081ed0a4224d40c6833880f700242dc942901a2425a036c0090abe48d40008059018200cc018801104064454086913b0f590176031805d001201b416c82a7071a049c9368937061901b600485c52ae601da02ec063001217141b082eb0afa01dc02e836d0cfe188c4818cb680cb148c298810280c718b4004405d80ca163202ac45b0012030401986270b7252041e3853128061cf439f8b750f6e42bc03f83f5251e498c14986a7047256b42244047854e002431385b929020304019928f24c60a4c2a9823900f62a6200cd083001100564c483aa8013005402e800922ee00040188019008e023c0318055002a00248bb8019008e03d4000835d026e0f52031c015001214f45ec84ad002a00248bb8019008e015402fd2a90001015600a800922ee017400c8047000200c424a849324da023c19684650a7a20c200cc05d002a00248bb8001003201542328c8701e60cea02ad5430011006600a800904ea45dc000801900be015496f84410f82018c29e845917b1018e004801504ea006402f805522ee000403885b501d1017e00a80f300110156aa1835c8033017400a800922ee00040188479190e0af43978dc50132050c0a291d10849002600480190696121400a8055000204fcabd87a30852430409083aa80ab002400c834b00ba11bc02a837125be1f04403877307560a142da80830c4a175c186809d0961015600480190696321c02e4019801211bc02e801106e2006499f80008033002400a806d08525614093401580aa005400482eb08d20f1c08180190002550c1b0813706d900660bb853d002200fc242802506da0464974401580aa00241758469002a14dc00c838b02ba11ec340836d0a6a19fc4c1804480330304019828d0a6e47b401d836d0a6a19fc1f68bdd05a630d200ac0c10066072400c838b02a20334234800905d600541b081070ba20fd200cc0c1006611a400482eb0306072400c84490e1606fc0a289ca803300540b8836104de0fd2004c05d00be006400080090022018c2da83bf0d660422031c05f0b6a017c00c800100d218ac0318009002207242659249021203c410b81d880c7006400080310012017c8d581c90996040c2578523021e0e2c04e83f501c20efa00cc00900be00642da81c92356040c2208523095e4f1c21987e50fee0b9c305865307150066004803f0022132c21481a320020654b2e80190c7a259a02fc0090022036c026805f085204fc3d19575023655ec04583370f62028202fc00900220cec29184af01b60004034862b060a016496f88bd031a1f142d686df0fc6282c92a88248013017c23280f900be002402684290f4655d419b808b0afa0c1486091cc80bf002402684cb00c610a409f87a32aea017c23e808b01560e442be861f1296315c1ea80e32182087433f80ae8157002403187a3009a10a4aba808b0aa604fc23e847508ce017c036818502a60f740ca965d0c7a02ac1cc80df0422041c18c40df894610fc01b828b106902ae036848910ba089c188868320c602ac251839f1aba039a055d303020e12a2031c0012982018c194828b05520002031c0690c560024265821701f207641ea400981b6018c05583c708be0a7406f800100d2500c2fb87410e7a16d43c18b750011037e06d845b04c614c42488133243e045c08f813503fe080419580df051e0fccb3e82d7147e256a06fc5310996037a09ac04b0e525994224875f071504ce13184cb003a599406fc38b0d7a0db4312867f0c721b6406f4063a3560f1c1fa80370516)))) (q (q (ReplayFast.packedGroup 6 0x10e00185030b1a007c0108015003a02d400080430a7e0124088853500ae018e0018535016a000408885030b1a19fc02a94c10afa030478a4057a0a219fc2be8055a4ce2a9a021c003008e0054010861d003a05840cf80bb054a010c8278f0b20a20a14acd40438006011c0cf80bb058e514c00d83ff002a007c01080370dde0074021844d00aa015c0f891f102721b64030835b185e2efc1b78c1c80af000c01b819f28a6006c0238055098e113405d82c70596140c2c6802116da0d0c0f5813b10e656a42f2942a8087000c0cf804303ee1b645b681a6809314fc7f18feb1fda1acc297867f0afa02f200fc003002a0314010804701fe0074281858d115e012400f8057039203040314057800622bc00180c500ae05840cf8f1b01760a9441d4057818a121429f8fe90a46219a00fc003008e03fc0108015018a012400e80b5000201a402b8fe9003e3fca02bc003008e03fc0108015016a015c0004069990e0312024c003016a000482c8e2b25be1f0407780c11b8a3fd4a018f1c8043000c00a8503016a00043ed80c100924fc401080c500d23c746438ff480d3000c00a80c5016a22bc13a842b261d018e77284850afa4c3422690188043011c031802080cb1b8424282412e51018e8a3844d124500be4b6857d005e3bb201ac05900e500be0d680c68043000c02380c10fb600dc00a86ef003a02d40008021295200bc01a80631e26066478c4063800602d4000806320b6321c7f84063800602d40008063011e3faa031d4a90561008600180630a5201242d680c10fb61874027801d016a00040328031235601a4010811106ca4c5c1729023201225044ab40698a520cd2032c0030a5201242d680c10fb600740cc8003016a00040108f070222155485c87bb0f7226b43f185d30dca1a9cb354063800601242d680c10fb60054027801d00c63c5400180490b5a03043ed8015009e007405a800100c644c47814063800602d4000861d006246ac7ed81110a6a0d94172931700c225044ab900480bb3b7c8d58fda802f000c05a800100ba00d403180170ee2008200bc111190e005c78c40639fd6416c08889c9057a270c39685f929bd01767ee9043190e3c12010c0211dc5013e0018067035e02da023c1d3000602d402380b70036003c22a804f00ba1b74b6484eb235101760018455002a14fc3f08003008e02dc22a804f001e00dc00a853f03ea46a400e801b00aa131ca4c9593016a000443983fd015a015e02080ee80ab00240a086a31aa9013e001801d008e02dc00d804f08aa0054024853f0fc2000c00a8047016e115400e801b009e012429f80550c7a03ba02ac003003a011c05b801b009e06ac01b8873002a1154024853f01de0274318856e809f002421c854902821a8c2e140478006067c00a80b5029e09d4b64403f8c4618947f8401d800602d431690a1079e005400e819f007e14fc1628d2308265b2201fc003003a067c00a90a1128a14fa01cc0551b49005e2428016803b000c00a8037079e42843168273016a000405b801b001e0074027813b028210ac0c28003098e12f421c82330a7e07b40d891a9271e44440568040803b000c14b80b700ce00dc850862d0a06007401f803910322d94023853e807f000c31680b529f25b240898d228073000c3168297214200e42f885bd01b214fa01cc0030c5a02dc85080b5052e006c281805705c2519401c401d800600dc31680b7052e006c1398503017602d40008317007e1b44020801d04d20b8402bc39b0759007600486750c76075c00e800f008e0e0c164822d045101566ca8cbb1b41011e00180d9124a07d2020c0c51c5624cc705403f8c5a0a5cad396e2807347c429f403780060adc0d980ba806700c40bd40298052045480d40298aaa155c80540258006028c3d480a680433f7c8d58ff0802b000c0da80150986006c0dd935f028205a437f40199de636ec78e4015aa82000a005c0030502002a004c0930007002431680210022000c2048009018200cc00a9545233209e40ab8019000201a4b13824500c1006606080330042000c00a80912a8a004400c8409034209f409640158042004400c834b004a00541c6402580420044001840900de0022010c00300320304019802506e200840238029099a0c32014c01906e2000c2048009018200cc2178145052e11b41e18244804b000c00c84090012030401985c526e655148cc80dd012210bc1e184c300ee15ec13e8328804300640608033071a03f4093401980c6006400490830042000c07d806b0afa188c0958c56803300dc29e806323da000c204842b0082235400c80390052015401080090cfe009427694290bea062c07d4025807e47b401289d88073033c004401980c6000c0208009018200cc00c81830da25c9c410401984f200dc29e806323da000c204842b008223542908009018200cc01c8029013e1ce400c883900ae0a4c2134057805209e40018009018200cc41c945d05260ba200cc7bf00c60024001835d00e24c4425a910901f616b400c4029818200cc043802906e90106020800308ce030410c8032808300dc00484e908f6000c0318409085650a42fa82c103d100de0018063004247b4004961100ae01aa010c00308120084481842a8043018c2294003801218b400194370006008401b8009078e5cac0018021006e) (q (ReplayFast.packedGroup 6 0x7400c8f19016a000400f8f051bc64f7200fc0030032007400a80b5003e3b8400881fc803f000c00e8019016a000478c857d0a0616340888531039e085c3408f1b1ada19fc62c844d00a900660048003002a02d4000862d003e00440dd972b0ada1bac00c8d291da63b8c7878f1d06c612cc9e28f0706461ec401281870dae15dc10f81251619006600183cf0c5a140c05a842b0b1a1ec46b68018804b000c0048503030a4ef40dd832b002a02e42b6862d052e0bfc1fc9191077206ac1f785bb1015006600180b5079e10ac0c2801f002218b40008d2d1dca24dc0888018803f000c1e790a10c5a02d4000801f0a7a10ac08580251e2a3bb40b68ede804b000c00a90a1003e14f4290807d0332022a00fc00300120f3c85085210c5a140c00a80b5000210ac00f81851e2a34a476980871e1e06a402c84b301324a4c0c4818d1e3a0ffc19187b128de1bcc61f401f8006005405a8001003e3c2c76684b505e23c4200fc003002a02d400086c312663b3a00ec003003a02d4008800d003e140c2c680c101321bbc01281d3013a4a4c1ff802f0a7a0054000807b0006007400f80250b6a02d4008800d0a06163406080990dde074c04e929307fe00bc29e8001006e492478740378006009405a8084805f11542e280010cfe012478a8037005e15f41048eed0e0a06b461e4049800622bc2948a67090a30c416786f92ab62992012c003003a030400685030b1a00444578f1d14ae3c5a00fc01d012a007c012805d03c201dc228401f8006007c00e800d0b6a0a9400880b50002015c02490b90f761ecc40d805f2d823c5200fc003003a026404a85c5001a074c0088503016a0004862801b001e019c050808300fe0b4485f809d003e4a4c06580790512004c0e54083800602ec00e8099001a074c0088503016a0ffc0ef9293004a027203fc2d704f2030400fc003014200742e2800d016a000405381f9028601fc8ab81cb0092000c05a8001003a0254006801100ae187435a801f010616bcafe805f100901fe00180b50002007404a800d0022015c30e807f01461acc00f85550f39029e00180b50002007404a800d0022015c29e807f01461acc00f96750105028e00e800d0022018a050c0030176431400e80110132003404a86ef03a6140c05a800103ca07740f18025013a4a4c1a895bb230a292c03f86970a521bdc00f409d83b634a204cc93b0005025622980779136000a01ac63b0c7a18fc2648076801b0034001401f9e06063c78a401d8006140c01a801d012616340c9801e8127026c001401f8006024c01a80c10b8a005405a80011da63b8c78784b306c604449e28f071e3a01640ec8225042e3bc200ec0030126007401a80c1002a02d40008f0b1d9e12cc00f92a91e2901ce001801500e5024e00180c1003a00d48f680b5018a114c2e285030cfe008478a861f006e10ac2c68eed0afa06b465b401d802a030401a84fb003e007403e40918b5e02d4074800081173b8c2958086803f007c001401d801213ec01a80c1003a11540eb8521010e1b843d88758810f000c00a80b500023b4ca508ee2803b000c01a801c8107000c00a80b500023b4c25a90b90882232a01ac003010618ac01a80c1002a02d400080851da6303c7714085826e0002041c0350c56030400a807d9daa3c747ff8ee4806b000c06080350c563c542d780c51dbe18742e28015016a00043fe80371dda44c42be94db1e060a940d680bb1ab219fc0888aaa80bf000c00a80b50002442409b8ed2806b002401a85370c561714148404f9136531201ac003001201f40dd93bd0c5603fc30e80c10a06005405a800100fe017c76e8f0f1a3216bc2d391310656536c7758f01054a032c02781ad05ae19fc29a828f22260c0405c8ef7030e00d4057405f8006030403f86b300fa06ec9de862b01fe187400a80b50002017c6838ed30b4e56342be85af1d8e1f0491280cb100e0a94027950b2d05017e00486b30002017c77192cf0a6601643f487b70fb242e4783867f02221b943d880af044a119c1d385e516d23bc202fc4b300bd01fe001862b002a02d40008ed51e3a4b9c788407d800618ac0608015016a00042da807d00fe3b544be8f1c80ff000c22080c1002a02d400081371da63b8c0e18f0e80fb000c3158015016a000403dcecf1e2a4b9c78540799dda3bc409b8ef2800b002400183a709ce1b5400281aa80ef170c0d54073a18a0b7c05d8067114901be18a935880db0024378869b0c9d01ae10981d480c7000c05a800100c601ac8d591311e1d015e78180571e1101ae81d8137207d01260248f08809f0b4c0274069a03a46ac77b4063a08246ac788405d800602dc05d800f058e42fa02bc1371e0d013e0018503059a0cfc8dd90c4808f000c05a8001018a12bc02391ab009344c478e4047a5524132021d58d20b500de4b68f14806b0dcc1c4838f06fa3032011c05d1fd5007605a96c8802b000c00a801d057602ec0cf8021800618ac00fc0b50046053a00ec021008e00dc00a86ef003a007c02186310c761b4c0278049000622bc05a8001006a015a024c0030a7e140c2c6804900c637e2027c003033e02ec16686750541010e001804f0a06011c07f803706560054457801f00421bbc00e80b50002010c01a80ef00af01947f8925d1fcd00d60018529016a0004088867f0069) (ReplayFast.packedGroup 6 0xb2c208402d80062dac91584c90355004e0048003000e004400b8503002a074c014809920d2217c05c929307fe0c543d8804d001a075c0028019012e004c01686d9050a0a8c14c8715007a05cc0bf89cf05ae0b8407280b3083611340fb40298006001c00b800d0022005401a40238dc2019444140178006005c003853d001a02640e980110a06001405a800117b205dca2d84ad2526242c70a40178006001c29e8005016a000449692a8800f000c0048029002a008c03880170a06001c2c68005006e06ec02280b9005e1ec401d8003016a0004954857d0cfe04a4613403b8006006400280b5017e000201bc0050052008c00b80070006005401b868910d20c5400784ce806f000c00c85af007600dc00a80710a06163405a800101d2031433f85a70afa0a147e2828f17d500ee001801500e202d400080190062052c3f587410e7226b43df940d25be031201bc003002a01c405a800101d20182017c003002a01c405a800125ce3fa2014c0030012008c003801500e2006400280b5000200c42da80e91fda01147fa8fe7007e014c07b4023800a000c05a8001267e0062010c003016a0004a608018802f000c00c8005002a02d400080170042016c014802329823f82014c003002a006402d80b5000200c49b08fd88047000c00c80b5000200c48f98003016a000400c80310e721cf439f87bf16ea42bc0119661274a10b41c24023803200540c04021a356006200bc005003246ac0018019002a02d4000801700e2008c0db4017800600240028017031202ec15d804500523f6c0108fde8053000c00c80b5000200c40a293608047013c00140178006001405a80171b1a000c00c80b5000200c404b80c52d72008a00bc021002e148429580751fbd00860488002803b00640a280b5000200c425a91a3032204ba005c003016a00040548018800b0014003c0930039001600185030016001405a8001000e0044821905b0b1a010c06287c70afa188c33f87270b52095c80981ad14e9001e0018007016a000400c803100421ce439e87bf16ea00a40a2802f014a37748e240218006001c05a8001003200c40109525005100be0018009001602d4000802f008a010a014c003016a0004ac68ff08043000c281800b000a005405a80010f8e1f2439387370042074c7f88feb1fba36649de81bb065616347f9857d0c4619fc8fa85a90aa6192c17e81ad16be4a546134021800602d4000801900620af2005c4fb0016007600680208017000c00384b5003202d4000800b1c3a387c96f8485190e140c3e087c51fe245c43f18099252641841ff852907a64f9c086818903e205d40bb80c30be64152005c003016a000496f87c1000e12d496e40078006006400a80b50002140c00388af1f66321c0388099001a1bbc7dc858d1f76019465d40078006005405a8001003200c4008809b00e2023c7dc4005800600540e98007000a140c005801d1afe3eb47dc8fbb00523ecc9de93d08053000c0048019002a02d400084fb0a521b842428c87115e075c63e853d00e100760018503000a001c0e9801d277a06ec195863f0cee0414700401d8006074c002800b016a000400e8e0f1c3e12d41788e24803b000c28181d3000a00a415b832b00ce02dc0c495eb252622bc0058409016a1a24215801c8053000c45781d3000a002c2818409002a02d486280bb031226c46ac86892b7600765498521002e00747f54017800602d4a4e80008017000c28182bb001a18ac05d830726d60082002c003000e006400a80b50002002c0028fe51f5a4d14088873d16ea1772002c009000600a4005800506220c542048019012e00548f6845500de133c13581310176006c00782bb002e0d441a480ad09da13a4a2540298006002c0028019002a02d4000802923da11547f98fbb20ba14840888cc08053001c82b400b800600141888313062e001c0e9840900320054a1b800b1f5900160038029000a415c015c53d005500160148011000e00142908529209e00ae0bb945a800b000c33f8019005218ac18880110dde00ac189831703a6102400a800500170d1406183eb0015001600180090c560c4400886ef07fe006400a853d230a56ec86282c7017202c412a884501861c440a582f5000a1602015c0110c56001c00a8fad1f723eec7d9853d170d00a6001861d016a000400a802900e23eec08885350cfe134c1a895008053006404b801500520de400580c28053000c00c80b50002001c20480291fca41c47e3826112ad00a600180b50002102400c8145268a044454c873d0aa62dd417e92ff0052014429a80b7031201aa003c015003202340018007006e0fdc1ff8019029a00440e9802b0a06383c94940078022006400a8d7d1af6001c7d94037800600640a684b30022132c0e98409016a000401880990a0600ac70793dd08d6516426e929320d21ecc3928521068a41dc0fb80c303120dec91b402b800602d40008019006200aa00ec003002a02d40008fb300865aec00e402fab1a415200fc0192356411200ed34500330304001801f00320aec05d8189242a0144139800d0c560c1c00e8503002a3b4468f8ee126d61bb4789401f8006006415d80bb001a0054049806e8033030400e8019003e3c6c33f802f002214dc01d95031dc100be001801d0032005405a81fc803f007400c8f0d0006))) (q (ReplayFast.packedGroup 5 0x5e004800d000e001431690a1002a0c4405c8017001e0a5c0d283f906820edc1dc84ed0a7d005e0018015001a01bc05d82a5000e01c405a800111e20062009c003003202d40008031002a001c00688c300e1003e001801500e2001413980b5000201847ea84b50779003600181d30016001404c8503214200341ff83fd03de07b40f39293016e18c400d800f260d0036004800303a6002c002827303ae18b4a1b80990a0602d4000800d04d21a2494982e10c6218ec020829702d50036001800b0a06001405a83cf08560c5c00694650682074c00280130b7616f491a80168027000c002862d286e00540d592bb0026005e00180052142013407580ed03c254b2009c003001200140d5862d079e005c850400d8006002418b81d3016a00141e7842b0c5a50dc8508015001a06ac11992bb0026005e270886b2469004e00180050c5a0b7c15281a505c2140c139858d016a0f3c21588af013246542f580ad018a00f40098003000a09cc05a8001003200c400a89068027001431684f8801b000c002862d05c2074c05a83cf085616ec2de85e31015002e0018009000a18b41e790a1016a10ac94d82f702160e9c938800900060014850862d0216005414995b9017214fc1fe8080800f000c002862d079e428405a81c9000e002c215810b0a7d002e0048003000a18b40038293016a00040e483cf21421484b95856d277a10ac0c2929b0ad224dc17b95b528164574938812303121afc27a8303004e0944a3e8143204d001e001800b016a000400c800504e600c4003972b0042023c80740078006002c05a8001003200141398031001a001c0479014801b000c00c8015016a00046438f8e8017000c00283cf016a10ac001801904fa02d40008257001646943f3872e8017000c05a8001003200141398031012e0054005808f06c5001e00e8002800b0014003800d0026005c00181d30a0602640088019235600a408e9292802f000c00381d30a0602640028011001a00648d5801300524a4c05a80010062025c00a801700560d140dc8089013e1cfc00f90af0046018c2f980468053000c00a80b50002379c6f8897d1ae5008e00c8097027a01a200fc003016a000400c8031003e20bc81d40178026001400c8007235600340118301002d008e00480030022075c04c81d30a0602d4b6492930c3a19ec6f38df1004637d200bc04b07fe09841a990c10232034c4cd40138006001c04c81d30a061ec4014929320d20c541ff8013019658c2009c00300120054003809903a60044014850320d202e494983ff0f62005c00681d70026006c06490c5005a465423e80d701aa08741a983bb0586) (q (ReplayFast.packedGroup 3 0x14b95800704e600047f38fe90a0618b41e780b504ce10aa000c00b000600540038009002201c4259801900a6001485085210c5a0f3c05a8001006210ac17782f68017000c00a80070012004403884b30032014c00290a10a4202d4000803128b2002c0018015000e002400880710966006402980052142148413980b500023fd47e48fdf1b4209f401280330d6e3f52005c003002a001c004801100e212cc05a8dd9000100260018017000e0034004800f00160014281862d016a004c152826900e500260068005214214fc0018009000a0034281862d2b2a05f413982972b7201b400381d3079e02d42158039258d) (ReplayFast.packedGroup 0 0x180090022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38023 : (runProg 6 (evenMask 217) (s38023,get4 s38023 0) p38023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h52 h72 h74 h85 h88 h99 h102 h103 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s38023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R Z7521 u128 128),(R u1 Z3 1)⟩,⟨(R u65 Z866 65),(R (R Z4795 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1655 u128 128),Z5540,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2827,Z6664,Z2827,Z2827⟩⟩,⟨⟨Z182,Z4088,Z182,Z182⟩,⟨(R u21 Z1103 21),(R (R Z4902 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2170,Z5825,Z2170,Z2170⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),Z6803,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u91 Z550 91),Z4416,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u74 Z1347 74),Z5178,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2392,Z6031,Z2392,Z2392⟩,⟨Z3272,Z6995,Z3272,Z3272⟩⟩,⟨⟨(R u74 Z715 74),Z4660,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1512,Z5409,Z1512,Z1512⟩,⟨(R u35 Z2606 35),Z6285,(R u35 Z2606 35),(R u35 Z2606 35)⟩,⟨Z3522,Z7302,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,Z7694,(R u65 Z28 65)⟩,⟨Z922,(R (R Z4833 u8 8) u72 72),Z922,Z922⟩,⟨(R Z1763 u102 102),Z5688,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2861,(R Z6706 u128 128),Z2861,Z2861⟩⟩,⟨⟨(R Z294 u72 72),Z4178,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1141,Z5029,Z1141,Z1141⟩,⟨(R u44 Z2239 44),Z5851,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3149 121),Z6872,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z608,Z4502,Z608,Z608⟩,⟨(R u91 Z1388 91),Z5215,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,Z6092,Z2435,Z2435⟩,⟨Z3319,Z7054,Z3319,Z3319⟩⟩,⟨⟨Z753,Z4712,Z753,Z753⟩,⟨Z1534,Z5445,Z1534,Z1534⟩,⟨(R u52 Z2662 52),Z6344,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3596,Z7356,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3887,(R Z7758 u128 128),(R u65 Z64 65)⟩,⟨(R u91 Z970 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5748,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u121 Z2938 121),(R Z6730 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4276 u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1200 u85 85),Z5081,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2316 101),Z5868,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3181,Z6899,Z3181,Z3181⟩⟩,⟨⟨Z670,Z4550,Z670,Z670⟩,⟨(R u91 Z1422 91),Z5321,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2488,Z6126,Z2488,Z2488⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩,⟨⟨Z773,(R (R Z4745 u8 8) u72 72),Z773,Z773⟩,⟨Z1552,(R Z5472 u36 36),Z1552,Z1552⟩,⟨(R u101 Z2740 101),Z6496,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3644,Z7401,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4022 u8 8) u72 72),(R Z7852 u128 128),(R u65 Z115 65)⟩,⟨(R u88 Z1026 88),(R (R Z4885 u8 8) u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u121 Z2102 121),Z5789,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2977 121),Z6774,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4338,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5136,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2356,Z5988,Z2356,Z2356⟩,⟨Z3219,Z6943,Z3219,Z3219⟩⟩,⟨⟨Z699,Z4604,Z699,Z699⟩,⟨(R Z1494 u85 85),(R Z5373 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2574,Z6164,Z2574,Z2574⟩,⟨Z3451,Z7135,Z3451,Z3451⟩⟩,⟨⟨Z807,(R (R Z4764 u8 8) u72 72),Z807,Z807⟩,⟨(R u91 Z1596 91),Z5493,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2784,Z6546,Z2784,Z2784⟩,⟨Z3727,(R Z7452 u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3813,Z7529,(R u1 Z10 1)⟩,⟨Z894,(R (R (R Z4803 u8 8) u36 36) u72 72),Z894,Z894⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨Z2834,(R Z6670 u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z189 u72 72),Z4104,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1113,Z4949,Z1113,Z1113⟩,⟨(R (R Z2217 u99 99) u108 108),Z5832,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),Z6833,(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u91 Z558 91),Z4452,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u74 Z1353 74),Z5183,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2406,Z6042,Z2406,Z2406⟩,⟨Z3276,(R Z7000 u128 128),Z3276,Z3276⟩⟩,⟨⟨Z724,Z4670,Z724,Z724⟩,⟨Z1516,Z5414,Z1516,Z1516⟩,⟨(R Z2642 u116 116),Z6308,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3539,Z7309,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7720,(R u65 Z32 65)⟩,⟨Z930,(R (R Z4846 u8 8) u72 72),Z930,Z930⟩,⟨(R u104 Z1857 104),Z5700,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u88 Z2889 88),(R Z6710 u128 128),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z300,Z4206,Z300,Z300⟩,⟨(R u21 Z1161 21),Z5039,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5855,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3160,(R Z6877 u128 128),Z3160,Z3160⟩⟩,⟨⟨Z628,(R Z4516 u36 36),Z628,Z628⟩,⟨(R u91 Z1392 91),Z5251,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2441 44),Z6096,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3327,Z7063,Z3327,Z3327⟩⟩,⟨⟨Z758,Z4722,Z758,Z758⟩,⟨Z1539,Z5457,Z1539,Z1539⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6364,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3613,(R Z7361 u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3978 u8 8) u72 72),Z7766,(R u65 Z68 65)⟩,⟨(R u91 Z979 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),(R Z5765 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2942 121),Z6737,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4292,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u88 Z1232 88),Z5085,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2325,Z5946,Z2325,Z2325⟩,⟨Z3194,Z6921,Z3194,Z3194⟩⟩,⟨⟨Z675,(R Z4568 u36 36),Z675,Z675⟩,⟨(R u91 Z1426 91),Z5326,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2519 121),Z6131,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3385,Z7092,Z3385,Z3385⟩⟩,⟨⟨Z777,(R (R Z4750 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1564 27),Z5479,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2762,Z6516,Z2762,Z2762⟩,⟨Z3651,Z7409,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4030 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1039 u116 116),(R (R Z4889 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u44 Z2118 44),Z5799,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2981 121),Z6779,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4352,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5149 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2367,Z6010,Z2367,Z2367⟩,⟨(R Z3258 u128 128),Z6949,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u74 Z703 74),Z4614,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1499 u85 85),(R Z5379 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2586,Z6235,Z2586,Z2586⟩,⟨Z3465,Z7161,Z3465,Z3465⟩⟩,⟨⟨Z815,(R (R (R Z4774 u8 8) u36 36) u72 72),Z815,Z815⟩,⟨Z1609,Z5499,Z1609,Z1609⟩,⟨Z2794,Z6558,Z2794,Z2794⟩,⟨Z3745,(R Z7478 u128 128),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R Z7556 u128 128),(R u65 Z20 65)⟩,⟨Z904,(R (R Z4808 u8 8) u72 72),Z904,Z904⟩,⟨(R (R Z1737 u33 33) u38 38),Z5606,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2845,Z6681,Z2845,Z2845⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4126,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u88 Z1133 88),Z4964,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z2224 44),Z5840,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z3118 57),(R Z6838 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4468,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1379 91),Z5189,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2414,Z6060,Z2414,Z2414⟩,⟨Z3281,(R Z7026 u128 128),Z3281,Z3281⟩⟩,⟨⟨Z728,Z4684,Z728,Z728⟩,⟨Z1520,Z5420,Z1520,Z1520⟩,⟨(R u52 Z2648 52),Z6328,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3574,Z7317,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,Z7725,(R u1 Z36 1)⟩,⟨Z934,(R (R Z4854 u8 8) u72 72),Z934,Z934⟩,⟨(R u37 Z1885 37),Z5725,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2930 121),Z6716,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4234,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1173 u24 24),Z5065,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z2284 37),Z5859,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3171,Z6885,Z3171,Z3171⟩⟩,⟨⟨(R Z642 u5 5),Z4532,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1396 27),Z5288,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2448 44),Z6107,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3353,Z7068,Z3353,Z3353⟩⟩,⟨⟨Z763,Z4730,Z763,Z763⟩,⟨Z1544,Z5463,Z1544,Z1544⟩,⟨(R u37 Z2706 37),Z6384,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3620,(R Z7387 u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3992 u8 8) u72 72),Z7835,Z88⟩,⟨Z989,(R (R Z4871 u8 8) u72 72),Z989,Z989⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R Z5774 u36 36),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2947 57),Z6745,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z489 74),Z4304,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u88 Z1240 88),Z5099,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2342,Z5960,Z2342,Z2342⟩,⟨Z3204,Z6929,Z3204,Z3204⟩⟩,⟨⟨Z685,(R Z4578 u36 36),Z685,Z685⟩,⟨(R u91 Z1430 91),Z5341,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2532 121),Z6150,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3403,Z7122,Z3403,Z3403⟩⟩,⟨⟨Z789,(R (R Z4754 u8 8) u72 72),Z789,Z789⟩,⟨(R u27 Z1572 27),Z5483,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2771,Z6524,Z2771,Z2771⟩,⟨Z3666,Z7439,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4038 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4893 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2148,Z5805,Z2148,Z2148⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6788,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4362,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5162,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2376 u102 102),Z6021,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3263,Z6957,Z3263,Z3263⟩⟩,⟨⟨Z707,Z4632,Z707,Z707⟩,⟨Z1503,Z5392,Z1503,Z1503⟩,⟨(R Z2590 u116 116),Z6254,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3472,(R Z7166 u128 128),Z3472,Z3472⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4781 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1629,Z5503,Z1629,Z1629⟩,⟨(R Z2803 u102 102),Z6564,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3750,Z7486,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7564,(R u65 Z24 65)⟩,⟨Z911,(R (R Z4812 u8 8) u72 72),Z911,Z911⟩,⟨(R Z1759 u102 102),(R Z5664 u36 36),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2856 u103 103),(R Z6688 u128 128),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4150 u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1137 88),(R Z5018 u36 36),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z2230 44),Z5845,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3138 121),Z6846,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z596,Z4488,Z596,Z596⟩,⟨(R u91 Z1383 91),Z5193,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2430 u103 103),Z6080,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3285,Z7034,Z3285,Z3285⟩⟩,⟨⟨Z744,Z4700,Z744,Z744⟩,⟨Z1527,Z5431,Z1527,Z1527⟩,⟨(R u52 Z2654 52),Z6340,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3589,Z7348,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R Z7732 u128 128),(R u1 Z42 1)⟩,⟨(R u27 Z945 27),(R (R Z4858 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),Z5737,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2934 121),Z6725,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4250,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1183 88),Z5073,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z2307 101),Z5864,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3175,Z6891,Z3175,Z3175⟩⟩,⟨⟨Z654,Z4542,Z654,Z654⟩,⟨(R u27 Z1402 27),Z5315,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2465,Z6112,Z2465,Z2465⟩,⟨Z3372,Z7077,Z3372,Z3372⟩⟩,⟨⟨Z768,(R (R Z4736 u8 8) u72 72),Z768,Z768⟩,⟨Z1548,(R Z5468 u36 36),Z1548,Z1548⟩,⟨(R u101 Z2729 101),Z6394,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3637,Z7395,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z7842 u128 128),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u52 Z1009 52),(R (R Z4880 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u57 Z2067 57),(R Z5780 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2973 121),Z6765,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4322,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u88 Z1249 88),Z5127,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R Z2351 u38 38),Z5972,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3208 u128 128),Z6935,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4588 u36 36),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1470,Z5361,Z1470,Z1470⟩,⟨(R u52 Z2555 52),Z6159,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3445,(R Z7127 u128 128),Z3445,Z3445⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4760 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1586 91),Z5488,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2778 u38 38),(R Z6529 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3699,Z7447,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z175,Z4050,Z175,Z175⟩,⟨Z1095,(R (R Z4898 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u74 Z2161 74),Z5819,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6795,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4402,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1330 u10 10),Z5173,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2381 u102 102),(R Z6026 u128 128),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3268,Z6987,Z3268,Z3268⟩⟩,⟨⟨Z711,Z4644,Z711,Z711⟩,⟨Z1508,Z5403,Z1508,Z1508⟩,⟨Z2594,Z6274,Z2594,Z2594⟩,⟨Z3496,Z7293,Z3496,Z3496⟩⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u88 Z1643 88),Z5508,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2811,Z6656,Z2811,Z2811⟩,⟨Z3756,Z7516,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,Z7525,(R u1 Z5 1)⟩,⟨(R u65 Z872 65),(R (R Z4796 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5572,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2829,Z6665,Z2829,Z2829⟩⟩,⟨⟨Z183,Z4096,Z183,Z183⟩,⟨(R u21 Z1104 21),(R (R Z4903 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 (R u35 Z2172 35) 44),Z5828,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R (R Z3100 u116 116) u128 128),Z6804,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u91 Z554 91),Z4440,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u74 Z1350 74),Z5179,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2401,Z6032,Z2401,Z2401⟩,⟨Z3273,Z6996,Z3273,Z3273⟩⟩,⟨⟨(R u74 Z716 74),Z4662,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1513,Z5410,Z1513,Z1513⟩,⟨(R u35 Z2613 35),(R Z6290 u128 128),(R u35 Z2613 35),(R u35 Z2613 35)⟩,⟨Z3524,Z7304,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,Z7695,(R u65 Z29 65)⟩,⟨Z924,(R (R Z4836 u8 8) u72 72),Z924,Z924⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z5693,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨(R u52 Z2864 52),(R Z6707 u128 128),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4180,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1146 u85 85),Z5033,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2242 44),Z5852,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3150 121),(R Z6873 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4504,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1389 91),Z5218,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2436 44),Z6093,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3321,Z7057,Z3321,Z3321⟩⟩,⟨⟨Z754,Z4714,Z754,Z754⟩,⟨Z1535,Z5451,Z1535,Z1535⟩,⟨(R u52 Z2665 52),(R Z6346 u128 128),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3598,Z7357,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3888,Z7760,(R u65 Z65 65)⟩,⟨(R u91 Z971 91),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5750,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u121 Z2939 121),Z6732,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z429 u10 10),Z4278,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u88 Z1228 88),Z5082,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u101 Z2317 101),Z5869,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3183,(R Z6900 u128 128),Z3183,Z3183⟩⟩,⟨⟨Z671,Z4552,Z671,Z671⟩,⟨(R u91 Z1423 91),Z5322,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2490 57),Z6128,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3380,Z7085,Z3380,Z3380⟩⟩,⟨⟨Z774,(R (R Z4747 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1554 27),Z5473,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2748 u85 85),Z6510,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3645,Z7405,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4024 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1027 88),(R (R Z4886 u8 8) u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u121 Z2106 121),Z5793,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2978 121),Z6776,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4342,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1254,Z5137,Z1254,Z1254⟩,⟨Z2358,Z5990,Z2358,Z2358⟩,⟨Z3233,Z6944,Z3233,Z3233⟩⟩,⟨⟨Z700,Z4608,Z700,Z700⟩,⟨(R Z1495 u85 85),(R Z5376 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2577,(R Z6166 u128 128),Z2577,Z2577⟩,⟨Z3454,(R Z7136 u128 128),Z3454,Z3454⟩⟩,⟨⟨Z809,(R (R Z4765 u8 8) u72 72),Z809,Z809⟩,⟨(R u91 Z1597 91),Z5494,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2786,Z6548,Z2786,Z2786⟩,⟨Z3729,Z7474,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3814,(R Z7530 u128 128),(R u1 Z15 1)⟩,⟨Z896,(R (R Z4804 u8 8) u72 72),Z896,Z896⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z5584,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2837,(R Z6672 u128 128),Z2837,Z2837⟩⟩,⟨⟨(R Z190 u72 72),Z4108,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1114,Z4957,Z1114,Z1114⟩,⟨(R Z2219 u108 108),Z5834,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3105,Z6834,Z3105,Z3105⟩⟩,⟨⟨Z560,Z4456,Z560,Z560⟩,⟨Z1355,Z5184,Z1355,Z1355⟩,⟨Z2407,Z6046,Z2407,Z2407⟩,⟨Z3277,Z7022,Z3277,Z3277⟩⟩,⟨⟨Z725,Z4672,Z725,Z725⟩,⟨Z1517,Z5415,Z1517,Z1517⟩,⟨(R (R Z2644 u99 99) u116 116),Z6310,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3563,Z7310,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,Z7721,(R u65 Z33 65)⟩,⟨Z931,(R (R Z4847 u8 8) u72 72),Z931,Z931⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5705,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6712 u128 128),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4212,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1162 21),Z5048,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5856,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3162,Z6881,Z3162,Z3162⟩⟩,⟨⟨Z637,Z4518,Z637,Z637⟩,⟨(R u91 Z1393 91),Z5279,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2442 44),(R Z6098 u128 128),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3341,Z7065,Z3341,Z3341⟩⟩,⟨⟨Z759,Z4724,Z759,Z759⟩,⟨Z1540,Z5458,Z1540,Z1540⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6378,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3614,Z7383,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z3980 u8 8) u72 72),(R Z7767 u128 128),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z980 91),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),(R Z5767 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2943 121),Z6738,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4296,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u88 Z1234 88),Z5086,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2329,Z5954,Z2329,Z2329⟩,⟨Z3201,Z6922,Z3201,Z3201⟩⟩,⟨⟨Z679,(R Z4570 u36 36),Z679,Z679⟩,⟨(R u91 Z1427 91),Z5334,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2523 121),Z6132,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3386,Z7093,Z3386,Z3386⟩⟩,⟨⟨Z778,(R (R Z4751 u8 8) u72 72),Z778,Z778⟩,⟨(R u27 Z1565 27),Z5480,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2764,Z6521,Z2764,Z2764⟩,⟨Z3661,(R Z7410 u128 128),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4032 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u21 Z1044 21),(R (R Z4890 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2128 44),Z5800,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2982 121),Z6782,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4356,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5152 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2368,Z6012,Z2368,Z2368⟩,⟨(R Z3259 u128 128),Z6953,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u74 Z704 74),Z4622,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1500,Z5382,Z1500,Z1500⟩,⟨Z2587,Z6236,Z2587,Z2587⟩,⟨Z3469,(R Z7162 u128 128),Z3469,Z3469⟩⟩,⟨⟨Z816,(R (R Z4777 u8 8) u72 72),Z816,Z816⟩,⟨Z1618,Z5500,Z1618,Z1618⟩,⟨Z2797,Z6560,Z2797,Z2797⟩,⟨Z3746,Z7480,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,Z7558,(R u65 Z21 65)⟩,⟨Z906,(R (R Z4809 u8 8) u72 72),Z906,Z906⟩,⟨Z1752,Z5643,Z1752,Z1752⟩,⟨Z2850,Z6682,Z2850,Z2850⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4130,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u88 Z1134 88),(R Z5013 u36 36),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z2226 44),Z5841,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z3132 121),Z6842,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u44 Z585 44),Z4472,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1380 91),Z5190,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2415,Z6062,Z2415,Z2415⟩,⟨Z3282,Z7028,Z3282,Z3282⟩⟩,⟨⟨Z733,Z4688,Z733,Z733⟩,⟨Z1521,Z5425,Z1521,Z1521⟩,⟨(R u52 Z2649 52),Z6330,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3575,Z7318,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R Z7726 u128 128),(R u1 Z38 1)⟩,⟨Z935,(R (R Z4855 u8 8) u72 72),Z935,Z935⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5729,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u121 Z2931 121),Z6717,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z343,Z4240,Z343,Z343⟩,⟨(R u88 Z1180 88),Z5066,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u37 Z2285 37),Z5860,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3172,Z6886,Z3172,Z3172⟩⟩,⟨⟨(R Z643 u5 5),Z4536,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1399 27),Z5291,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2451,Z6109,Z2451,Z2451⟩,⟨Z3355,Z7071,Z3355,Z3355⟩⟩,⟨⟨Z764,Z4732,Z764,Z764⟩,⟨Z1545,(R Z5464 u36 36),Z1545,Z1545⟩,⟨(R u37 Z2708 37),Z6390,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3632,Z7389,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4002 u8 8) u72 72),(R Z7836 u128 128),(R u1 Z89 1)⟩,⟨(R u52 Z999 52),(R (R Z4874 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R Z5775 u36 36),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2952 57),Z6746,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4308,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u88 Z1242 88),Z5115,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2345,Z5966,Z2345,Z2345⟩,⟨(R Z3205 u128 128),Z6930,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z686,(R Z4580 u36 36),Z686,Z686⟩,⟨Z1446,Z5350,Z1446,Z1446⟩,⟨Z2541,Z6152,Z2541,Z2541⟩,⟨Z3408,Z7123,Z3408,Z3408⟩⟩,⟨⟨Z796,(R (R Z4756 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1580 91),Z5484,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2774 u38 38),Z6525,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3668,Z7441,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4040 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4894 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u74 Z2150 74),Z5809,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6790,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4364,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5165,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2377 u102 102),Z6022,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3265,(R Z6958 u128 128),Z3265,Z3265⟩⟩,⟨⟨(R u74 Z708 74),Z4636,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1504,Z5394,Z1504,Z1504⟩,⟨(R Z2591 u116 116),Z6256,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3489,Z7170,Z3489,Z3489⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4782 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u88 Z1634 88),Z5505,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R Z2804 u102 102),(R Z6566 u128 128),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3752,(R Z7487 u128 128),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R Z7565 u128 128),(R u65 Z25 65)⟩,⟨Z913,(R (R Z4823 u8 8) u72 72),Z913,Z913⟩,⟨(R Z1760 u102 102),(R Z5667 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2857 u103 103),Z6701,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4154,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1138,Z5021,Z1138,Z1138⟩,⟨(R u44 Z2233 44),Z5846,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3142 121),(R Z6847 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4496,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1384 91),(R Z5212 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2432 u103 103),Z6082,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3287,(R Z7035 u128 128),Z3287,Z3287⟩⟩,⟨⟨Z747,Z4704,Z747,Z747⟩,⟨Z1530,Z5432,Z1530,Z1530⟩,⟨(R u52 Z2656 52),Z6341,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3591,Z7350,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,Z7754,(R u1 Z45 1)⟩,⟨(R u27 Z954 27),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1902 101),Z5743,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2935 121),Z6726,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4252,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 Z1184 88),Z5076,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u101 Z2310 101),Z5865,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3177,Z6895,Z3177,Z3177⟩⟩,⟨⟨Z665,Z4544,Z665,Z665⟩,⟨(R u27 Z1403 27),(R Z5317 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u104 Z2470 104),Z6113,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3373,Z7079,Z3373,Z3373⟩⟩,⟨⟨Z770,(R (R Z4738 u8 8) u72 72),Z770,Z770⟩,⟨Z1549,(R Z5469 u36 36),Z1549,Z1549⟩,⟨(R u101 Z2732 101),Z6396,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3639,(R Z7396 u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R (R (R Z4012 u8 8) u36 36) u72 72),Z7846,(R u35 (R u1 Z101 1) 35)⟩,⟨(R u88 Z1016 88),(R (R Z4882 u8 8) u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z2086 u33 33),(R Z5781 u36 36),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 Z2974 121),Z6768,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4324,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z5131,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R Z2353 u38 38),Z5974,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3209,Z6936,Z3209,Z3209⟩⟩,⟨⟨(R Z694 u10 10),Z4592,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1476,Z5366,Z1476,Z1476⟩,⟨(R u52 Z2557 52),Z6160,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3446,Z7131,Z3446,Z3446⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4761 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1590 91),Z5489,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2779 u38 38),(R Z6530 u128 128),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3710,Z7448,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z176,Z4062,Z176,Z176⟩,⟨(R u21 Z1100 21),(R (R Z4899 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u74 Z2162 74),Z5820,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6796,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4404,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1331 u10 10),Z5175,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2382,(R Z6028 u128 128),Z2382,Z2382⟩,⟨Z3269,Z6989,Z3269,Z3269⟩⟩,⟨⟨Z712,Z4646,Z712,Z712⟩,⟨Z1509,Z5404,Z1509,Z1509⟩,⟨(R u52 (R u35 Z2597 35) 52),Z6281,(R u52 (R u35 Z2597 35) 52),(R u52 (R u35 Z2597 35) 52)⟩,⟨Z3517,Z7296,Z3517,Z3517⟩⟩,⟨⟨Z830,(R (R Z4792 u8 8) u72 72),Z830,Z830⟩,⟨Z1644,Z5519,Z1644,Z1644⟩,⟨Z2813,Z6661,Z2813,Z2813⟩,⟨Z3757,Z7517,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,Z7526,(R u1 Z6 1)⟩,⟨(R Z878 u85 85),(R (R Z4797 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5574,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2830,Z6666,Z2830,Z2830⟩⟩,⟨⟨Z187,Z4100,Z187,Z187⟩,⟨(R u21 Z1105 21),Z4918,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 (R u35 Z2175 35) 44),Z5829,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6805 u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u91 Z555 91),Z4444,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1351,Z5180,Z1351,Z1351⟩,⟨Z2403,Z6038,Z2403,Z2403⟩,⟨Z3274,Z6998,Z3274,Z3274⟩⟩,⟨⟨Z717,Z4664,Z717,Z717⟩,⟨Z1514,Z5411,Z1514,Z1514⟩,⟨Z2633,(R Z6292 u128 128),Z2633,Z2633⟩,⟨Z3525,Z7305,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R Z7696 u128 128),(R u65 Z30 65)⟩,⟨Z927,(R (R Z4838 u8 8) u72 72),Z927,Z927⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z5696,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨(R u52 Z2870 52),(R Z6708 u128 128),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4182,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1148,Z5035,Z1148,Z1148⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5853,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3155,Z6875,Z3155,Z3155⟩⟩,⟨⟨Z618,Z4506,Z618,Z618⟩,⟨(R u91 Z1390 91),Z5219,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,Z6094,Z2438,Z2438⟩,⟨Z3322,Z7058,Z3322,Z3322⟩⟩,⟨⟨Z755,Z4716,Z755,Z755⟩,⟨Z1537,Z5452,Z1537,Z1537⟩,⟨(R u52 (R Z2668 u36 36) 52),(R Z6348 u128 128),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,⟨Z3602,Z7359,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3891,Z7761,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z973 91),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u35 Z1971 35) 37),(R Z5761 u36 36),(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u121 Z2940 121),Z6733,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4286,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u88 Z1229 88),Z5083,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u101 Z2320 101),Z5870,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3192,Z6917,Z3192,Z3192⟩⟩,⟨⟨Z673,(R Z4556 u36 36),Z673,Z673⟩,⟨(R u91 Z1424 91),Z5324,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2499 57),Z6129,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3382,Z7089,Z3382,Z3382⟩⟩,⟨⟨Z775,(R (R Z4748 u8 8) u72 72),Z775,Z775⟩,⟨(R u27 Z1558 27),Z5476,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2753,Z6512,Z2753,Z2753⟩,⟨Z3647,Z7406,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4026 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,(R (R Z4887 u8 8) u72 72),Z1029,Z1029⟩,⟨Z2112,Z5796,Z2112,Z2112⟩,⟨(R u121 Z2979 121),Z6777,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4348,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5141,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2359,Z5992,Z2359,Z2359⟩,⟨Z3234,(R Z6945 u128 128),Z3234,Z3234⟩⟩,⟨⟨Z701,Z4610,Z701,Z701⟩,⟨Z1496,(R Z5377 u36 36),Z1496,Z1496⟩,⟨Z2584,Z6233,Z2584,Z2584⟩,⟨Z3456,Z7158,Z3456,Z3456⟩⟩,⟨⟨Z810,(R (R Z4766 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1598 91),Z5496,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2790,Z6550,Z2790,Z2790⟩,⟨Z3742,Z7476,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3816,Z7554,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z898,(R (R Z4806 u8 8) u72 72),Z898,Z898⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z5587,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2839,Z6678,Z2839,Z2839⟩⟩,⟨⟨(R Z192 u72 72),Z4110,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1115,Z4958,Z1115,Z1115⟩,⟨(R (R Z2220 u99 99) u108 108),Z5836,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 Z3106 57),Z6836,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z565,Z4460,Z565,Z565⟩,⟨(R u27 Z1377 27),Z5187,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2411,Z6048,Z2411,Z2411⟩,⟨Z3279,Z7024,Z3279,Z3279⟩⟩,⟨⟨Z726,Z4676,Z726,Z726⟩,⟨Z1518,Z5416,Z1518,Z1518⟩,⟨(R (R Z2645 u99 99) u116 116),Z6312,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3564,Z7314,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R Z7722 u128 128),(R u65 Z34 65)⟩,⟨Z932,(R (R (R Z4849 u8 8) u36 36) u72 72),Z932,Z932⟩,⟨(R u37 Z1879 37),(R Z5710 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6713,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4222,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1163 21),Z5051,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2276,Z5857,Z2276,Z2276⟩,⟨Z3166,(R Z6882 u128 128),Z3166,Z3166⟩⟩,⟨⟨(R Z639 u5 5),Z4524,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1394,Z5286,Z1394,Z1394⟩,⟨Z2445,(R Z6100 u128 128),Z2445,Z2445⟩,⟨Z3351,Z7066,Z3351,Z3351⟩⟩,⟨⟨Z760,Z4726,Z760,Z760⟩,⟨Z1542,Z5461,Z1542,Z1542⟩,⟨Z2700,Z6380,Z2700,Z2700⟩,⟨Z3615,Z7385,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z3982 u8 8) u72 72),(R Z7768 u128 128),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z982 91),(R (R Z4869 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 Z2054 104),(R Z5769 u36 36),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2944 121),Z6742,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4300,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u88 Z1236 88),Z5096,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2339,Z5956,Z2339,Z2339⟩,⟨Z3202,Z6926,Z3202,Z3202⟩⟩,⟨⟨Z680,(R Z4572 u36 36),Z680,Z680⟩,⟨(R u91 Z1428 91),Z5338,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2525 121),Z6146,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3388,(R Z7094 u128 128),Z3388,Z3388⟩⟩,⟨⟨Z780,(R (R Z4752 u8 8) u72 72),Z780,Z780⟩,⟨(R u27 Z1566 27),Z5481,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2766,Z6522,Z2766,Z2766⟩,⟨Z3663,Z7434,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4034 u8 8) u72 72),Z141,Z141⟩,⟨(R u21 Z1046 21),(R (R Z4891 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u44 Z2129 44),Z5802,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6783,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4358,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5159,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2371,Z6018,Z2371,Z2371⟩,⟨(R Z3260 u128 128),Z6954,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z705,Z4624,Z705,Z705⟩,⟨Z1501,Z5383,Z1501,Z1501⟩,⟨(R Z2588 u116 116),Z6238,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3470,Z7164,Z3470,Z3470⟩⟩,⟨⟨Z819,(R (R Z4778 u8 8) u72 72),Z819,Z819⟩,⟨Z1622,Z5501,Z1622,Z1622⟩,⟨(R Z2800 u102 102),Z6561,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3747,Z7481,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,Z7559,(R u65 Z22 65)⟩,⟨Z908,(R (R Z4810 u8 8) u72 72),Z908,Z908⟩,⟨Z1753,Z5649,Z1753,Z1753⟩,⟨(R Z2853 u103 103),Z6684,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4142,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1135 88),(R Z5014 u36 36),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u44 Z2227 44),Z5842,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z3136 121),Z6843,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4476 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1381 91),Z5191,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,Z6064,Z2418,Z2418⟩,⟨Z3283,Z7029,Z3283,Z3283⟩⟩,⟨⟨Z739,Z4692,Z739,Z739⟩,⟨Z1524,Z5428,Z1524,Z1524⟩,⟨(R u52 Z2651 52),Z6332,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3578,Z7343,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,Z7730,(R u1 Z39 1)⟩,⟨Z936,(R (R Z4856 u8 8) u72 72),Z936,Z936⟩,⟨(R u101 Z1898 101),Z5735,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2932 121),Z6720,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z347 u72 72),Z4242,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u88 Z1181 88),Z5067,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u37 Z2291 37),Z5861,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3173,Z6887,Z3173,Z3173⟩⟩,⟨⟨(R Z644 u5 5),Z4538,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1400 27),Z5299,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2454 44),Z6110,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3357,Z7072,Z3357,Z3357⟩⟩,⟨⟨Z765,(R (R Z4734 u8 8) u72 72),Z765,Z765⟩,⟨Z1546,(R Z5465 u36 36),Z1546,Z1546⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6392,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3633,Z7390,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4006 u8 8) u72 72),Z7840,(R u1 Z90 1)⟩,⟨(R u52 Z1004 52),(R (R Z4876 u8 8) u72 72),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R Z5776 u36 36),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2953 57),(R Z6747 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z492 74),Z4312,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u88 Z1245 88),Z5116,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2348,Z5968,Z2348,Z2348⟩,⟨(R Z3206 u128 128),(R Z6931 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z687,(R Z4582 u36 36),Z687,Z687⟩,⟨Z1447,Z5352,Z1447,Z1447⟩,⟨(R u52 Z2553 52),Z6157,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3441,Z7125,Z3441,Z3441⟩⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1584 91),Z5485,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2776 u38 38),Z6526,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3670,Z7442,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4044 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4895 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u74 Z2152 74),Z5817,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6791,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4368,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,Z5171,Z1307,Z1307⟩,⟨(R Z2379 u102 102),Z6023,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3266,Z6982,Z3266,Z3266⟩⟩,⟨⟨(R u74 Z709 74),Z4638,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1505,Z5400,Z1505,Z1505⟩,⟨Z2592,Z6270,Z2592,Z2592⟩,⟨Z3491,(R Z7171 u128 128),Z3491,Z3491⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4783 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1635,Z5506,Z1635,Z1635⟩,⟨(R Z2805 u102 102),(R Z6568 u128 128),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3753,(R Z7488 u128 128),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,Z7691,(R u65 Z26 65)⟩,⟨Z914,(R (R Z4826 u8 8) u72 72),Z914,Z914⟩,⟨(R Z1761 u102 102),(R Z5670 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2859,Z6702,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4158,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1139,Z5022,Z1139,Z1139⟩,⟨(R u44 Z2235 44),Z5847,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3143 121),Z6869,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4498,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1385 91),Z5213,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2433 u103 103),Z6084,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3290,(R Z7036 u128 128),Z3290,Z3290⟩⟩,⟨⟨Z751,Z4708,Z751,Z751⟩,⟨Z1531,Z5441,Z1531,Z1531⟩,⟨(R u52 Z2658 52),Z6342,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3593,Z7351,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,Z7756,(R u65 Z62 65)⟩,⟨(R u91 Z964 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1903 101),Z5744,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2936 121),Z6728,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4256,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1193,(R Z5078 u36 36),Z1193,Z1193⟩,⟨(R u101 Z2311 101),Z5866,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3178,Z6896,Z3178,Z3178⟩⟩,⟨⟨Z666,Z4546,Z666,Z666⟩,⟨(R u27 Z1404 27),Z5318,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u104 Z2476 104),Z6114,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3375,Z7080,Z3375,Z3375⟩⟩,⟨⟨Z771,(R (R (R Z4741 u8 8) u36 36) u72 72),Z771,Z771⟩,⟨Z1550,(R Z5470 u36 36),Z1550,Z1550⟩,⟨(R u101 Z2734 101),(R Z6398 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3641,(R Z7397 u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R (R Z4016 u8 8) u72 72),(R Z7847 u128 128),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1018,(R (R Z4883 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u121 Z2093 121),(R Z5783 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2975 121),Z6769,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4328,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5132,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R Z2354 u38 38),Z5976,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3210 u128 128),Z6940,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z697 u10 10),Z4596,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1477,Z5370,Z1477,Z1477⟩,⟨Z2560,Z6161,Z2560,Z2560⟩,⟨Z3447,Z7132,Z3447,Z3447⟩⟩,⟨⟨Z804,(R (R Z4762 u8 8) u72 72),Z804,Z804⟩,⟨(R u91 Z1591 91),Z5491,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2780,(R Z6531 u128 128),Z2780,Z2780⟩,⟨Z3725,Z7450,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z177,Z4080,Z177,Z177⟩,⟨(R u21 Z1101 21),(R (R Z4900 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u74 Z2163 74),Z5822,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z3052,Z6800,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z546 91),Z4408,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1344,Z5176,Z1344,Z1344⟩,⟨Z2388,Z6029,Z2388,Z2388⟩,⟨Z3270,Z6990,Z3270,Z3270⟩⟩,⟨⟨Z713,Z4652,Z713,Z713⟩,⟨Z1510,Z5405,Z1510,Z1510⟩,⟨(R u52 (R u35 Z2600 35) 52),Z6283,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,⟨Z3519,Z7297,Z3519,Z3519⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4793 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u88 Z1646 88),Z5530,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2815,Z6662,Z2815,Z2815⟩,⟨Z3763,Z7519,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3811,Z7528,(R u1 Z9 1)⟩,⟨Z883,(R (R Z4801 u8 8) u72 72),Z883,Z883⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5578,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2832,Z6668,Z2832,Z2832⟩⟩,⟨⟨(R Z188 u72 72),Z4102,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1112,Z4945,Z1112,Z1112⟩,⟨(R u44 (R u35 Z2179 35) 44),Z5830,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z6829,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u91 Z557 91),Z4448,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1352 74),Z5181,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2404,Z6040,Z2404,Z2404⟩,⟨Z3275,Z6999,Z3275,Z3275⟩⟩,⟨⟨Z721,Z4668,Z721,Z721⟩,⟨Z1515,Z5412,Z1515,Z1515⟩,⟨(R (R Z2641 u99 99) u116 116),Z6294,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3538,(R Z7306 u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7718,(R u65 Z31 65)⟩,⟨Z929,(R (R Z4843 u8 8) u72 72),Z929,Z929⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5699,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R u104 Z2888 104),(R Z6709 u128 128),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4184,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u21 Z1160 21),Z5037,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5854,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3158,Z6876,Z3158,Z3158⟩⟩,⟨⟨Z621,Z4512,Z621,Z621⟩,⟨(R u91 Z1391 91),Z5221,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,Z6095,Z2439,Z2439⟩,⟨Z3326,Z7062,Z3326,Z3326⟩⟩,⟨⟨Z757,Z4720,Z757,Z757⟩,⟨Z1538,Z5453,Z1538,Z1538⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6362,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3603,Z7360,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3976 u8 8) u72 72),(R Z7762 u128 128),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),(R Z5763 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2941 121),Z6734,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4288,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u88 Z1231 88),Z5084,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u101 Z2322 101),Z5871,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3193,Z6918,Z3193,Z3193⟩⟩,⟨⟨Z674,(R Z4560 u36 36),Z674,Z674⟩,⟨(R u91 Z1425 91),Z5325,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2516 121),Z6130,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3384,Z7090,Z3384,Z3384⟩⟩,⟨⟨Z776,(R (R Z4749 u8 8) u72 72),Z776,Z776⟩,⟨(R u27 Z1559 27),Z5478,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2754,Z6514,Z2754,Z2754⟩,⟨Z3649,Z7408,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4028 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1032 88),(R (R Z4888 u8 8) u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2117,Z5797,Z2117,Z2117⟩,⟨(R u121 Z2980 121),(R Z6778 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4350,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5146,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2365,Z6008,Z2365,Z2365⟩,⟨Z3251,Z6948,Z3251,Z3251⟩⟩,⟨⟨(R u74 Z702 74),Z4612,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1498 u85 85),(R Z5378 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2585,Z6234,Z2585,Z2585⟩,⟨Z3463,Z7160,Z3463,Z3463⟩⟩,⟨⟨Z813,(R (R Z4769 u8 8) u72 72),Z813,Z813⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨Z2792,Z6552,Z2792,Z2792⟩,⟨Z3743,Z7477,Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,Z7555,(R u65 Z19 65)⟩,⟨Z901,(R (R Z4807 u8 8) u72 72),Z901,Z901⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z5596,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2841,Z6680,Z2841,Z2841⟩⟩,⟨⟨(R Z193 u72 72),Z4112,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1132 88),Z4963,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R Z2221 u99 99) u108 108),Z5838,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u57 Z3112 57),Z6837,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4464,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1378 91),Z5188,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2412,Z6058,Z2412,Z2412⟩,⟨Z3280,Z7025,Z3280,Z3280⟩⟩,⟨⟨Z727,Z4680,Z727,Z727⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨(R Z2646 u99 99),Z6326,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3572,Z7315,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z7724,Z35⟩,⟨Z933,(R (R Z4852 u8 8) u72 72),Z933,Z933⟩,⟨(R u37 Z1880 37),(R Z5715 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2929 57),Z6715,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4226,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1164 21),Z5061,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2278 37),Z5858,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3168,(R Z6883 u128 128),Z3168,Z3168⟩⟩,⟨⟨(R Z640 u5 5),Z4528,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1395 27),Z5287,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2447 44),Z6105,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3352,(R Z7067 u128 128),Z3352,Z3352⟩⟩,⟨⟨Z761,Z4728,Z761,Z761⟩,⟨Z1543,Z5462,Z1543,Z1543⟩,⟨(R u37 Z2703 37),Z6382,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3619,Z7386,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3988 u8 8) u72 72),Z7834,(R u65 Z71 65)⟩,⟨Z985,(R (R Z4870 u8 8) u72 72),Z985,Z985⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),(R Z5771 u36 36),(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u121 Z2945 121),Z6743,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4302,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u88 Z1238 88),Z5097,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2341,Z5958,Z2341,Z2341⟩,⟨Z3203,Z6927,Z3203,Z3203⟩⟩,⟨⟨Z681,(R Z4576 u36 36),Z681,Z681⟩,⟨(R u91 Z1429 91),Z5340,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2529 121),Z6148,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3390,Z7118,Z3390,Z3390⟩⟩,⟨⟨Z783,(R (R Z4753 u8 8) u72 72),Z783,Z783⟩,⟨(R u27 Z1570 27),Z5482,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2768,Z6523,Z2768,Z2768⟩,⟨Z3665,Z7438,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4036 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4892 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z2142 u10 10),Z5803,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6787,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z510 74),Z4360,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5160,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2374,Z6020,Z2374,Z2374⟩,⟨(R Z3262 u128 128),Z6956,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z706,Z4628,Z706,Z706⟩,⟨Z1502,Z5390,Z1502,Z1502⟩,⟨(R Z2589 u116 116),Z6240,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3471,Z7165,Z3471,Z3471⟩⟩,⟨⟨Z822,(R (R Z4780 u8 8) u72 72),Z822,Z822⟩,⟨(R Z1627 u24 24),Z5502,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2802 u102 102),Z6562,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3749,(R Z7482 u128 128),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R Z7560 u128 128),(R u65 Z23 65)⟩,⟨Z909,(R (R Z4811 u8 8) u72 72),Z909,Z909⟩,⟨Z1754,Z5661,Z1754,Z1754⟩,⟨(R Z2855 u103 103),(R Z6686 u128 128),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z247,Z4148,Z247,Z247⟩,⟨(R u88 Z1136 88),(R Z5016 u36 36),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u44 Z2229 44),Z5844,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3137 121),Z6845,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4478,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1382 91),Z5192,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2429 u103 103),Z6078,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3284,(R Z7030 u128 128),Z3284,Z3284⟩⟩,⟨⟨Z742,Z4696,Z742,Z742⟩,⟨Z1525,Z5430,Z1525,Z1525⟩,⟨(R u52 Z2652 52),Z6338,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3579,Z7347,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R Z7731 u128 128),(R u1 Z41 1)⟩,⟨(R u27 Z941 27),(R (R Z4857 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),Z5736,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2933 121),Z6721,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4244,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1182 88),Z5072,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u101 Z2304 101),Z5863,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3174,Z6890,Z3174,Z3174⟩⟩,⟨⟨Z647,Z4540,Z647,Z647⟩,⟨(R u27 Z1401 27),Z5307,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2463 104),Z6111,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3359,Z7076,Z3359,Z3359⟩⟩,⟨⟨Z766,(R (R Z4735 u8 8) u72 72),Z766,Z766⟩,⟨Z1547,(R Z5467 u36 36),Z1547,Z1547⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6393,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3635,(R Z7391 u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4008 u8 8) u72 72),(R Z7841 u128 128),(R u1 Z91 1)⟩,⟨(R u52 Z1005 52),(R (R Z4878 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2064,(R Z5779 u36 36),Z2064,Z2064⟩,⟨(R u57 Z2955 57),Z6764,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z495 74),Z4320,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5125,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R Z2350 u38 38),Z5970,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3207 u128 128),Z6932,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z691,(R Z4584 u36 36),Z691,Z691⟩,⟨(R u21 Z1455 21),(R Z5353 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u52 Z2554 52),Z6158,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3443,Z7126,Z3443,Z3443⟩⟩,⟨⟨Z800,(R (R Z4759 u8 8) u72 72),Z800,Z800⟩,⟨(R u91 Z1585 91),Z5487,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2777 u38 38),Z6528,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3697,(R Z7443 u128 128),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4048 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4896 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2160,Z5818,Z2160,Z2160⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6792 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4380,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1329,Z5172,Z1329,Z1329⟩,⟨(R Z2380 u102 102),Z6024,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3267,Z6986,Z3267,Z3267⟩⟩,⟨⟨(R u74 Z710 74),Z4640,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1507,Z5401,Z1507,Z1507⟩,⟨(R Z2593 u116 116),Z6272,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3495,(R Z7172 u128 128),Z3495,Z3495⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4784 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u88 Z1640 88),Z5507,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2806,Z6654,Z2806,Z2806⟩,⟨Z3754,Z7512,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3835,Z7692,(R u65 Z27 65)⟩,⟨Z918,(R (R Z4827 u8 8) u72 72),Z918,Z918⟩,⟨Z1762,Z5674,Z1762,Z1762⟩,⟨(R u52 Z2860 52),Z6704,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4162,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1140,Z5026,Z1140,Z1140⟩,⟨(R u44 Z2236 44),Z5850,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3144 121),Z6871,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4500,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1387 91),Z5214,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2434 u103 103),Z6090,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3317,Z7053,Z3317,Z3317⟩⟩,⟨⟨Z752,Z4710,Z752,Z752⟩,⟨Z1533,Z5443,Z1533,Z1533⟩,⟨(R u52 Z2660 52),Z6343,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3595,(R Z7352 u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3886,Z7757,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z967 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5747,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2937 121),Z6729,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z406,Z4272,Z406,Z406⟩,⟨Z1194,Z5079,Z1194,Z1194⟩,⟨(R u101 Z2313 101),Z5867,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3180,Z6898,Z3180,Z3180⟩⟩,⟨⟨Z669,Z4548,Z669,Z669⟩,⟨(R u91 Z1421 91),Z5320,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2484 u108 108) u128 128),Z6115,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨Z3376,(R Z7081 u128 128),Z3376,Z3376⟩⟩,⟨⟨Z772,(R (R Z4744 u8 8) u72 72),Z772,Z772⟩,⟨Z1551,(R Z5471 u36 36),Z1551,Z1551⟩,⟨(R u101 Z2738 101),Z6494,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3642,Z7400,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R (R Z4020 u8 8) u72 72),(R Z7848 u128 128),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u88 Z1021 88),(R (R Z4884 u8 8) u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u121 Z2096 121),(R Z5786 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2976 121),Z6773,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4334,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z5135,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R Z2355 u38 38),Z5986,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3211,Z6941,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z698 74),Z4600,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1483,Z5372,Z1483,Z1483⟩,⟨Z2573,Z6162,Z2573,Z2573⟩,⟨Z3449,Z7134,Z3449,Z3449⟩⟩,⟨⟨Z806,(R (R Z4763 u8 8) u72 72),Z806,Z806⟩,⟨(R u91 Z1592 91),Z5492,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2781,(R Z6532 u128 128),Z2781,Z2781⟩,⟨Z3726,Z7451,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z181,(R Z4084 u36 36),Z181,Z181⟩,⟨(R u21 Z1102 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2164 u108 108),Z5824,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z6801,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨(R u91 Z548 91),Z4412,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u74 Z1345 74),Z5177,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2389,Z6030,Z2389,Z2389⟩,⟨Z3271,(R Z6991 u128 128),Z3271,Z3271⟩⟩,⟨⟨(R u74 Z714 74),Z4656,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1511,Z5408,Z1511,Z1511⟩,⟨(R u52 (R u35 Z2604 35) 52),Z6284,(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,⟨Z3521,Z7301,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4794 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u88 Z1649 88),Z5537,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2824,Z6663,Z2824,Z2824⟩,⟨Z3793,Z7520,Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38023 ok38023)
