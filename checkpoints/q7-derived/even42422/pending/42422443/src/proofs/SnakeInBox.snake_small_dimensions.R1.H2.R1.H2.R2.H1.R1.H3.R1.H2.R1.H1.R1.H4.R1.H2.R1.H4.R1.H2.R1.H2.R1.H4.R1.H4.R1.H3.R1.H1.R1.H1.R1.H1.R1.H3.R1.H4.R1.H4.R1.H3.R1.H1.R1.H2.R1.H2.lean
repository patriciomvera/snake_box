import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s37478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342687) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 9150539907251877609496) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925339) (lf 900822192135553076) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567834670) (lf 8707754990291166740488) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9740061028098481635332) (lf 109964250284060) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130854635823270) (lf 8855247889082935050268) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553853078) (lf 806222407751811080) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 991351) (lf 1062926485121990668) (lf 991351) (lf 991351))) (node (node (lf 14295474309) (lf 1026916381881040942) (lf 14295474309) (lf 14295474309)) (node (lf 12953526425) (lf 8855220868584682405918) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 1112496869630050318) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114833121) (lf 882790196339834906) (lf 17114833121) (lf 17114833121))) (node (node (lf 14832345229) (lf 1144039659006836836) (lf 14832345229) (lf 14832345229)) (node (lf 12819325087) (lf 9298239969427482083368) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 1071977669606621276) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162411) (lf 8117459212916736180292) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 7084261378811794538524) (lf 15503515811) (lf 15503515811)) (node (lf 16040714439) (lf 8855392024062220468288) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 7305550241306580729868) (lf 1974385) (lf 1974385))) (node (node (lf 1155211) (lf 864777999202385950) (lf 1155211) (lf 1155211)) (node (lf 417827) (lf 1035937875927810076) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 990890333439754248) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 8191093037137563779086) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 1035935129162006586) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 9298194927933650157598) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794719) (lf 999897533902471194) (lf 794719) (lf 794719)) (node (lf 1144052860462170304) (lf 1071941381092343834) (lf 1144052860462170304) (lf 1144052860462170304))) (node (node (lf 122606218043535) (lf 8855139800492854706200) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 1008908582655885370) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 8117197971152999383048) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522869) (lf 990900776652734534) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513444) (lf 8486258964412544385052) (lf 101166412513444) (lf 101166412513444)) (node (lf 14698586323) (lf 1117019164847833190) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 7231862344203410636812) (lf 2007219) (lf 2007219))) (node (node (lf 9961593105864873598982) (lf 963877533915988008) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16443154597) (lf 9150611967044938924060) (lf 16443154597) (lf 16443154597)) (node (lf 9224371956933029675162) (lf 639588116323221516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050138345532) (lf 8781532962685419290638) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10404224882845128286226) (lf 123158725222496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557187757) (lf 900815594260381736) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930430972003) (lf 1112496872717058108) (lf 59930430972003) (lf 59930430972003)) (node (lf 3178765) (lf 891802893152731172) (lf 3178765) (lf 3178765))) (node (node (lf 6510092313) (lf 7895963151853741735960) (lf 6510092313) (lf 6510092313)) (node (lf 1026937276495052932) (lf 1144030865128407124) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846282987) (lf 6936669400828223897608) (lf 16846282987) (lf 16846282987)) (node (lf 3227973) (lf 8781713150650979549278) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764917767) (lf 878307490654584856) (lf 4764917767) (lf 4764917767)) (node (lf 129753983254668) (lf 1135001674567352348) (lf 129753983254668) (lf 129753983254668)) (node (lf 14832804037) (lf 8855473106447699329120) (lf 14832804037) (lf 14832804037)) (node (lf 8121131061) (lf 8191237151226128269324) (lf 8121131061) (lf 8121131061))) (node (node (lf 1728659) (lf 13423181963) (lf 1728659) (lf 1728659)) (node (lf 2023575) (lf 8264898036627138740254) (lf 2023575) (lf 2023575)) (node (lf 139103322218653) (lf 1112511163147206668) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664395965) (lf 7231862351899992031258) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6241361947) (lf 1008923977362178134) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808194401697948) (lf 8265096200508301541416) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081079461) (lf 1071964475467087940) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293467) (lf 8781532987974186729532) (lf 3293467) (lf 3293467))) (node (node (lf 10773132748219717271556) (lf 1116987275789402136) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490512009) (lf 8264979110216524578862) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091565) (lf 7231970428395444469768) (lf 139104396091565) (lf 139104396091565)) (lf 3162451)))) (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (node (lf 8412526040113757855906) (lf 8855446045267516456984) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695823) (lf 8855401024664405458996) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 8707854069482969071624) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11342520455) (lf 1008892087766876188) (lf 11342520455) (lf 11342520455)) (node (lf 4362461225) (lf 7822257242551085383708) (lf 4362461225) (lf 4362461225)) (node (lf 5839167513) (lf 693629117391912968) (lf 5839167513) (lf 5839167513)) (node (lf 2040055) (lf 6936669404126758780942) (lf 2040055) (lf 2040055))) (node (node (lf 954862087519273106) (lf 1144021519413788718) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711622809) (lf 8264979101420431556638) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612375) (lf 1112510063769780238) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114800321) (lf 8191246166121964421146) (lf 17114800321) (lf 17114800321))) (node (node (lf 1302559) (lf 1144040762276560998) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 954858790057574446) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720617126) (lf 1071978769118249054) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309867) (lf 8781541999571487998020) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 8412426952121298173980) (lf 1384489) (lf 1384489)) (node (lf 16040714383) (lf 1080980472224153684) (lf 16040714383) (lf 16040714383)) (node (lf 7584194665) (lf 8707502790911056789516) (lf 7584194665) (lf 7584194665))) (node (node (lf 147336437276676) (lf 1008893187278503966) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466531) (lf 8412670146501176623132) (lf 1466531) (lf 1466531)) (node (lf 6241869851) (lf 999897532694511624) (lf 6241869851) (lf 6241869851)) (node (lf 17114816731) (lf 7231970431693979353102) (lf 17114816731) (lf 17114816731))) (node (node (lf 7895918115861830975622) (lf 1135009370007896122) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 810742502201393192) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 990882084149420068) (lf 1843423) (lf 1843423)) (node (lf 1135043461647171776) (lf 8191201135623248773156) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 999903581552459926) (lf 7084261376612771282968) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 109964049088576) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 8781280757807751200776) (lf 1925227) (lf 1925227)) (node (lf 3473719) (lf 8707863110767084290118) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 7181131823) (lf 9371702679952213475356) (lf 7181131823) (lf 7181131823)) (node (lf 8043744303020015894674) (lf 9150548947436481200212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 738667311682322444) (lf 2023603) (lf 2023603))) (node (node (lf 13892837519) (lf 1026927928699289640) (lf 13892837519) (lf 13892837519)) (node (lf 1564857) (lf 9150620974244193681436) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 806229005090111500) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598973) (lf 8707754993589701623822) (lf 16980598973) (lf 16980598973))) (node (node (lf 10404369013426501148690) (lf 131954818244720) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100906021045) (lf 8855220874082240544808) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430971973) (lf 1062952878165819452) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293453) (lf 8707854084876131860516) (lf 3293453) (lf 3293453))) (node (node (lf 1297089473536049176) (lf 8855193843688383250456) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12027736546106338197510) (lf 1080987067414872160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314408036) (lf 8191047997842755108872) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 1008889888743620632) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 7822203199355556839452) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9150621013826612281444) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 8117459182130410602508) (lf 7852564565) (lf 7852564565))) (node (node (lf 12147957907) (lf 123158389948512) (lf 12147957907) (lf 12147957907)) (node (lf 3825639465) (lf 864785697058848798) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520860) (lf 1112518859728715788) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14093884496544902529118) (lf 8707601877799440515098) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4093878285) (lf 1117010368419266646) (lf 4093878285) (lf 4093878285)) (node (lf 1564735) (lf 8855401018067335692328) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260004) (lf 1112510067527876678) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211553) (lf 8707755018878469062716) (lf 3211553) (lf 3211553))) (node (node (lf 95119098552483) (lf 7084387477402337886232) (lf 95119098552483) (lf 95119098552483)) (node (lf 745551) (lf 8412580084404233699374) (lf 745551) (lf 745551)) (node (lf 1135039063399415980) (lf 846751503716155400) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3277145)))) (node (node (node (node (lf 548899) (lf 3195245) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 9150611964845915668504) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449862223) (lf 1135017069743407162) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 8781650052977196253192) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13490004101) (lf 1080971123422527516) (lf 13490004101) (lf 13490004101)) (node (lf 167130062766120) (lf 9297996768450533867548) (lf 167130062766120) (lf 167130062766120)) (node (lf 8120967253) (lf 1112479277041090568) (lf 8120967253) (lf 8120967253)) (node (lf 2039929) (lf 8191048001141289992206) (lf 2039929) (lf 2039929))) (node (node (lf 2080579607) (lf 109964250480692) (lf 2080579607) (lf 2080579607)) (node (lf 8254873627) (lf 963880282023968798) (lf 8254873627) (lf 8254873627)) (node (lf 8265145767599913156766) (lf 98415820996622) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980582625) (lf 8191345245313766752282) (lf 16980582625) (lf 16980582625))) (node (node (lf 6375596047) (lf 5829873772398985314328) (lf 6375596047) (lf 6375596047)) (node (lf 532537) (lf 1080959579624177710) (lf 532537) (lf 532537)) (node (lf 57731273498665) (lf 1071986465699643500) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244337) (lf 8781641078763290329156) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 57727112224777) (lf 774711505353768988) (lf 57727112224777) (lf 57727112224777)) (node (lf 1843407) (lf 1117010368754810966) (lf 1843407) (lf 1843407)) (node (lf 1974511) (lf 7231817308207136849932) (lf 1974511) (lf 1974511))) (node (node (lf 10537246853) (lf 94569275416616) (lf 10537246853) (lf 10537246853)) (node (lf 11363716799950966136882) (lf 9371900838335818137628) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832853203) (lf 74774777495560) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034554964132026) (lf 846754802251038734) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 466969) (lf 1008911878976176192) (lf 466969) (lf 466969)) (node (lf 35738221977629) (lf 954857690277511208) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 999889283538378788) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567))) (node (node (lf 4362330141) (lf 8264852997332330070040) (lf 4362330141) (lf 4362330141)) (node (lf 11953940565910645915652) (lf 1135012670757371968) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255299691) (lf 7231763262812585050120) (lf 8255299691) (lf 8255299691)) (node (lf 3195197) (lf 8781713137456840015942) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 163834346553378) (lf 864785696924631068) (lf 163834346553378) (lf 163834346553378)) (node (lf 51132995625029) (lf 9150666041026793046100) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859795) (lf 7305757406889440149516) (lf 1859795) (lf 1859795))) (node (node (lf 1171593) (lf 1135014319756378152) (lf 1171593) (lf 1171593)) (node (lf 1564851) (lf 9298275991627431346204) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861148) (lf 846775145632071692) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549869) (lf 8707854072781503954958) (lf 16980549869) (lf 16980549869))) (node (node (lf 6862900449933387776138) (lf 138551888470140) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472885) (lf 7822284270745919422504) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162274341) (lf 1112497972765573188) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244303) (lf 8781650068370359042084) (lf 3244303) (lf 3244303))) (node (node (lf 319523) (lf 837764098891923480) (lf 319523) (lf 319523)) (node (lf 127007083520135) (lf 1035953270164340836) (lf 127007083520135) (lf 127007083520135)) (node (lf 1639378441600868452) (lf 6936714436824497684488) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3293511))) (node (node (node (lf 13355835527) (lf 1116999920173121560) (lf 13355835527) (lf 13355835527)) (node (lf 909359) (lf 8486285986010308657180) (lf 909359) (lf 909359)) (node (lf 47834326425623) (lf 9298276032309361573990) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114389) (lf 8781541968785162420236) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295670931) (lf 131954482970736) (lf 14295670931) (lf 14295670931)) (node (lf 8120705081) (lf 1026915283644481566) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 738668407637180430) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816735) (lf 8117414153830718210074) (lf 17114816735) (lf 17114816735))) (node (node (lf 10478164998020038606860) (lf 1117015862219309152) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341883) (lf 9150593959243499175976) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820014244) (lf 1112518863621029958) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178789) (lf 8707854098070271393852) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565667) (lf 963880281621315608) (lf 125905692565667) (lf 125905692565667)) (node (lf 876635) (lf 8265096203806836424750) (lf 876635) (lf 876635)) (node (lf 62129856929895) (lf 8117450172732132589576) (lf 62129856929895) (lf 62129856929895)) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 6198817663272125448220) (lf 11745435815) (lf 11745435815)) (node (lf 1827023) (lf 9298239979323086733370) (lf 1827023) (lf 1827023)) (node (lf 8855513644349823500462) (lf 5682236762817187397644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13490135177) (lf 756691608145297438) (lf 13490135177) (lf 13490135177)) (node (lf 167133284139048) (lf 9298023790048298139676) (lf 167133284139048) (lf 167133284139048)) (node (lf 1549304248956272724) (lf 1112496869227397128) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8523849851) (lf 6936714440123032567822) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671562903) (lf 864793392365174842) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844221082) (lf 8855392005370522796062) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371950412022486253726) (lf 1071955127135223822) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16712081601) (lf 999883786651680794) (lf 16712081601) (lf 16712081601))) (node (node (lf 122606218076311) (lf 6862891440528599253016) (lf 122606218076311) (lf 122606218076311)) (node (lf 1597507) (lf 1080962878159061044) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 6051162634893771505672) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375413) (lf 1062957271447568452) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826474012186542088) (lf 900812294920142876) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1974497) (lf 1035953272043389028) (lf 1974497) (lf 1974497)) (node (lf 2023669) (lf 693631315408535564) (lf 2023669) (lf 2023669))) (node (node (lf 1215997190170861574) (lf 837761898996252712) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16443187381) (lf 8855446047466539712540) (lf 16443187381) (lf 16443187381)) (node (lf 16846151899) (lf 1062924286836965384) (lf 16846151899) (lf 16846151899)) (node (lf 68726792364093) (lf 8117450176030667472910) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101165338640520) (lf 1080971125838446656) (lf 101165338640520) (lf 101165338640520)) (node (lf 11658630518499585720348) (lf 1035922483570327592) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15504007331) (lf 135800692736036) (lf 15504007331) (lf 15504007331)) (node (lf 3227913) (lf 8707745998485074772004) (lf 3227913) (lf 3227913))) (node (node (lf 6510092319) (lf 6420223625954293252120) (lf 6510092319) (lf 6510092319)) (node (lf 1026937276696404162) (lf 1008922876307046484) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040960235) (lf 639585920856735752) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 1062970465587101788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 711652313336627224) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 1026915283510263836) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785989) (lf 8855446079352376918102) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 8707709956493916209164) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 102266124656698) (lf 1812127763) (lf 1812127763)) (node (lf 1564823) (lf 6420223629252828135454) (lf 1564823) (lf 1564823)) (node (lf 139103322218715) (lf 891811141905858572) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980484285) (lf 8781650056275731136526) (lf 16980484285) (lf 16980484285))) (node (node (lf 8043618172539877081226) (lf 1026937272601968724) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971885) (lf 1035937876733116456) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681093) (lf 107764152860740) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277079) (lf 8117450201319434911804) (lf 3277079) (lf 3277079))) (node (node (lf 15235080355) (lf 963864888458526744) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1144052855360962684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307900350637) (lf 8191093033839028895752) (lf 130307900350637) (lf 130307900350637)) (lf 3244363))) (node (node (node (lf 1122313) (lf 94568470110236) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 9371729701549977747484) (lf 7449468943) (lf 7449468943)) (node (lf 122609976533143) (lf 630578718045208584) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 8781641047976964751372) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147957893) (lf 139651064365182) (lf 12147957893) (lf 12147957893)) (node (lf 12416622761) (lf 7084333437505344225310) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 846775145766289422) (lf 69825364418591) (lf 69825364418591)) (node (lf 140203773386943) (lf 8781496940485470027802) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 103914386186381) (lf 1080989264223535204) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 8855473075661373751336) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 120958292394076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326245) (lf 8781650081564498575420) (lf 3326245) (lf 3326245))) (node (node (lf 125905692598437) (lf 1135017067461705752) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925327) (lf 8855473078959908634670) (lf 1925327) (lf 1925327)) (node (lf 69826572574767) (lf 8781532959386884407304) (lf 69826572574767) (lf 69826572574767)) (lf 3211615))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 8265105198911463276568) (lf 125905692565637) (lf 125905692565637)) (node (lf 1794187) (lf 8264979113515059462196) (lf 1794187) (lf 1794187)) (node (lf 110620845065368920025317422) (lf 8781541966586139164680) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1188972293469052934) (lf 954848892238331932) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130853629116558) (lf 9297969746852769595420) (lf 130853629116558) (lf 130853629116558)) (node (lf 9076798001593970114710) (lf 1112467182413004808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040503) (lf 1071933684510949388) (lf 1040503) (lf 1040503))) (node (node (lf 14295670941) (lf 1035935128356700206) (lf 14295670941) (lf 14295670941)) (node (lf 16711688377) (lf 9297942726354516951070) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 891811142040076302) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114833089) (lf 8707745992987516633114) (lf 17114833089) (lf 17114833089))) (node (node (lf 14832607389) (lf 1080990367493259366) (lf 14832607389) (lf 14832607389)) (node (lf 17114325179) (lf 837765199745728558) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846534) (lf 1112519964609069148) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3195179) (lf 8191246189211708604484) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 11745419399) (lf 900806797361922076) (lf 11745419399) (lf 11745419399)) (node (lf 13893165199) (lf 8855401031261475225664) (lf 13893165199) (lf 13893165199)) (node (lf 62129856946281) (lf 8117206980551277395980) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171595) (lf 878307491057238046) (lf 1171595) (lf 1171595)) (node (lf 417811) (lf 1117002669220626460) (lf 417811) (lf 417811)) (node (lf 6376104027) (lf 990866692798906376) (lf 6376104027) (lf 6376104027)) (node (lf 16980599003) (lf 738668411193950222) (lf 16980599003) (lf 16980599003))) (node (node (lf 10671546503) (lf 1080966174479351866) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 9298239963929923944478) (lf 1548349) (lf 1548349)) (node (lf 794717) (lf 1062934181702950938) (lf 794717) (lf 794717)) (node (lf 1144052860462039232) (lf 8781713113267584204826) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 122608365592719) (lf 9150287705672744402968) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630403) (lf 1080966176693944378) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 8190984947447971807240) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359031) (lf 8707854103567829532742) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 92919873962120) (lf 8855193845887406506012) (lf 92919873962120) (lf 92919873962120)) (node (lf 14698602707) (lf 1117024662405972080) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 7305649320498383061004) (lf 2056439) (lf 2056439))) (node (node (lf 10671480967) (lf 1008898684836642856) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 9298185919634883772444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 806222408020246540) (lf 1810525) (lf 1810525)) (node (lf 14020088509751603462204) (lf 8117459183229922230286) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10404368998033204142098) (lf 123158725681248) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557187741) (lf 8264925063722461151272) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162520133) (lf 990895278289027123) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195149) (lf 8707755005684329529380) (lf 3195149) (lf 3195149))) (node (node (lf 1297071879068287000) (lf 8264898033328603856920) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1630279) (lf 1008923975818674262) (lf 1630279) (lf 1630279)) (node (lf 1126030764565946594) (lf 7231817306008113594376) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3260741))) (node (node (node (lf 4765048839) (lf 109964250251288) (lf 4765048839) (lf 4765048839)) (node (lf 129754989961356) (lf 1144008873822109724) (lf 129754989961356) (lf 129754989961356)) (node (lf 16443482325) (lf 9150666047623862812768) (lf 16443482325) (lf 16443482325)) (node (lf 8389566565) (lf 882782499758440460) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 13423370412) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361316282518) (lf 8412471989217083588638) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 98415686778892) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104127525053) (lf 7305649328194964455450) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537051025421) (lf 1035945571368353878) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401632412) (lf 8855392010868080934952) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497435301) (lf 1112519962998456388) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326235) (lf 8117459208518689669180) (lf 3326235) (lf 3326235))) (node (node (lf 10773348927599102173218) (lf 1135001674298916888) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13490495625) (lf 900825490267832366) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 7305757404690416893960) (lf 139104127590573) (lf 139104127590573)) (lf 3178841)))) (node (node (node (node (lf 548871) (lf 3457383) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 9150593950447406153752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6375989319) (lf 8855446060660679245876) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 8781641045777941495816) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13490004103) (lf 1008913529384468508) (lf 13490004103) (lf 13490004103)) (node (lf 7583686697) (lf 8264979100320919928860) (lf 7583686697) (lf 7583686697)) (node (lf 8120967255) (lf 1112473779482869768) (lf 8120967255) (lf 8120967255)) (node (lf 2089207) (lf 7231817309306648477710) (lf 2089207) (lf 2089207))) (node (node (lf 954862087250788484) (lf 837768496066019380) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1531963) (lf 900825489194090526) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 999897533097164814) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114734785) (lf 891797395594592282) (lf 17114734785) (lf 17114734785))) (node (node (lf 2080595991) (lf 1117024662070427760) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 963865989312331822) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 1112519964743286878) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326251) (lf 8191345268403510935620) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 8855148809891132719132) (lf 7046766631) (lf 7046766631)) (node (lf 15101190345) (lf 1008923977697722454) (lf 15101190345) (lf 15101190345)) (node (lf 1657386792662171752) (lf 8781289767206029213708) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 17985282052) (lf 1008913529518686238) (lf 17985282052) (lf 17985282052)) (node (lf 1466515) (lf 8855392004271011168284) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 1112511162878771208) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 7305757407988951777294) (lf 17114816699) (lf 17114816699))) (node (node (lf 1253401) (lf 109964250579008) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 837764099965665320) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843421) (lf 990890335318802468) (lf 1843421) (lf 1843421)) (node (lf 3162371) (lf 846766896878944292) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459918) (lf 900806797093486616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1459221260487139394) (lf 963875884916981824) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449976939) (lf 5682236760618164142088) (lf 7449976939) (lf 7449976939)) (node (lf 3522871) (lf 8781650087062056714310) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 163831125229602) (lf 783720903631814684) (lf 163831125229602) (lf 163831125229602)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 8707601870102859120652) (lf 2056419) (lf 2056419))) (node (node (lf 7600842271574514024582) (lf 1035935127954047016) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515687) (lf 9150666010240467468316) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 1112473779751305228) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 8781541969884674048014) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 102815008792731) (lf 131954818703472) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021037) (lf 9297942731852075089960) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971941) (lf 1112518862949941308) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326221) (lf 8781641061171104284708) (lf 3326221) (lf 3326221))) (node (node (lf 1297089473536032792) (lf 9150341748868272947224) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12027736550504384708614) (lf 1117015864433901664) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639371844329750628) (lf 693629116385280008) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 385063) (lf 7895990175650529263644) (lf 385063) (lf 385063)) (node (lf 6376054867) (lf 9150666049822886068324) (lf 6376054867) (lf 6376054867)) (node (lf 7852564533) (lf 8191246158425383026700) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295441555) (lf 125355869429860) (lf 14295441555) (lf 14295441555)) (node (lf 3825639449) (lf 109962706796574) (lf 3825639449) (lf 3825639449)) (node (lf 1135028616763703452) (lf 1071955127001006092) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 14093884496544902529086) (lf 8781388854094412939290) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6241361933) (lf 1026943869671735392) (lf 6241361933) (lf 6241361933)) (node (lf 4362592315) (lf 9150548923247225389096) (lf 4362592315) (lf 4362592315)) (node (lf 1062975421309026468) (lf 108863664488518) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244321) (lf 8781541995173441486908) (lf 3244321) (lf 3244321))) (node (node (lf 99517145063587) (lf 8264979098121896673304) (lf 99517145063587) (lf 99517145063587)) (node (lf 876623) (lf 9298023799943902789678) (lf 876623) (lf 876623)) (node (lf 1135037413930598572) (lf 8707709954294892953608) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178845)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244397) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912548903) (lf 8855473066865280729112) (lf 6912548903) (lf 6912548903)) (node (lf 6375989263) (lf 8855392020763685584954) (lf 6375989263) (lf 6375989263)) (node (lf 140203773255855) (lf 1062924286098735112) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 92919001325701) (lf 1116978478823964700) (lf 92919001325701) (lf 92919001325701)) (node (lf 167133283991592) (lf 900825489059872796) (lf 167133283991592) (lf 167133283991592)) (node (lf 6510256153) (lf 846751500763291656) (lf 6510256153) (lf 6510256153)) (node (lf 13872496543863466164280) (lf 693632414920163342) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838725143) (lf 1026919680415924276) (lf 5838725143) (lf 5838725143)) (node (lf 94905178124558541550665754) (lf 1008916278297755678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194654) (lf 135799216341006) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980582593) (lf 990876587396923418) (lf 16980582593) (lf 16980582593))) (node (node (lf 6375858207) (lf 6198808653873847435288) (lf 6375858207) (lf 6375858207)) (node (lf 12953575613) (lf 1116988376643207214) (lf 12953575613) (lf 12953575613)) (node (lf 66528037642343) (lf 1112519965682810988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260721) (lf 999906876395864132) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541129) (lf 6420223628153316507676) (lf 3825541129) (lf 3825541129)) (node (lf 1974479) (lf 1035951073020133472) (lf 1974479) (lf 1974479)) (node (lf 1974509) (lf 7305604284502109274124) (lf 1974509) (lf 1974509))) (node (node (lf 11611119757) (lf 107213927809064) (lf 11611119757) (lf 11611119757)) (node (lf 11363716797751741530148) (lf 8265105201110486532124) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846135515) (lf 135798813687816) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 8707709957593427836942) (lf 2072701) (lf 2072701))) (node (node (lf 3825410057) (lf 1008913531800387648) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311925) (lf 963864889532268584) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772459235) (lf 90166933217316) (lf 15772459235) (lf 15772459235)) (node (lf 3383707) (lf 8117450188125295378468) (lf 3383707) (lf 3383707))) (node (node (lf 6509813789) (lf 8855148807692109463576) (lf 6509813789) (lf 6509813789)) (node (lf 125908377215173) (lf 125357748748388) (lf 125908377215173) (lf 125908377215173)) (node (lf 909419) (lf 7305550239107557474312) (lf 909419) (lf 909419)) (node (lf 3277117) (lf 999920070535397468) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 1342130966965370914) (lf 109962706780188) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6241820741) (lf 9298239993616737894484) (lf 6241820741) (lf 6241820741)) (node (lf 1859763) (lf 8117414146134136815628) (lf 1859763) (lf 1859763))) (node (node (lf 1155209) (lf 1144021519011135528) (lf 1155209) (lf 1155209)) (node (lf 1466535) (lf 9372062967922403770396) (lf 1466535) (lf 1466535)) (node (lf 12839492372788973043740) (lf 882803942651101196) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549853) (lf 8781641049076476379150) (lf 16980549853) (lf 16980549853))) (node (node (lf 8043492070650799079562) (lf 139651400097918) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557073053) (lf 963880282695057448) (lf 106115557073053) (lf 106115557073053)) (node (lf 107598678076773038304280644) (lf 990899682174271556) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260687) (lf 1062939679261524004) (lf 3260687) (lf 3260687))) (node (node (lf 811043) (lf 864785696656195608) (lf 811043) (lf 811043)) (node (lf 127008023044231) (lf 1080989266438127716) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057873125) (lf 7231862342004387381256) (lf 132507057873125) (lf 132507057873125)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 711654512359882780) (lf 13355901063) (lf 13355901063)) (node (lf 7449468967) (lf 8855220867485170778140) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631495) (lf 9298276037806919712880) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 8191345237617185357836) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537345157) (lf 136350985707640) (lf 10537345157) (lf 10537345157)) (node (lf 8120639529) (lf 1080958479173025822) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 806234502782550030) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114718431) (lf 8191201130125690634266) (lf 17114718431) (lf 17114718431))) (node (node (lf 10537361549) (lf 1117015865977405536) (lf 10537361549) (lf 10537361549)) (node (lf 8523341871) (lf 8486529186987256873000) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1071965574978715718) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 8781641074365243818044) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436579) (lf 1008916277895102488) (lf 125906229436579) (lf 125906229436579)) (node (lf 1486246157188972610) (lf 8855392014166615818286) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 69826572574827) (lf 8191237149027105013768) (lf 69826572574827) (lf 69826572574827)) (lf 3293533)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 774706007795548188) (lf 11342766215) (lf 11342766215)) (node (lf 1958095) (lf 1008916280579457088) (lf 1958095) (lf 1958095)) (node (lf 9372026984762365821102) (lf 6051171644292049518604) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 13490266249) (lf 878294296917508126) (lf 13490266249) (lf 13490266249)) (node (lf 1466419) (lf 963880281889751068) (lf 1466419) (lf 1466419)) (node (lf 1549291054145634328) (lf 891811141637423112) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389615675) (lf 7231862345302922264590) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 878307492936286266) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065261234) (lf 8265105202209998159902) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843297) (lf 1112519959374577678) (lf 1843297) (lf 1843297)) (node (lf 16711950529) (lf 8707863086577828479002) (lf 16711950529) (lf 16711950529))) (node (node (lf 105014032031887) (lf 7084252369413516525592) (lf 105014032031887) (lf 105014032031887)) (node (lf 565315) (lf 1135006073687605300) (lf 565315) (lf 565315)) (node (lf 62129454227497) (lf 6936606350433440595976) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391797) (lf 1071964470836527172) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 7822176177757792567324) (lf 92919941079177) (lf 92919941079177)) (node (lf 131956429406408) (lf 1080989268317175908) (lf 131956429406408) (lf 131956429406408)) (node (lf 2056437) (lf 8707556834106585333772) (lf 2056437) (lf 2056437))) (node (node (lf 1216014782356905990) (lf 878304193193394216) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12685058213) (lf 9150593952646429409308) (lf 12685058213) (lf 12685058213)) (node (lf 14967070875) (lf 1112518859460280328) (lf 14967070875) (lf 14967070875)) (node (lf 14020088513050675347548) (lf 8191237152325639897102) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 1144021520621748288) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696767516) (lf 1080958479844114472) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15772442787) (lf 1071946878650048548) (lf 15772442787) (lf 15772442787)) (node (lf 3260681) (lf 8781532974780047196196) (lf 3260681) (lf 3260681))) (node (node (lf 4362313753) (lf 7084306412609045069848) (lf 4362313753) (lf 4362313753)) (node (lf 954873085387358340) (lf 1026937274816561236) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726115) (lf 8707502788712033533960) (lf 15906726115) (lf 15906726115)) (node (lf 3547567) (lf 1071977664976060508) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 878288798956634136) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884109) (lf 1035922482765021212) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832804051) (lf 9150593984532266614870) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 8781496932788888633356) (lf 8389599349) (lf 8389599349))) (node (node (lf 5570256915) (lf 107214867365946) (lf 5570256915) (lf 5570256915)) (node (lf 2023615) (lf 6641584558137745408030) (lf 2023615) (lf 2023615)) (node (lf 123709890977949) (lf 1112497969007476748) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980353213) (lf 1062927584633618446) (lf 16980353213) (lf 16980353213))) (node (node (lf 1286173) (lf 1117009268907638868) (lf 1286173) (lf 1286173)) (node (lf 139100905971869) (lf 1080973873006903336) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497681061) (lf 135802840219716) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162395) (lf 8191237177614407335996) (lf 3162395) (lf 3162395))) (node (node (lf 1017911383462019235) (lf 1008900884732313624) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8486466157489704943750) (lf 7084360467899201519662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127639725) (lf 738665112659066888) (lf 139104127639725) (lf 139104127639725)) (lf 3260747))) (node (node (node (lf 9740061028098481635332) (lf 107213927710748) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403384938639) (lf 6862999529118679597084) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 806221308240166920) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 999876090070286348) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295441541) (lf 878307492130979886) (lf 14295441541) (lf 14295441541)) (node (lf 12416622745) (lf 900815593589293086) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 882783596854009870) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9408965512754617893054) (lf 7305793443383040573466) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 121506572230797) (lf 1080989267981631588) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 9150620980841263448104) (lf 12953575583) (lf 12953575583)) (node (lf 108203214755541699262988326) (lf 120954265862236) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375401) (lf 1062952873401057340) (lf 3375401) (lf 3375401))) (node (node (lf 125906229469349) (lf 7896161310237346398232) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695883) (lf 9298194936729743179822) (lf 1695883) (lf 1695883)) (node (lf 69826438324327) (lf 8117459179931387346952) (lf 69826438324327) (lf 69826438324327)) (lf 3244383))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 9150548914451132366872) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925259) (lf 8265006135112823734324) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567638062) (lf 8191345235418162102280) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1188972293469052932) (lf 954870333855924252) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 130854635823246) (lf 7084387479601361141788) (lf 130854635823246) (lf 130854635823246)) (node (lf 6510272597) (lf 693629112828510216) (lf 6510272597) (lf 6510272597)) (node (lf 974951) (lf 8781713105571002810380) (lf 974951) (lf 974951))) (node (node (lf 810733705035399300) (lf 1080959577409585198) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416524441) (lf 8264952079822667284510) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 1112497969141694478) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114800369) (lf 8781532969282489057306) (lf 17114800369) (lf 17114800369))) (node (node (lf 121508719730829) (lf 1117019164512288870) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819226783) (lf 864786797510000686) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 122057804021854) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244331) (lf 891820485338775620) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 7895918118056491204636) (lf 15503581351) (lf 15503581351)) (node (lf 16040845519) (lf 9298167925027583557696) (lf 16040845519) (lf 16040845519)) (node (lf 7584211053) (lf 8190993956846249820172) (lf 7584211053) (lf 7584211053))) (node (node (lf 1269899) (lf 109961767116830) (lf 1269899) (lf 1269899)) (node (lf 1482931) (lf 1135017067730141212) (lf 1482931) (lf 1482931)) (node (lf 6241869907) (lf 1112510063367127048) (lf 6241869907) (lf 6241869907)) (node (lf 16980598971) (lf 8707601871202370748430) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429708439) (lf 1080971125435793466) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 9372080983420424912926) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101321437) (lf 1062934182441615386) (lf 15101321437) (lf 15101321437)) (node (lf 1144052859925168320) (lf 7305757420083579682852) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 855771350710796430) (lf 6198817661073102192664) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1728707) (lf 1116994973712973882) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044840) (lf 630578721601978376) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408183) (lf 8781641079862801956934) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 101166412513416) (lf 9150341751067296202780) (lf 101166412513416) (lf 101166412513416)) (node (lf 14430134419) (lf 1135039060915486832) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 8117306059743079727116) (lf 2023651) (lf 2023651))) (node (node (lf 11745222791) (lf 1008913530189774888) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123072213014) (lf 9371972895929856196636) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 639588120886624268) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599021) (lf 8191246159524894654478) (lf 16980599021) (lf 16980599021))) (node (node (lf 10404369013426501156891) (lf 125357748936804) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472891) (lf 8412499016312405999656) (lf 139101174472891) (lf 139101174472891)) (node (lf 55531981545509) (lf 990895284127760444) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244301) (lf 8191345250811324891172) (lf 3244301) (lf 3244301))) (node (node (lf 1297089471254331416) (lf 8412471985918548705304) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12027736550504854511682) (lf 1144031964640034902) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 7305604282303086018568) (lf 1941613) (lf 1941613)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 954870333587488792) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 6862972507520915324956) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443416773) (lf 9372026976508780085344) (lf 16443416773) (lf 16443416773)) (node (lf 8389566549) (lf 8707745985290935238668) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 116559776407636) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 8855193846986918133790) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 135799082123276) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9335178535360133824700) (lf 8117306067439661121562) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51129237069837) (lf 1035945575126450262) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298010295745849426076) (lf 9150539916047970631720) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134705543946405) (lf 990900775847247923) (lf 134705543946405) (lf 134705543946405)) (node (lf 3440925) (lf 8191246184813662093372) (lf 3440925) (lf 3440925))) (node (node (lf 10773348921001831055364) (lf 8264925054926368129048) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 110514207752328) (lf 7822284274044454305838) (lf 110514207752328) (lf 110514207752328)) (node (lf 1135039063399416036) (lf 8117414143935113560072) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211609)))) (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 8486529178191163850776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449731143) (lf 9298167918430513791028) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 999873891047030792) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 92919001325703) (lf 1026906486276390940) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583834159) (lf 8855274910680699322396) (lf 7583834159) (lf 7583834159)) (node (lf 6510272537) (lf 738665109102297096) (lf 6510272537) (lf 6510272537)) (node (lf 2023655) (lf 7305604285601620901902) (lf 2023655) (lf 2023655))) (node (node (lf 954862087519223940) (lf 878304193998700596) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 4094124059) (lf 8265006123018195828766) (lf 4094124059) (lf 4094124059)) (node (lf 140202699579551) (lf 1112511163281424398) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114603713) (lf 8707755000186771390490) (lf 17114603713) (lf 17114603713))) (node (node (lf 2080595983) (lf 1135039060579942512) (lf 2080595983) (lf 2080595983)) (node (lf 532543) (lf 1008901985586118702) (lf 532543) (lf 532543)) (node (lf 62129454243941) (lf 129754385449064) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178801) (lf 990899677141106756) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 9150296715071022415900) (lf 2751766537) (lf 2751766537)) (node (lf 1695945) (lf 1035945575461994582) (lf 1695945) (lf 1695945)) (node (lf 16175194349) (lf 6051225687487578062860) (lf 16175194349) (lf 16175194349))) (node (node (lf 17985404941) (lf 1026907585788018718) (lf 17985404941) (lf 17985404941)) (node (lf 1482805) (lf 9150539909450900865052) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 74773770428424) (lf 6107586587) (lf 6107586587)) (node (lf 16846250171) (lf 8117414147233648443406) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910025) (lf 954870336271843392) (lf 1677910025) (lf 1677910025)) (node (lf 68723570860085) (lf 864785697729937448) (lf 68723570860085) (lf 68723570860085)) (node (lf 6913040483) (lf 990882085961695268) (lf 6913040483) (lf 6913040483)) (node (lf 3252619) (lf 8707709969688055742500) (lf 3252619) (lf 3252619))) (node (node (lf 999903581552427150) (lf 7822131139562495524888) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1459212463387459588) (lf 1008911881190768704) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 893035) (lf 6051171642093026263048) (lf 893035) (lf 893035)) (node (lf 3359035) (lf 1062958370959196230) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 163834346455074) (lf 810742501396086812) (lf 163834346455074) (lf 163834346455074)) (node (lf 6241820755) (lf 9150593983432754987092) (lf 6241820755) (lf 6241820755)) (node (lf 2056403) (lf 8781388846397831544844) (lf 2056403) (lf 2056403))) (node (node (lf 9597722761) (lf 1080971124227833896) (lf 9597722761) (lf 9597722761)) (node (lf 1515671) (lf 9298239962830412316700) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 806234502648332300) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 8191345238716696985614) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 120407194837147) (lf 136352864755832) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557138605) (lf 7084360464600666636328) (lf 106115557138605) (lf 106115557138605)) (node (lf 57731139018789) (lf 1071960072789655603) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 999889284209819684) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 783720903363379224) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 1135030262943416416) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441600868458) (lf 8707556831907562078216) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3227975))) (node (node (node (lf 10134610055) (lf 1026904287253135384) (lf 10134610055) (lf 10134610055)) (node (lf 516143) (lf 8264925057125391384604) (lf 516143) (lf 516143)) (node (lf 6376054855) (lf 9150666050922397696102) (lf 6376054855) (lf 6376054855)) (node (lf 16980582645) (lf 891789699013197836) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147990675) (lf 125357413204068) (lf 12147990675) (lf 12147990675)) (node (lf 8120639541) (lf 963864888861179934) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232471708) (lf 1112519959240359948) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 14093884496544902398014) (lf 7231970438291049119770) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6241624093) (lf 1035951072684589152) (lf 6241624093) (lf 6241624093)) (node (lf 8523358271) (lf 8486511172588747358248) (lf 8523358271) (lf 8523358271)) (node (lf 1099004218327990436) (lf 135802974437446) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277089) (lf 8191345264005464424508) (lf 3277089) (lf 3277089))) (node (node (lf 125905424130211) (lf 8265006119719660945432) (lf 125905424130211) (lf 125905424130211)) (node (lf 745539) (lf 1008916279371497518) (lf 745539) (lf 745539)) (node (lf 1135039063399366828) (lf 8781496930589865377800) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3195229)))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 9150620972045170425880) (lf 6912598055) (lf 6912598055)) (node (lf 7449731087) (lf 8855401027962940342330) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017742) (lf 1071931485487693832) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 110511187370117) (lf 1116999920441557020) (lf 110511187370117) (lf 110511187370117)) (node (lf 167133284139054) (lf 8265006121918684200988) (lf 167133284139054) (lf 167133284139054)) (node (lf 8120868889) (lf 846775145363636232) (lf 8120868889) (lf 8120868889)) (node (lf 136905708437688) (lf 8707556835206096961550) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84023517438318590189256710) (lf 1035935128759353396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105016045559963) (lf 1080973872335814686) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161129118) (lf 1062947927880466446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980517057) (lf 8707854079378573721626) (lf 16980517057) (lf 16980517057))) (node (node (lf 52228882915343) (lf 774704908015468568) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953559225) (lf 837768498280611892) (lf 12953559225) (lf 12953559225)) (node (lf 62129454243881) (lf 5239505895649074839560) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309873) (lf 8707863109667572662340) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 6862945485923151052828) (lf 7046897705) (lf 7046897705)) (node (lf 1843401) (lf 1080987069293920352) (lf 1843401) (lf 1843401)) (node (lf 1007733) (lf 8117261023746805940236) (lf 1007733) (lf 1007733))) (node (node (lf 774704907278172292) (lf 878297596123529256) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12685090997) (lf 9371909845535072895004) (lf 12685090997) (lf 12685090997)) (node (lf 14832853147) (lf 1062924286098300936) (lf 14832853147) (lf 14832853147)) (node (lf 68727732019293) (lf 8781496933888400261134) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268893321) (lf 1026926277485690944) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311901) (lf 1008900885806055464) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789603) (lf 98417297391652) (lf 15369789603) (lf 15369789603)) (node (lf 3178761) (lf 8191237164420267802660) (lf 3178761) (lf 3178761))) (node (node (lf 4362330137) (lf 9150296712871999160344) (lf 4362330137) (lf 4362330137)) (node (lf 117111478853765) (lf 131954818515056) (lf 117111478853765) (lf 117111478853765)) (node (lf 876643) (lf 8117206978352254140424) (lf 876643) (lf 876643)) (node (lf 3309885) (lf 8707863122861712195676) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 954857689472204828) (lf 103915460010125) (lf 103915460010125)) (node (lf 7852499029) (lf 9372026969911710318676) (lf 7852499029) (lf 7852499029)) (node (lf 1728691) (lf 8191201122429109239820) (lf 1728691) (lf 1728691))) (node (node (lf 9530605704) (lf 95669055479854) (lf 9530605704) (lf 9530605704)) (node (lf 1466519) (lf 9372080982320913285148) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441811996) (lf 1112496869495832588) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980549821) (lf 999877189581914126) (lf 16980549821) (lf 16980549821))) (node (node (lf 8043618172539944263818) (lf 963886881576763476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139101174472877) (lf 1008916278968844328) (lf 139101174472877) (lf 139101174472877)) (node (lf 107598678076773038304280612) (lf 999906881429028932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293455) (lf 1071946878650482724) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 109962706747416) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093634) (lf 1117018063457157220) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091627) (lf 7305649318299359805448) (lf 139104396091627) (lf 139104396091627)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 756690508633669660) (lf 13356032135) (lf 13356032135)) (node (lf 7449600047) (lf 9150368772665060474908) (lf 7449600047) (lf 7449600047)) (node (lf 122609976631447) (lf 9372081028500401651824) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549861) (lf 990868890815528972) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147990681) (lf 136352529481848) (lf 12147990681) (lf 12147990681)) (node (lf 8120639513) (lf 1144008873956327454) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 1112479277443743758) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114718399) (lf 846761399320805402) (lf 17114718399) (lf 17114718399))) (node (node (lf 12684861595) (lf 1135030264486920288) (lf 12684861595) (lf 12684861595)) (node (lf 8523341855) (lf 8855464068462118993960) (lf 8523341855) (lf 8523341855)) (node (lf 57731273482311) (lf 1112519963132674118) (lf 57731273482311) (lf 57731273482311)) (node (lf 3227941) (lf 999902478349353020) (lf 3227941) (lf 3227941))) (node (node (lf 99517413531813) (lf 1080973871933161496) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695939) (lf 8855446057362144362542) (lf 1695939) (lf 1695939)) (node (lf 69826572574823) (lf 882780300735184904) (lf 69826572574823) (lf 69826572574823)) (lf 3342685)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 6420178592157042720796) (lf 15503532199) (lf 15503532199)) (node (lf 1695887) (lf 1080973874617516096) (lf 1695887) (lf 1695887)) (node (lf 9372026984762097385646) (lf 6936615359831718608908) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 110512261243017) (lf 94568604327966) (lf 110512261243017) (lf 110512261243017)) (node (lf 434227) (lf 1008916278163537948) (lf 434227) (lf 434227)) (node (lf 1549304248956272664) (lf 1112497968739041288) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8523833403) (lf 7305649321597894688782) (lf 8523833403) (lf 8523833403))) (node (node (lf 14429659287) (lf 109964250529850) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 8855446048566051340318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338141) (lf 738675004706947098) (lf 6510338141) (lf 6510338141)) (node (lf 16175079617) (lf 8781650062872800903194) (lf 16175079617) (lf 16175079617))) (node (node (lf 122606218076303) (lf 900805697581842456) (lf 122606218076303) (lf 122606218076303)) (node (lf 581699) (lf 864793394579767354) (lf 581699) (lf 581699)) (node (lf 66527500738601) (lf 7231754255613330292744) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424565) (lf 8781713136357328388164) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 101716168319113) (lf 8264898035527627112476) (lf 101716168319113) (lf 101716168319113)) (node (lf 102157552558725185994768402) (lf 1117018065336205412) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007267) (lf 8781343810401557757964) (lf 2007267) (lf 2007267))) (node (node (lf 1216014783430647814) (lf 878307491728326696) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 134702859460773) (lf 9298167905236374257692) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698569883) (lf 1071955126732570632) (lf 14698569883) (lf 14698569883)) (node (lf 14020088513050675347516) (lf 882783599270068238) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 32437673631771) (lf 116561655914580) (lf 32437673631771) (lf 32437673631771)) (node (lf 11658900736126696718364) (lf 1116987276863143976) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8634112179769926238370) (lf 1071955128611618852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293449) (lf 8117459195324550135844) (lf 3293449) (lf 3293449))) (node (node (lf 6509797401) (lf 900812294651707416) (lf 6509797401) (lf 6509797401)) (node (lf 1026930679425286276) (lf 1117009267364134996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846266603) (lf 8781289765007005958152) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 8781713149551467921500) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 107213927677976) (lf 1543626759) (lf 1543626759)) (node (lf 103365704188044) (lf 1080958479038808092) (lf 103365704188044) (lf 103365704188044)) (node (lf 14295916741) (lf 8855473100950141190230) (lf 14295916741) (lf 14295916741)) (node (lf 8121131109) (lf 7305793435686459179020) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237139) (lf 105564660129856) (lf 1237139) (lf 1237139)) (node (lf 1368215) (lf 7084306415907579953182) (lf 1368215) (lf 1368215)) (node (lf 139103053766869) (lf 990890333708189708) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 1071934784022577166) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1946378253) (lf 1135023667417153620) (lf 1946378253) (lf 1946378253)) (node (lf 139100905906333) (lf 1117002670025932840) (lf 139100905906333) (lf 139100905906333)) (node (lf 125909316706469) (lf 1062957276212330564) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195163) (lf 882808888037507132) (lf 3195163) (lf 3195163))) (node (node (lf 1351717) (lf 1026915283241828376) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 8264952088618760306734) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091621) (lf 8707601867903835865096) (lf 139104396091621) (lf 139104396091621)) (lf 3293515))) (node (node (node (lf 1188963496369373188) (lf 878307490923020316) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131404458745999) (lf 7084360458003596869660) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951382) (lf 630578722608611336) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 8707863078881247084556) (lf 16443547829) (lf 16443547829))) (node (node (lf 14295670937) (lf 109962840858670) (lf 14295670937) (lf 14295670937)) (node (lf 16711622837) (lf 8264925058224903012382) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 882803942785318926) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114833145) (lf 8117450182627737239578) (lf 17114833145) (lf 17114833145))) (node (node (lf 121508719730843) (lf 1117018065000661092) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114341567) (lf 9298194933431208296488) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 135804450832476) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408169) (lf 1071960072790016060) (lf 3408169) (lf 3408169))) (node (node (lf 125905424130181) (lf 8265096191712208519192) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794243) (lf 9150666020136072118318) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 8191246156226359771144) (lf 69826438291503) (lf 69826438291503)) (lf 3277151))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 8486511163792654336024) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053962173398139018) (lf 1135017069340753972) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 132507192090855) (lf 990866691792273416) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10268778631) (lf 963877533110681628) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176664227982) (lf 900822190524940316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885333) (lf 806229004821676040) (lf 8120885333) (lf 8120885333)) (node (lf 974935) (lf 6051225688587089690638) (lf 974935) (lf 974935))) (node (node (lf 954848893111255172) (lf 1080971124630487086) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711622825) (lf 7084387480700872769566) (lf 16711622825) (lf 16711622825)) (node (lf 123710025097375) (lf 990890333842407438) (lf 123710025097375) (lf 123710025097375)) (node (lf 17114800353) (lf 8117459189826991996954) (lf 17114800353) (lf 17114800353))) (node (node (lf 990895282651873420) (lf 1135033563021803622) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 109962841129006) (lf 17114325167) (lf 17114325167)) (node (lf 1108012517094375590) (lf 135804585050206) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3260715) (lf 8707755023276515573828) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 15503515783) (lf 8264852999531353325596) (lf 15503515783) (lf 15503515783)) (node (lf 14966972559) (lf 1008922878186094676) (lf 14966972559) (lf 14966972559)) (node (lf 7584211049) (lf 639588119879991308) (lf 7584211049) (lf 7584211049))) (node (node (lf 1155085) (lf 109964250300446) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 8265096193911231774748) (lf 1532083) (lf 1532083)) (node (lf 8255152219) (lf 999873890375589896) (lf 8255152219) (lf 8255152219)) (node (lf 17114816747) (lf 8781388847497343172622) (lf 17114816747) (lf 17114816747))) (node (node (lf 14429642887) (lf 1116994971498381370) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 783720904437121064) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101321437) (lf 882803944261713956) (lf 15101321437) (lf 15101321437)) (node (lf 1144050660901912768) (lf 8117414159328276348964) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 999886538786652302) (lf 774706007527112728) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1859779) (lf 1135009372222488634) (lf 1859779) (lf 1859779)) (node (lf 13282196226605860028456) (lf 8707493781512778776584) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424567) (lf 999907975907491910) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 101166412497032) (lf 9297915703657241051164) (lf 101166412497032) (lf 101166412497032)) (node (lf 14698569875) (lf 8265105231896812109908) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 8191093036038052151308) (lf 2023635) (lf 2023635))) (node (node (lf 11745353871) (lf 1026913083346157608) (lf 11745353871) (lf 11745353871)) (node (lf 1515699) (lf 8855473069064303984668) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 1112467182681440268) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599005) (lf 891790798524825614) (lf 16980599005) (lf 16980599005))) (node (node (lf 10404369013426366930962) (lf 126457260564582) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916399665325) (lf 8486285992607378423848) (lf 103916399665325) (lf 103916399665325)) (node (lf 64328745951333) (lf 103366106349628) (lf 64328745951333) (lf 64328745951333)) (node (lf 3260685) (lf 990882084955062308) (lf 3260685) (lf 3260685))) (node (node (lf 1297089473536049180) (lf 8486258962213521129496) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12027664488512300269574) (lf 1026943871886327904) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930661) (lf 8117261021547782684680) (lf 68727060930661) (lf 68727060930661)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 963877532842246168) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 7084333436405832597532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269653364932) (lf 8855473108646722584676) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566517) (lf 8781532961585907662860) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537345171) (lf 123156846174304) (lf 10537345171) (lf 10537345171)) (node (lf 4362543157) (lf 783720903766032414) (lf 4362543157) (lf 4362543157)) (node (lf 1008927827197329564) (lf 1062947927746248716) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2089087) (lf 738675008263716890) (lf 2089087) (lf 2089087))) (node (node (lf 51131384569883) (lf 1080981571400237142) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808193998979228) (lf 8265105207707556298792) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260036) (lf 990900777659367494) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178785) (lf 891816087292264508) (lf 3178785) (lf 3178785))) (node (node (lf 10773348927599102173188) (lf 8855220865286147522584) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 647235) (lf 8265006131814288850990) (lf 647235) (lf 647235)) (node (lf 1080994218402152620) (lf 8191201120230085984264) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3227993)))) (node (node (node (node (lf 548883) (lf 3178861) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 8855464059666025971736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302181903) (lf 8265006138411358617658) (lf 5302181903) (lf 5302181903)) (node (lf 131407411994799) (lf 8707863076682223829000) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 110511187370119) (lf 1026927927893983260) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583834153) (lf 9150422815860589019164) (lf 7583834153) (lf 7583834153)) (node (lf 8120885273) (lf 806234502379896840) (lf 8120885273) (lf 8120885273)) (node (lf 2023639) (lf 8117261024846317568014) (lf 2023639) (lf 2023639))) (node (node (lf 954862087519273092) (lf 878307492533633076) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4228341787) (lf 8855301933377975222302) (lf 4228341787) (lf 4228341787)) (node (lf 9371954918371161194702) (lf 78072305311758) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980582641) (lf 8781541976481743814682) (lf 16980582641) (lf 16980582641))) (node (node (lf 6375596059) (lf 1144046259834699888) (lf 6375596059) (lf 6375596059)) (node (lf 532541) (lf 1035923583350390830) (lf 532541) (lf 532541)) (node (lf 66527500755045) (lf 130853897093224) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211569) (lf 8707854102468317904964) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 9371657643955939688476) (lf 7046766629) (lf 7046766629)) (node (lf 16175079631) (lf 1080981571735781462) (lf 16175079631) (lf 16175079631)) (node (lf 16175194349) (lf 6936669403027247153164) (lf 16175194349) (lf 16175194349))) (node (node (lf 147336437276676) (lf 1080950781316562974) (lf 147336437276676) (lf 147336437276676)) (node (lf 93091568025198314593337380) (lf 9298113862040845713436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967087323) (lf 98415418343432) (lf 14967087323) (lf 14967087323)) (node (lf 16846119099) (lf 8191201123528620867598) (lf 16846119099) (lf 16846119099))) (node (node (lf 204809) (lf 963877535526600768) (lf 204809) (lf 204809)) (node (lf 68723570860061) (lf 109962706878504) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181492323) (lf 1112510065246175268) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 8781496945983028166692) (lf 3318163) (lf 3318163))) (node (node (lf 2080612377) (lf 7895918115857467949080) (lf 2080612377) (lf 2080612377)) (node (lf 1459221259480481796) (lf 1116998272247857216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960547) (lf 6936615357632695353352) (lf 7449960547) (lf 7449960547)) (node (lf 3391803) (lf 1071965570348154950) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (node (lf 163834346553390) (lf 837764099160358940) (lf 163834346553390) (lf 163834346553390)) (node (lf 5704933445) (lf 8855473099850629562452) (lf 5704933445) (lf 5704933445)) (node (lf 2056371) (lf 7231970430594467725324) (lf 2056371) (lf 2056371))) (node (node (lf 1171597) (lf 1116999921246863400) (lf 1171597) (lf 1171597)) (node (lf 2023609) (lf 9372026939125384740892) (lf 2023609) (lf 2023609)) (node (lf 12839366271999406669852) (lf 1112479277309526028) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 990869990327156750) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 120409073885339) (lf 136352865214584) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557138589) (lf 900825489865179176) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745918533) (lf 891820490371940420) (lf 64328745918533) (lf 64328745918533)) (node (lf 3211535) (lf 8707863092075386617892) (lf 3211535) (lf 3211535))) (node (node (lf 303139) (lf 810742501127651352) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 1144037462198173792) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441399517284) (lf 8781343808202534502408) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260743))) (node (node (node (lf 11208351879) (lf 1080971123154092056) (lf 11208351879) (lf 11208351879)) (node (lf 385039) (lf 8412499009715336232988) (lf 385039) (lf 385039)) (node (lf 5839052823) (lf 9298240003512342544486) (lf 5839052823) (lf 5839052823)) (node (lf 16712114405) (lf 8707754992490189996044) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295474323) (lf 131952939196528) (lf 14295474323) (lf 14295474323)) (node (lf 4362543145) (lf 1008900885134966814) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 806229005224329230) (lf 1826911) (lf 1826911)) (node (lf 17114816751) (lf 7305757414586021543962) (lf 17114816751) (lf 17114816751))) (node (node (lf 51131384569869) (lf 1080987068958376032) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228341791) (lf 8855446054063609479208) (lf 4228341791) (lf 4228341791)) (node (lf 9003074083391570215076) (lf 1062958375723958342) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326241) (lf 990895279094595644) (lf 3326241) (lf 3326241))) (node (node (lf 99517413499043) (lf 954873082366558232) (lf 99517413499043) (lf 99517413499043)) (node (lf 876611) (lf 1080973873409556526) (lf 876611) (lf 876611)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999)) (lf 3244381)))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 11342766243) (lf 9150666008041444212760) (lf 11342766243) (lf 11342766243)) (node (lf 1695943) (lf 9298167921729048674362) (lf 1695943) (lf 1695943)) (node (lf 9372026984762366017710) (lf 8781713103371979554824) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11342651529) (lf 1135014318951071772) (lf 11342651529) (lf 11342651529)) (node (lf 1369155863667130408) (lf 8855301932278463594524) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 8120967193) (lf 882803942382665736) (lf 8120967193) (lf 8120967193)) (node (lf 2056315) (lf 8781343811501069385742) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 1080971125033140276) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393243) (lf 1117002669354844190) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918370892693662) (lf 1112518859862933518) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980385985) (lf 8781641055673546145818) (lf 16980385985) (lf 16980385985))) (node (node (lf 87421577519247) (lf 6641530511643681980440) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115624304824) (lf 864790096044884020) (lf 106115624304824) (lf 106115624304824)) (node (lf 66527500754985) (lf 5682227753418909384712) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326257) (lf 8781650085962545086532) (lf 3326257) (lf 3326257)))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 7084306414808068325404) (lf 7046766601) (lf 7046766601)) (node (lf 1974473) (lf 1117015866312949856) (lf 1974473) (lf 1974473)) (node (lf 111830139851395718072385586) (lf 8191048000041778364428) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1171471) (lf 878300894658461736) (lf 1171471) (lf 1171471)) (node (lf 12416622757) (lf 8412724189696705167388) (lf 12416622757) (lf 12416622757)) (node (lf 14967070931) (lf 1062947927477813256) (lf 14967070931) (lf 14967070931)) (node (lf 68727329366109) (lf 7305793436785970806798) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416393353) (lf 1035935129564659776) (lf 12416393353) (lf 12416393353)) (node (lf 68723570810909) (lf 1026915284315570216) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772475619) (lf 90167940284452) (lf 15772475619) (lf 15772475619)) (node (lf 3211529) (lf 882795693897973796) (lf 3211529) (lf 3211529))) (node (node (lf 6509813785) (lf 774711505085333528) (lf 6509813785) (lf 6509813785)) (node (lf 125907571875973) (lf 138551888281724) (lf 125907571875973) (lf 125907571875973)) (node (lf 1007723) (lf 8190993954647226564616) (lf 1007723) (lf 1007723)) (node (lf 3326269) (lf 8781650099156684619868) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 1008900885000749084) (lf 130304812884133) (lf 130304812884133)) (node (lf 7852433477) (lf 8486511197877514797142) (lf 7852433477) (lf 7852433477)) (node (lf 9224480056518695862450) (lf 846753702739410956) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 107214464712756) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 774711505487986718) (lf 1564839) (lf 1564839)) (node (lf 123709890978005) (lf 891789696731340812) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980484317) (lf 8707863079980758712334) (lf 16980484317) (lf 16980484317))) (node (node (lf 8043618171440365453450) (lf 1008922877850550356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103915996946589) (lf 1026930677478359080) (lf 103915996946589) (lf 103915996946589)) (node (lf 107598678058756990325784612) (lf 1112511166905303108) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326223) (lf 7305793462074738245692) (lf 3326223) (lf 3326223))) (node (node (lf 15235063971) (lf 954857689203769368) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 1135039059036438640) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127639781) (lf 8117306057544056471560) (lf 139104127639781) (lf 139104127639781)) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 878294296783290396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449468943) (lf 9297942725255005323292) (lf 7449468943) (lf 7449468943)) (node (lf 118211661586583) (lf 135802302988339) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 8707854071681992327180) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295474329) (lf 138551552737404) (lf 14295474329) (lf 14295474329)) (node (lf 12953526453) (lf 6862972508620426952734) (lf 12953526453) (lf 12953526453)) (node (lf 52232641437727) (lf 846754799298174990) (lf 52232641437727) (lf 52232641437727)) (node (lf 140204578824415) (lf 8707709964190497603610) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14832345243) (lf 1035953271707844708) (lf 14832345243) (lf 14832345243)) (node (lf 12953575611) (lf 9150611973642008690728) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 999920075568562268) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309861) (lf 8707863105269526151228) (lf 3309861) (lf 3309861))) (node (node (lf 95119098552453) (lf 1117002668952191000) (lf 95119098552453) (lf 95119098552453)) (node (lf 1794255) (lf 9298167915131978907694) (lf 1794255) (lf 1794255)) (node (lf 62129856897071) (lf 8707745983091911983112) (lf 62129856897071) (lf 62129856897071)) (lf 3162463)))) (node (node (node (node (lf 1138823) (lf 3244399) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 6862900449926877265948) (lf 11745419427) (lf 11745419427)) (node (lf 14966972615) (lf 8265096213702441074752) (lf 14966972615) (lf 14966972615)) (node (lf 9372022478413690945710) (lf 7231763265011608305676) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7379454317793297612932) (lf 783713205909569566) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 483379) (lf 1026930676673052700) (lf 483379) (lf 483379)) (node (lf 1549304248956256280) (lf 990866690986631176) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17114833147) (lf 8117306060842591354894) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671546515) (lf 1026922978950807610) (lf 10671546515) (lf 10671546515)) (node (lf 1126003273486450842) (lf 9298167906335885885470) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338141) (lf 846761396367941658) (lf 6510338141) (lf 6510338141)) (node (lf 1144052860462170336) (lf 1062934181703385114) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 122608365592731) (lf 8264843990133075312664) (lf 122608365592731) (lf 122608365592731)) (node (lf 680003) (lf 954865387127341114) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 7305541231908302716936) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 8191345269503022563398) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 828755251310133384) (lf 8412471988117571960860) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430150867) (lf 1080990367828803686) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 6936714439023520940044) (lf 2007251) (lf 2007251))) (node (node (lf 1216014783430770703) (lf 109964250382376) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16443220149) (lf 9371954881531346681884) (lf 16443220149) (lf 16443220149)) (node (lf 16846119067) (lf 1112519958971924488) (lf 16846119067) (lf 16846119067)) (node (lf 14020088513050675216444) (lf 8707745986390446866446) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 50031738740763) (lf 117661167542358) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115557187765) (lf 7084333443002902364200) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 882808893070671932) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 8191246171619522560036) (lf 3326217) (lf 3326217))) (node (node (lf 6510092317) (lf 7822176175558769311768) (lf 6510092317) (lf 6510092317)) (node (lf 8412670170696942895236) (lf 1135023665873649748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943843) (lf 6051225685288554807304) (lf 16040943843) (lf 16040943843)) (node (lf 3195205) (lf 1062971565098729566) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 864774700667502616) (lf 4764852231) (lf 4764852231)) (node (lf 129754989961380) (lf 1116987276057837596) (lf 129754989961380) (lf 129754989961380)) (node (lf 134705007206597) (lf 8855464099248444571744) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 8117450174931155845132) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269907) (lf 107215270019136) (lf 1269907) (lf 1269907)) (node (lf 2023591) (lf 900812295054360606) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 1112510063635562508) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664527037) (lf 8781713106670514438158) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4093878299) (lf 1008923973604081750) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808194401697964) (lf 7896161319033439420456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079493) (lf 1112518863486812228) (lf 134706081079493) (lf 134706081079493)) (node (lf 3277083) (lf 8707746011679214305340) (lf 3277083) (lf 3277083))) (node (node (lf 55528894308389) (lf 1080958478770372632) (lf 55528894308389) (lf 55528894308389)) (node (lf 110514274869385) (lf 7084387489496965791790) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 8781388844198808289288) (lf 132507057823917) (lf 132507057823917)) (lf 3342667))) (node (node (node (lf 1188972292462395396) (lf 109961632899100) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 104465350049934) (lf 900818891990007836) (lf 104465350049934) (lf 104465350049934)) (node (lf 1108003719927611542) (lf 1112466082901360648) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 8781650055176219508748) (lf 16443416757) (lf 16443416757))) (node (node (lf 12147990661) (lf 109964250431534) (lf 12147990661) (lf 12147990661)) (node (lf 12953526441) (lf 8412499010814847860766) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186910) (lf 882783600276701198) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 17114833137) (lf 8191237158922709663770) (lf 17114833137) (lf 17114833137))) (node (node (lf 12684861581) (lf 1135032459752079460) (lf 12684861581) (lf 12684861581)) (node (lf 12819325103) (lf 9150666016837537234984) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526567) (lf 1112518865097424988) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457321) (lf 8781713131959281877052) (lf 3457321) (lf 3457321))) (node (node (lf 99517413499013) (lf 8855392002071987912728) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925315) (lf 9298276001523035996206) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567834702) (lf 891787499989942280) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p37478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x449600a9124a25b10fc32b512b846e3fba891d123028d44a6024817301be0432893c023041544960118206a247003412850c982be4322890c53f0b95447e410873aa23b00fc2a4872ca2370e841e051198a46133a88bc237222b04bc0415113831e444629090cf825e071239cc725219e186a042c8350e72020e04280010105443e2299074a21b2dfc180910b85b20e5a880c739106a1e42835c3a1220213921f3c03f07ce13a4272815b089641aa881c3a12205442608c8b7ea20f1d1c86281caa20b3f54057510380a20f02880c45f08b243e2838c68f20e111fe287868f024a11fa87fc219050143f63df876886370a9c18d475b8eb621043b350fb861a287a3b7c7b90edd43e687a8406a0df1a3c83750f7a0661ac287ac5c10b7e195a879cb9d01662a12878c05500f943be1c781c6a1db0bdc1cb50eb841a0adc17150e984c62942873c26f0171439637c8514a1c718c4870c6f30c35437e33686e4a1bb1a9418d50db874e195a86cc521025e072a86bc26f05291ec642187b0a1ab0c041cb50d3a022203a868c13705c5433e134838b0529433629081c6a1970e841f1908e8f6720843d950c9861a0cea3a5c7b90e95431e156812b02094316410876ca1871e3c14a47818f0221043c650c190861fb285fc68f08fd42f62578514a17712bc37990b98a4e145285bc16d09a142d605280df207942be01b90aea167037c25d8152a16300dc05550af87d64292856c68f0d161462855c68f0d16143a854c2d30ca61612406c80d075d429e01b807ea08b4114083475f90421d7a36ac047013d1b2636486d50cad187e13f861ea03708bc80d50a5a13602aa851c6b902de17347ea80aca143173484fc8170fe5427615582a90065426e7ea85cca13308b40f05097806e08dc80c50958256070404f82290531424e35985cc8f2b1ffc3ca5091804e006405a508f80a211841dd48178ffe205a28bc3050271144e28b83f70a250c66090847c85870a9c1a382c30632013c0f780df0065423634c86830bf21baa842c2a72109422e0e78fd2a11302ec03e874d8e9a210439a508781561d0c421873700f91f7e3ef83f2a10b0e0418c50838e8a420603f9055906a1ce2498c27f044a1852454c40307f6145442f850e909f415442748a18e9e2046421881090d30fec21d80a10146026406a485f814a028c1bd81250349216642c8931115221a242cc8a110b2217a450c1c111410c4e14f813d062541fe14f8312a0fb0b3416481a490a32144427507b895606540a15079a0d202aa3dfc8430f7d41de7ec8740a0eb0e6c839c03f20d741ac0545071824a41be21f847ea0db0e6c055906b875a41a63a587b90f8d419e16e81a4a0cb1f3441a8750a0c7103c02f80ad1fba02ea3cec83d0f391eb642887ac90b306e442c48a9836a07044545061870a09fa2a9c52d0aa5417e1a4903aa0bb19e4086505b843a161a82cc1ab0561415e10c827ea0a70e1c30c45e1814217823d0c38320a51cc639887a085630a74158435b814a02840138017020e042c1ad8186a0ab214441b477f90521dfa829c0a5054e1aac190483b907a20ea450c1b7114117862f0826283571e6c41c41a7834e0b640d55051838a413e3a1904d90861da2825cf1302ba39d2415c5310acd202e414880a8e671ccc4158636a09314c42c3479b90921e6a3d1c7330f460b12403c851100d209e4148826a08f1a7c32b5045869e042a821c2a70d161aac32b5041854a0b0a81fc0a10052005c106820b06b2098a142c5ad0b990a0e14182d70509275e4f0849113ad40f625a8152a0770a9c352831ea0731a3c08e843f08f940de344866f140540d63258568a0670a9c18c43078d120c1a818c6770dc9407e344901e8ae31a3411085390b0915ae2b5863d0ae140be36b872909ca0c1e18386710d2940b633d8566a0570c14122480d8f8a1684397c72f101940a6806900f204f204c3e0c8350f8140963df88430fc9408e02683bc87b30e8c1ec50218c7619342334a0b823a04e2502c6f30a52186c200850e848f08742c4424384860b2c1234a03860e1a52500ca03140228142428a0aa03f0c2434a4b6ba03e2dac5b8848516c9407e80f8b67090e2d8280fc48b09222d7a501c9fb1406121c4fe49fb891612444fd501d844a14c42c2501b807a40660559017852640563a188430f1d404e314900ca02321043c0500f8736152401d83ae8e5b02ac3a2872d0f820eba806c5490b95402e3a3900990421fc2803c39b0aa201041d750058cea195a3c4c72f0f11400e2dc8406a0031f143bbc7ff0eed3ffe25b86569ffb05bc2684ffb8c5e16e42f3478390861e0a7fcc05f1fef09dc05e4ff5817a3f5e7eb87829fe712ec2034fd3807a3f4c0554ff1808208b47f7c05b00fd3fb62d9827104993fae020822f0a9a0792416c84910591f2642087c89fd318942e54fe78b5a172a7f2c78110821d027f1c05f01793f8605e8fdf87d609327eec7411fb721043a64fd990821d6a7ebc8430e9d3f5640b87ff0e913f4e0f287450eeb20d43ba4fd1898a199435f40e781ce03cc0194fcf8d1a08741714fcd87061aac18e4c6d8852032a0fec1ed03fa00ca5bfc30102712dee5bf8c6d0b362dea5bfc58d0b222dfa7e5c58d18853f2610e85849f8f163429685549f8b047423e4fc380e60f6a2bcc52d0af107de0f481f70065) (ReplayFast.packedGroup 6 0x470291bd16f0cae16f420352358a7e0eba919c3a1080d48c6114807ea45f01441de522d81c21122915c56322a5210e4218734821f0f248328fe28213043c00c8108a4531d3c913c7430155202e138880aa44b15642af83b322de13ac911c5d7080d488625e8656a43f17948aac6dd0d9645bc8aa8656a43b0dfc401512ba2564564858521b90861d0290cc5632331485e301881d103e1e0c3e68fed242b00241e452138da2195a908c6d70bc9211e3a487410f123f6c423520f807a073c0578fe51fd94836420874f0e8602b2905c6fb0e4948263a080aea40f014c2b1911aa40b1ca4393869f0df5202e31390968faf14c42c245558aaa1ffc3eb42c590160b12901cfe50499480603682e2a3ff10fc23e51fd8206082288ec415223947ee8c683aca35346a43f551f98952051a8e9c4a323a547de3e391f58e9602a28f9c7c90f7947c62a683aea3df1d1482a8feea3db0dfc89e51eb89fa47a63fe87cea3cf1f2439a51e5801202e28f1c049021947863e083aca3bf1bcc287411f823e048c01951dd9fb602ea8edc75f0ea602ea8ecc44b0759475e35985cea3ab073c12651d38a3a133a7f9c4251fe5474633d8568a39f01ac01951cd84de464c3a780bca3271e0c2d6826f23261ea28e5c1070cfa080417d9040a3931cd43e483c69feb09bc7fa90baa38b471412651c78fd6133a8e2c78b0fbd470e2008614a38309e412651bf89461f7a8dec42300e209a406551bb807e46e622983aca36f075401951b588ba195a8d9c5cd23630fc426851af8aba159432b51a99fb212a48d48142a35b128c3d451ab9fb212a40a391a9801e1e928d3c577079146961e491a38c06468641187d0a33f015c03e519d81be054a8cdc0370151466602884612235465e01f83aca32b11b44245193802209328a4c0570175451e21083d6a23b015c7fb50e584e22e42871c42300e2032a86ec26f017d42ee2d6826f049d1aae28a83838d560e0c18d507b84ee3f8a7e5c19520f6281600380ba93f716ac13b86049093017c1e34847817a002412648439fb621061378fe29013202441ec7f70d7d20d602b883384de02f2418c2a7228d20361cd880c905f046409c482987364472410c42514091cb61cd872c903710a48a446ed884a438a349c42521c91a1624b89fa8af31a142bc457b8d0a15ea1d6c39b07590ec61cd83b087570e6c1d543af87360eba340c6810d251a0e34186ec8dd31a0c37446eb8d061baa1e2c39d07890f2e1ce83ca87930e741e448058b1e3f2a157c29d055d0ace14e82b2878f0e741e34803854e43723ecc42521751ee641e87d88eb320f43ac47b78f721eda3c5c7b90f151de63dc87788ec71ee43b147578f721d5a3d4c8430f511dce42187728fff20a440247f79092211a3f4c84910051ebe42487ae8f6b1ffc3da4115904204523f3c8210fd11f8641a87e68f9b20d43e6443d908210f23d2c8410f49004e42080128fbb210440d47db90821fda31bc8330c6d1f6641786368faf20c431b443d8fc210f21f9c7db07e51f563ec83f28f531f5c1f947a78fba0fca3d2c7d507e50b163d482c48eb31e9c162472b8f4a0b1208ac7590229004e3958012a323029405181a69fc7103c7f150a9808e0ef2846c3732119416e346905a8633111418c50498d1a412281ec0a52079280e3448a02a03b1a3480e42478d1a091a0aac0a502a90546052815082af02940ab4159814a05621edc3a307b50f561d183d498db028c63640cb8146032a7e1c3a31f850c861538320863f0a9c18f46fb8d161bea0a9c0a502a511261d28448816b028405a46958d121a522c3c68d0b0d162e346858a8b071a342c14fc98d1a3f222c2c68d0b091626346858887af0e8c1eb453d874e14f21dcc3a107710efe1d083be877b0e841de41db8552076a7e2c68f1f8911ee347847a89071a3c241447d8d1e11f2240c68f09010f061d083c08c93192485450238742408a8c7c44b09cd1ff641087fca31b1efc39b43c180a6117c2b283c0a3171084203516f896645ba8c4c46d07e60f1c3eb88430f95461e1fb84e690471ffc4115185809e082a396c03f0aa21cb2033c06700d20b8a8c1c4a109c946061d7917fa04e172a8bece4f0a92395a8bdc48900f9423e1d0908e8e7f1ee439f51798d721342853c05b214d45de0978523039520b602d914284230b1431b882d0f490826108801b041145d633a86e4a2e711042605171832e0b8a8b7c4b10cad45b60068146a2d700fc3965169800a002403d5167a13e173a8b2c01d080d1eee3c487608f570b143dd87aaa1bf1c9486f8726a2c705143aec8430eb9447e041876da23e1db28b0c2ff072d457e268904d83961fb682687ec979b2af40598bcca2bb098c10843bb87420eea778cef11c5e05847294ef182ba05ac778515b846e020a8acc7370e87210c3a1515783f2090a8aac3a5080d454e1d08053077944ae01b912aa16702948594fcd854e3f323f8c7f110421f0a8a8c4af09cd453e35c85cca29b00dc11b80ab202a0a628a5d0150529452637a827d0c35451e86e84e8a2770dec89d81ac863b0a9c1c0831ca28b1d0c4218737228704bc03e514182d2057c0b68e34a27f42fc289513d854e0c7289dc2cd072d44e632b90f5074e101a89bc12b055a042a89ad0c5038544ce0bb84e8a2630e3c14a47978f721e5a897c2b7040d)) (q (ReplayFast.packedGroup 6 0x3102836c03f20d94f7e20083f727bb1a343458614989b015c03f4c4980e60f62623c04f0209280620083f70e121c6430a468594021a14623848d09123132623cc490926316a342c4950d0a123c623533d809e042408382a526794f6e033809ea7b34f649ed8c3b0b3a310a9edc59b0b3e30f29eccb5b16ba16645ab53d78e8202aa9eac41b0c6210ea9e9c6250b994f460c48510a62f4c5c3a353cf940a050a9e6c1650952050a9e5d00b099d4f2625481612231479613782950f1e1e343c18fdb23ca4bf296dc27725b54f1e0ae80aca78b00fc9bc509ba13602ba269c7f109a51ede3db87f4a78709e47aa53c1881611b496253bf875a1fc426753bd826e0ad408253bb8e921d54055800101754ee62d68250a76f16b47a953b580b60f1a9d9c165276300fc05453af843209020aac4bb02a94eb635086a3080d4eae184813886e70dcc37553a9802a008c10753a784e2093a9d2d037060e0efa9d1c7270e4a19b45015361807a152c9b0516b873645aa83fc69d20fd4e8634c86ea8297052c18e539fa73e2d745ac858f16ad4e7e9cf859d0b2e30e29cfcc410b2230f29cec5b90bd14e6e0ca84ab268602ea9ccc4af084a101a9cbc03d01554e5600080a8a6d70e749b553938b421cbc3e8539187121bea90fc5b90bc91e7e2dc921f080d1dfe3bf879ea5db4bb48ce538f8de61c9a9c6c4af26c94e2e20085e6a71312d427353878802139a9c2c52723bd4e0e024818101694e0623291b4a6ff12ec9bec17323394dee01b937982d602a29bbc4b502ad477e21291dea3bb477439a537582ca4dce25484cea6e30fcc80484cca48f17b42f386a1248d4b8e8e984a325c54dbe2de85bb08be116432b536d831a02ea3bcc77910314dae8d385ab0fa94da636b84e4a6cf073c0f25365884e14429b1c8110b954d862e58fd501554d7e0d88294a6bb3f6c3c6535b84de3f6c80892f726b3002497e530587464c128c0c39b0a9218a48c053578f7a4d567ed931aa6a712ec0d65351840204229a7c057269b42ec13787890eaa02e29a5c03b23714d262078ff4a68f1d3c3df83aca68b16e430d53438eae1f7a9a0c28d16dd42ce0ce90b2a67f0fdc064919ca39701348e553098cfa4c2299ec0dd05c54cee004807ea673001c8a14ff180763fc2954c26925514cde18d86ad080d40a63149028a66b114c97a53338256042a98cc7a526314cc601c91c8a65f11b427e532d80824ca2930c04124c14be62d687df0ec61e2c97c5001a0020792995c03b2653114c993d1190fe20eb2989c73f00fd3fc69898ff0a64b14c432b53238eba1e0c97cd2f902854c8625c84b725c94c7e020855107614c762549118a637017c20780ba8fab1f343ea53198fd6446298bd00922314c5688c87eb0fde3f643e0814300060eb2989c7370aa21efc1d753118a420644987c41300be11b4986c4fd10024c2e3ab927ea397037c89491cb01694c261009040a5af04bc96b530789fa11a41eb5305884243e2981c277017d4c06137824aa5ff09bc97ec5ad04994bee0ab927302a54bd697a83aca5f3003412652f7882a3fda97ac7f123a54bce1768680a5e30b7414052ef89d2139c33b86a10cad4bb61c08156a5d71f9c3e752e98eda0712943c1910a3e4a1a973c4bf097a4b962ac855f0cad4b8e80483f2a5c320447f452dfa3a649fc96ec7570fe94b6e0c68415017e180c4118754a5b306348a452d780ae4a2288cc45322314b56110853903b54b4e2a88fe8a5a30f7c84752cf808611848cc8107021a19f409b9040a59b04942404fe98b563fa2812c3ad204a126a8e3c4a92542147c7ec91c6a59716b480952c989564b1e20887a4a58b0574255818f09fa1fe43fd875d0f9a050c00383c6a58712fc1bf831aa583025c106525b82d6496a95fc27b04fa0b8a95ec45b24914aee24481c4a57306840d182e2a56f111485f52b585122cd2959c1772563037c0ab52aba55620b28e4c82d00b6102c23691c8a55f101c0ab86ad06354ab625784e4a5571cdc3a1919a88eb11d422452a98312032a953c0e108e61122952c1f300654a8e16481a8a543063c2558142a53f16cc126529d80da01bc17151a7881a469a8b8c19b22e149de06f927723394a6e9248406a4ef055c0cd9276a5330e0c28c5297895206340a1875b03894a5602b9144a3b712a40c691db0285496e1ce925aa35b46b43a7529380460832948d0f51fe54a3e2d682511fca02b2946d15910594a2e7eb80bea4bf0e8c92f528983221484943d27f038a4a168628752a5071cd47ed927ea50301d4171527f8826064405d521f874e487a93ec05f081e06340ae8fdd81763f74054527b8dba118c27552798b723fce0528ff2a4ef200c275527589d6055c939c381100549c69168656a4df08c47f7526d85f604e28cfc12f233d49ae01f854924d3492c0545267809202d2932c26f039e3f82108c30f06220842931c259009602d2930cfeb0eee1f148f8525f8b72462a92ec46d24a1496e2299072a4b3104c0ca80bea4af029406f810503d600ca92ac1050cfe041a929c6a50639422e117908aa4a310342bb83c4a49f00fc2a6924d8156492e83483aea49316f4923c5bb0cad491601f921a9fc748a47f15243820a041c920c67f208148fe1e482690ae6186290dd21b015548f63e687eea4771e54149523988da0f1a8e0c5b3039e) (q (ReplayFast.packedGroup 6 0x537633082aea9b70bdca6cc6792081535e08c81a4a9ab17e434e83728d071a64341437f86fe0c82a69c37f0c354a2e0508029002e098c1074929814a0d2c81d491982c251ca485c91912160ccc494516da0223f64127824b07e245b28e0c41525164702a41c415290553463659462a8cf12a4a3390770159217e05280a3034e100c1fd885f0e2e1c0c28754cf88060294050818702061392a66c69d0d05532e1a68262a99314fc93454c78b3649a2339c673298d02ee05d8142a98f0bf434a54c585fa19cc820523f881e48faa5bc35909d5528e3d9874681770fa405d489da3222272a48d05500f5522e0ae818d10e551ee37185e897db0e8c1d29418886752446fb863101a20a0c3188f9d292237dc0688ebf04ee528c7cc947b0c4210cc7c38ff90eaa208ca5b4433886e10cca488df700d60f5c1ec83a30c623e740688ebf04ee528c0698e6508723e64a3d86211aba357c5f685210a463e547c78473095e16cc96d86031e06207441280a50e861d5c20380bd017e14dc000818925de522c0be8f5e97db10dca488df70c623e740688ebf04ee10e45f654c38532405680a80aca98319c480f5065a0ca469aa5fc757100152f6254830d028e1eec9d354bb817e4d7414a532f89464cbaa5cc16b015952de2d9860285df0a4c1778294a96b0614a4d54b382de02b2a50c1cf1fd95246a488271294152467cc82372922188414946e18dc2195a85cc4af083242e2a58c18913ed044606c8111028552960388032a9231e3c3a1949121623992a45d48b015d524e0e78250a923529478180cf1d7e524c79c804b0c623e7488e82770eaa1e54a48949582e602d2a49d4a1007208b40678ebf00ae188488e82770eaa1d443a9879520aa431414b807b038206d4a499494a957447413b94aaa94b033c75f94a5223a5282a03c413280d5296a528f5f019e3afc3aa87950c420e3c3188f9d1f3209dc11b8296a1cf063487354af84de52b641994aba6ba0a4aa4dc04b293552a632b90f5074e4e62a53c26f0525439e02b90e6a94b05fc0678ebf031a528c8a487550f2a525602480cf1d7e18c405a8f9d04ee5252a51c415294318c47ce549f8336037c957549d871e05b48bb549b84aa02d29d3c5b3274d5266182823ea92f415488a54958c425244149822d1e71524e0ad90ef02fe3d7aa48c62104aa44c47af5483a90602f2a47c05f234d46ae18685b32355523609581caa917056c0b1816f1e0642d47c7548982b602b2a43c3ff0065521692a8467020d449e00a9126a9071d544118604a903008c2b883d8a4df00e493743c9881a0f228d1c40d23460f22a3fc60328fb1e2c412547b8ae615dc7c39479882e0f84a3bc06b07b151d629885828103479c0405017895206340a24ff78e6a3f6c7fb4fef80b63fbc8f391a687df405c05643ed87da003c1f78147061a1d843c48250828f0c340b38146a8e706340e387690ece1d747ed80bf01720fa40038142a8e305b4877546f8576081aa36c175216551ae11d81d5040d51a606e81350215519e0b28142a8cb402c05654638ac2156c32b42b385da0acaa30c41707c9517e35c85ab213515ee109852d0af5517621480710afa0f62a2dc02f02ad21262078848a8b316b481445b18b5616c42aa523f80be3f6c3e4923f0179515e2d6830d07e61e9c3af8789028e00349dc5455871e0a62985d19500be4c2c3e951eb80b611b48f583c6a8a712a40b08142a8a305b428f84a322f14f460b480aea60f128c3ed8fdb0a3e49fc0c88055260d21263e48fdb00be212405d846927a1513e20085d509d50f2602d83c8a89b08b403f544b8ab2157c8b784e4a31f056c8c75449806e05ac95547f1875a1fc4266544782d64caaa22c12508f9510e09789bca8830f741dd543f89a250f68fa87f4a87714a4319843aa7974f2c05754398fde1f041d55437a0ee02a2a1ac6d90bd950ce257852726d150c60b5942fa79602b2940c6990dd101ce0399280a71305ec9c4542d833a0562a15c1190a2150a61868a8aa84f013488d5425805a006c0854bb9979612545dc54238076467aa10c0b304c5507e18d8156a3170e8c8c5541d82ba4ec2a0dc07108460f5aa0cc11d217d505e16c82c9027150560698e58a5270054949508780ae00dc8435413809e042ca08c02d0419503e234940d881e2122a05c277052550260428744a80f06548a4540583060422a01d4031d363a8c2a48ea4a807500c2a685511db5500e75f854b1d79500607d80eb00654f8623e8684a3bb07541fe8403008a01a40194b95a35e2d76029911a949b2e545ae8a4d064a29425aecb95064e0cac5cb4b59a7c22d742c98b589763015c8ee807e972b293c5ca833117392e6ea008bb117360c945d35401a8022e741968b96a8030ca41998b94a7ff3b1c0ca8f0a8237046c08b8032a7fb00ec03e53fb807e02aa9fcccf300ae323a8f1c2a50556478a9fbc6db09d94fd61178b749f973f647ed84131f954fce316939ca4d300fc93453f1824200ca9f7c57d07b530ae72485511d0127de02b80b893e327c461589f3091627da615c48f091a30da4f8cc2b13e2125c61853ed8e6218da9f5c2c70d293f0e02f840f018130462be8fc2866f0cdc1958c10a7d308dc1178ddca7cf100431685e4a5e7198497953e58cce0cdc15886c327c71cc44264ac78b2e2b1a9f0c59f0b2a) (ReplayFast.packedGroup 6 0x25e267bc1cf253d33c60b591d2994f179420084e4992710349da4c7789561e92150c4a30b664b1a14fc05b234d0a76255818f02890a6e15282a706c9078615582a702ad004e009953526020a8401f952d015633dc3a482570eee33c47f58d0e802710740f082a3053e0a8401f839b01561d243a087450f121ed47ec80130f820154a97824b2a160fc413480cb0312052414e9235083a028ca7a829b18ee347c6a684b50c5e1e7a14ec29f2a5e0fc4a9a803f01561d047ec82a307360a840098055083a1d243c4824b04d2032c0c4814901a21ddc0f08257053a05f4649429d990a0a7468e4c9383c21b8ca9785a9096a41e42748c8d887217920f0c03f01561d143e087490f6a07846a180d1269653d464941e1807e0e6c15082a32a6a02ac3a0801300aa1d1c86287db0e921e243bb841d053e095ca9b90772a5e3fb412583eb07e216a413480d1019606240f0819d2a760a7464241e184d2078414e8d3b1a6218bc28f953d0c3507860b58c8d194e078428f8289038d54de01f80ab0e921ddc694829d2a6d54f63738500aa5b00fca9654a3815e528c19c553b9a5241dc68e5535aa7654d431985e6a0f314fc3719078aa7714fc8b5553981be05d402782bb021954de0688c9eaa6b16a4a975533897e488283cc03f29e6112c83c83b0aa63067485a552f853e0a847f2c03f1fc9527e05190b502ee527a6a1c03f1a8654b6a7a94a3015554ae00e8031040d54a61fc85eaaa4f19f482055258c76192c2b655238d1e0494171552186a20822a8fc6750ad954760b59268aa371acc2f64477824211da4bcc04112f146ae0b391aaa737104c9cd51db82c2476a92bc04f24ad4a5e0b09296a58b102c96251c184f24702a33c16528cd47ae20591eaa617103c98551cba396509a9a4c05f2691471e0b091c6aa3300ec8a149fb8c4a27ea14ec039053921b6176886c828f12a40a3501782c2405a1f6c01107d946562079194a7a300dc9e853bd80864ef28f8c04123e110f601c91f0873f0e7c21e48218c622082a42c53b29091e662c68798a8d3010ca34546b808a51aaa8bc36d0d0553361b894cc8af716442bd42b38cc20acaa1dc41928754fbe21093ee9823108460855158ce21a529d5c11d275541fe1b8907ea2ff45fc1d754db86a2536aa89c04d0775544608e906e86331a3c18c550f8ae651e2a86c2bb0411542e14f82a10b660942a84c3a3080d3f960558fe504a1541e08c81acaa0b1b5c2745301807e4c047f280aaaa071b8ca7955018c4a180aa7fc4a309f9521635685c2a62f05ac8fcd317278911de08e8477290941de0b293b320ee0a8c14f91f8a0a7414c30a4fc98a623f22a37c04f28dd463e8cb918f276153f631985e8a9f7013405a50b582ee42d2a7cc3df215142661f190a8853b0a8414e909883c30a8414e803d03c153d614f829d02d253d2a7bc6290b9553d61c78338a6030a7c1509300a7fb016c9fe54f3896a05f427554f18a4a20c2832c52108da102c27e4ff980be103c8328ff8a9df00fc91354ed882e0f5a8bdc41f080d0f1e8bd83c6a9d7114c8e954e9a81202aaa73c0e90065539626c8406a9c7112c83654e180ae49faa6fc4a309a153761389096a9ab05ac88754cb880e436e1d290daa62708dc986d4970e894b062dc82590c5e179a941c0572506450a48fc237123e403a93ac18101be12d493a937ca4cb1ccc422523984b217aa90ec173216547be1f885caa1f30e8422c84d721f146de29f9152a28314fc7f4503f9fd214fc917503b873a128c20587a4a0031b9c30a4fe180b6184a778c413260d260621d84df0bd125fe02383df077525e680083ae80ff08b402b803900fd25ae0c884130a3e128c986495981be056249ac037233d01fe03f89318e6a3f6c39b878324c924a61378fe0923f4c4c3e34913887e11ea480c4a3258d23ae2d586230b95231e8f780aa915b14fc8cc488d8c523f9a30ec34b2439185e30e83f90c2d21b6a6e81ab25e5217e06f8150909b0e8c03a91b68c27102c91c46118c22184c20346bf8d361afa3d0d1411de11e6610a85f70af11cc632e859d07f70bcc3404387880a0fec051893105050b9e15d820e84cb0d4c086413d90be04f448f88eb0f422604494897f0d320284131826106460d041a381dd126a244c1b682e70cce0abc3cc873110a221349d086bd04ca18944bc413d90be04f449a838711d60284a654387827a24d442f80a10052005c01380a311d6098c1308353041a035404b8104827b23ac42f80a1027a25e4131826104cb02840148017014610e406a896b037e0704446886d06ae4b0209ec85f04ca04f21b5c65b0b3e1a02132c6210616028401480170146098c130826506d60d5c106828d12020e1c82b426581420994130436b87160d8414781f5118d099605080a301aa0fec81f8701013610ea09ec62106d60e2c42f80a107f6028c4c0903b10a61e6c3d78265111a0c9c83f813d01aa098445691910a521c9421d809b207d099642f80a104ca25ac4ac897f0652098c1ab891305ce4a2e33382b092b30d7427094de84cb0e2c42f80a10a361c941ae826529be4a2c27180f512b2124c436503b8d3a0dac05194d50dd624042f7828290bf029420286330bca1b6481d891f0dae217c49a94df814a02840c3888d064e3bc242fc4050c66179438b896b10be22b443481b710d9)))) (q (q (ReplayFast.packedGroup 6 0x598625785272cc1599e08c81a8accb15b433e867b2849598e37195f6acc31b5cafc565f8a0a11f2370c6db2bed1b3e36786e0acbb18f42e1565b82d605a4756565988b60384083558f8576563ab2bc16b02ba371a5accb59188630fc2cb8b5aab1f013cac756558cf6119c328856c828b05040a2800d07e20942b29c6b3255959460ae81691ded593e9a98156ac130d5c085518fac1214943a087bd231d59362079088a68f112c9a34a05831a2814a29564b82d205ac7b8558f875e0eb429f844b2b1d592629295fea9db01ac1f094ecac8f001c30945558b6e1552b22d4c909d154261869642a8c35184a8483e4ac1310642929608a4e349ec27586cb24e1590e1f483eb224559061858958ac7f340c6828656ac7b100427556058b665812b1dc03f2c734a54054563788264222a64c15b299145462929150ac6b057478a5633881e104c7b25631831a514a1a4c349021958be3e3873f228558b637185ea8c8f191c2334d3b8dc634eab15c191263558a61be861aa4ef112c93b562782ea4672b12c18902ea588e250919cac0b00fcb025621854a0aa4103554382d205ac6f250eb84624d9a011c04f2af2008c03690eaa4e742d491a92732a85587e359833cabb70a94aed561d825e4222b0dc30d277200340a0561989c61b92b0bc5ab0a92188c8bf56158d6657e2adfd5bf2695584e20987a4ac2332cc65782e2a113015c844560f8d16185ab06c02d00360432b05c4a31bcd58262578848a49b14fc92656078d121a2c3935605882a09e4423c8470155580ea998158a6b302ac3a487410f123f6c9ac56018ea21f348ca5359a6b202f268fc03f08a605bc68f545f82de517aadfd5bf0f794826186816322da4822affc7430f7e463aafec52b27a957ee03883d6a66757740c79332abf300fc27284e90896056c68f49f393ea10e44f955f7896a05f427455f58d661314394838b0395542e15d950a9f5f0f847d7527782ee12d493b43c780b60f1aaa1c1772a854ab629292acaba3574423e55f3845a50249cb55f18a42559a95dc485257557be0ae81c4abdb100422490f4a9bf147ca6f55eb861a45b2af4c6f30e71579e18582691a9b12ec6a655ab830613b29fbc18327ed40362d586232019037606e95aaabcb102c63b4fef846e3fbaa1bc15d286e5772af1c74b272d57861d381d70065577e25a8158abbb057495045f38be613ea427c84f0dd516c619482948b5f16bc2d855db85ee0b8aaecc45309a64d2aaebc0e108cd575618693a6aba700348e255d1887e041aae7c469031253faae6c2b70211572e8698e0cab931ae42e855c784e216cc0e791c49a1f153468755c58d72059c26855c384c651aaae0c379050156fe3e48fe0ab7b16ac48055478d72551aaddc189216956b621f8fc502091d6e0af95ad0eb6557aac8c6252b21413628f945102da4132adcc67b08cd4cee2d5840d0f491ea62d5840d0f5125e601d90070aa208b43e389790e7e4ceaadbc4a926551ede3db833ca12705ec25a909309d556d637995b4a9531b1c36994a8ab6b470c8ef55b38d5a0c7aad8c58107b556be0af95ad861a0a72ad5c0df035156a63df934aab4f060427355a58f8e1cfc88a4a0b8632043408382fb1415568e0eb853cab4306240e4559f84e254baacec2290419566e186815f150956660af81caab2f031c30b51b38d7205b48d95595841a00b40865593871e56461388294ab1f0434016820ea56305cc958558d9cae54e471c5333838a035c999558b89464192aa7d54f200d5626aa687c4aa9f553c3e250d38c52434aab2c38f02be555424981c2826f04dcab25551a00e55443e2558780063f64a2955858f8a560e40b92caa64f114c2548161264d4bc616c92f0ab03404497e557f86f60d4c1cb557d8de6149c393557b839a4bf2abcc2a505520832abbc2cd048155d615582a5021555ce0019452835706ac15955718b521732ab7c2a505521904329856704191cae021813501ba041a136c577276908f611e823b05c509ae135826d0e5555b62318656aad705d40ab55698a7e3f9aab3c46d09f9559615b8c46aac71f248d3556184e22fbaaafc18f2aa955760c184e6aab716b48ea50d38a9216b4869800522fd4c5622984a902c24c52a2bc4a902ce515aaacc8171fcd434e96590d325f94ed62d993b4a25f011411e912ea37b0a540c491bcaaaf0aeca02555582be43baaa9c27d21c5350e2118d42aaa30104aa7c5512a9b205c2d695491fcd552e18c8032aa931e243bb936705164752aa2c4a92a89551e0e587ed09a918161388604a96f44a40b984b5270652dc93a553baa761742aa2c161099d55062d69541293d550e25a84eaa9eb09c4a7a5541a1a64752a9fc15f061a4e9c3dd829caa7b205c2e744fd831e12ac27e553baa6e0a62850d4510d724282a9bc8110f1d54d60af9456aa5f0e3c0af830d052a45b43c6552d871e0c345ef550b81be05d462354f599ee434c969495989762562a4fc5510b95513e9778406a76b09c4301530186f60e5a963c17310bd4ace0b6851f28a21fb487752a582d2071a94fc4b5293d48d625a92b280cb019403883e4a4630814952512780aa48c4893507992b2061a83bc4a902ca13426a6c19d18da00840ac4d438d1a1a3c03883da9a7717b4a2785ea9a6310fc2334d1f815e41a41d64d1d8952128c6e44d0f839e) (ReplayFast.packedGroup 6 0x112c678407d819e39243cf8f4d08223d541f380710746028c13d807d283651740ed80d11bb642c43a287c12bfa3d1c18c934b0066014479b407d81b23d4c0678e4904d20f9c1f58d331a6e0f841ee8ddb1e6e00dc858916b20da1d243a2854f0a86113c229878920aa3d1c97e824f00120744185807d246a04b409982111dcd25fea7c91d112fd1e7ea548f470f3e0f9c20483e9019e03447248ddb02d642bc294843aa9531e7c1f380d91ea6028c20483eb1a7234d42578525019e034421d8e491bb60f7401b80ab1e6e1d2483695f9102e112c35992a727a652a47aa50af87ba4cac79b479f8c4203647a983eb07d2033c06884371c92376c8588749102e172c29f879f1e8e511c9178f368f3f18840688ddb01b23d4c0678e49215e1accb7e92ac87cf3d0406780d11c925a5c6ed40d98146102469c8d3501b23d04205840d019e3d347aa8e490b7218bc0688ddb28923d1c25796df2dda14943cf951f1e6e178c1f340d9ae023d342088f550c5e028c92f85b907d234e469a80cf01a239246ed80d91dce12d425e84bf1e8e05ac9bd87472012537c35985e525ca5beab81d0c522ed5c0631980cf1c920e8c05184091a7234d4b808f47095e101c2dd852508760f7479b906d07ce112c36e92a7246d5c060678e4902d6443c79b96ff87ba50eab7dd1191e6d5a6e29284af0dc657ae0c184e884d709acb7f53399e8e448e37192ac84d7028cb7d80cf1c924f44891874520aa4ce206cd3d10646033c72496fb0b8a028c6998d37031e12acaf5829d2542003400180db01b2448c3a487450e8e1e243e090c520125a6c7a3851f099e13440e3869b0cca0e4435e884b0fee1ee413585b504995a6e0518d391a6a5a6c2958f3723b24fda891cd391a6a4ec48918f372d363d1aaf5d6fb1fb21d9c06891131bb54f4679580cf1c925bec1c793d10e821d143a39055218a5bfc01b812f105a070c7a0818921c609a4af553d1a7a25bfe0688ddaacd759ac27456fd889611848368f36adf70574b7cc0cf1c915bde0bc949a8a73088429c8586adeb063498d53b3815a1d243a38817201246c68d885ce8693060c06f8349246949c602181070e564adc938445182ca0e6c9d9907308a249a204ac11d079e04e495b8587011e025411080328eff0abc3bf8238a83f10dc2f4423d81be04dc05286472de640840228067283e03f409a82e3047a075410680330cf6436aa0fc0df20424954a8584670882507a323c6390c8d5bce32a864108cd5bc62b1909885cf013c17356ef8b7614f2838c4af23be41c43ec56ed87424e62105c56300a6082ab75c6d727e5448e0b280a88f17015c0c691db000642223b1c7630f16448ab74c07108460f62b70c2d3058e0914b7056e78c82195415282ab08ce0432b72c0051fd95b8e21290e09a1f08bc68756e185520a940258259040d529605182a905560e8ca5256df8b724e62b6ec2d3058e091415482a50ac60832b6dc6d904b91e067f682710f020a4ab6cc05304195b3613896ccadaf095c1af56d582ba4832b69c6fb0e3d5b46049808d00655b3e22687b8ad9b09bc68c56c580a6095cb62554184de5502b5bc2c705aa0a9415596b6ad9702cc50e555b9fae556a4cdc99b036e06bc54a499b93da06cc4cd535da6ba44c2b64c04d04b25b12b63c46123c55afe05083a1009a4272aefc2a70556577a9a9c1832d7d078616882d5054e0aac0a8935303c14d569aa8740ad8b0aa41528563041d405e1869016ad87014401956c18d661342b5fc6e30535473e15482ab0746473ab5ec4ab23d5478e0c091e2ad5f0e8c03596ae95332a641968a84ad6305f4b5856bb858e0b5409c56b98116024484e56b782720412b5ac25b01695ace0438138ad6312d40f056af80864272b56cfd9028d5aae08382fb02195aa692386dd0bd9582e8078e74aa9701c421183a30146552aafdd60b1bc9003e0ae800eaa9757eca40954aad4f05a40ae8eeca3af14fc8eb84e4ad4b1d049e252e9a5d2020a964c7670389003e7ec92c9001e4a828d5cfd92a1246aaab5c0df062e55aab42c16d2d095a8e2259538940f14dc2c249e593ca17dc50345af8e8e402429184d488a31d0433484510b5e1e92b0bc30b20f1558eb0b900d0002558c40756a1848e51d42b8820aad3f037c0c3569d82ba3bf2b4dc3a103061b8c847846123324894b4cc3f709d55a5e01b928da51a02aab4ac031290a101ab49c7452d234154a8c568f833a032ab46c78925f94d9625d819d26c95a2e36b8ca6ad131f3c3fe84faad0f12ec0ce8152a72706744ac536b81be55aa3eac40d26d50f263ea8fe0846315dc31182310a964e4c1e4408180b608c404091a6ad0b1ae426a56838a66170ab3fc63f08f9316e2368c5aa42b59fc055481f8b561034301881d103e1e0c3e6921525f95a06924962cacff000430945a589161692b3ec53f26cd59ee01e80aea8ff14842368c56900313f43b1880099ef16cca3f8cf6acf311b483291e924a12f462a58bd0acef235c0ef88ecaceb047424056478682055a3fdc46d031e13f4255815f0f771fe43fd875d0f9a591c0a141418f760502a8fc3a707fe17a4a8f85e697ab057c72b4bd197a22cdc2cb8bd4ace717a42f685bb0ad959c629093c0ac6b05acb1a566f82ba3c5ab36c119248559ae36586dd0bb6532a6c9cd911b260b8ab34c46d0789)) (q (ReplayFast.packedGroup 6 0xb5432a847c9bb7397402f8e1e985702f4615429d807e47dc1d840d98a96390205ec5490a9a392a03ed0dd1e6e036472480bd1e9a3cac77384ab031e01f47a3908f01a60f746ed852123d63d0203ec29d0ea602f47a68f2b1dce063c06c8e4900fa033c751914927850a76795829d1dcd3cae06c8e4921ba3cdc05e8f4d00fa05cc06994fb019e376c75181912292015c3a990c51ea63cac7a34f5388c252da795c0bd1e9a064406c8e4900fa128c28f94711e56096c8e68f52853b058405e8f4d031e147c25180d91c9201243af90c52012514c14e81c5038e133ca6f80d702560ca4225945b020d437606c8e49017a3d3403e80d3019e376c75181912292015cb48875081b3487486e8f4701b23cdc3a287c12375487606c93fb1e6d036606c8ea3017a3d34968921d07ba3d048ca92270f95487686e8f4701b23a8c05e8f4d00a24872968d0dd1e8e036475180bd1e9a00d401b8ddb07c648761dd844b207d437686e803f006e592479b50dd817a3d3406c8ea30322489c03e8c778e9e4372135c07901a903661358f3701a2376c01b80bd1e9a47247a083dd01561d1c80480d884d703446ed80bd1e9a09ac0b58f4702ba3b9c91a90b50616062401b80ab0e8e43143a290550e921e2409785212a3244540e480090512092a135c0bd1e9a4ec43a3900904d653ac7a3426ba7621d047ec839b01a2376c01b80bd1e9a01f4968921d0a3647a47738c770a3647a477380bd1e9a4a8413593b6a43b14ac96893b10e8e431490e52d1889641d290ec0bd1e9a47a4773955f27ee3caa8f4c4b502ee139a891c60f044a281a81fccf102d64b7c3fa8001202f1d2c9bc4f55897e55aa69cc61323d2419269ac04701be05dc23092cf06930d24a794d338a7e509a502d42729f6178c27545438afa4742228c04721520eec33d813f8a6615a205ec0bd1c92522413784511ea602f4724807d01a6376c02b88330e9e1d443c1905525fa00148a140bd827e376c2288f5300fa034475180bd140a3cda05ec13f1bb60344751845100fa011c1f19099077619ec2b4853128f23d0402f8d33017a1d3c3a1854325a134ce09f8ddb01a209bc7514a05adf20f1e1379358827f029c03e8079216200dc3a487410e8a1d1c3a587b50f9241543e090c5140a3cdc1cd8419269641b47a3844b078e12bc29292ad09ce55747a086b302b605dc79580d507463b9cab2838f0146101c19d85a9027e1f7a502c4511ea642c43a29055006e34d43a48817042240fc7aa4451a43a3b9c6998f4708a23cdc80b874520aa1d047ec8fdb00fa281475180d1019e376c7248037287634d61ee882d1e8134ce90e8ee7202e1d047ed807d1a663a8c0c690dc9a6712bc2288f37083248747738d391a6a028c919936f22464f42228d6f9243a3b9c80b87450f8211447aa85b90c5e34cc75193d1075e14fc36c85e49a6711447aa862f0832487477390170e823f647ed807d1a66376c50296f51e8e3d042928d3787c210ea699d0170e823f6c03e883488a3405c3a08fdb243a3b9cb808ddb0e8a1f0403e8d331a6e5bf422592d91d464f440678e4908a24ce2b80c07d01a23a8c0c69302adf300fcb7c56fda32e0eb4b7cce4900764f0e0698dda82ab41e40aa521d8976029480b87411fb64874a3696271d460624b7c521d8976029480b87411fb6487475196f903124df4724841927855be603e80bf263609e47a0925f1ea94f0e90e8ea31e56405c3a48789216a25647a3830b2df216a42dc93c3049d487679590170e921e242139531243a4e4c7a38e4906165be42d485b9049e09c47aa56f9897602949198d1f1e6d45ee25d80a5074645ea938cfd704a5405e80b8e4924e24b46a5c8f46a02f405c9388f470006000403e92d11dce476ca44c0cf1d45516e0bf8f2aa5a3405c01a949524e23d1c80b80030002001403e94b91c9202cc9688ea323b609bc4198ee70e9e12ec3c18fed049609347aa830b0b52516c7f952d1a4e23d1ca5c96f8a4e3405c69c8d35095e5c0479b96fd1c9200dc6ed8461211e466496880990ab252249385701807e5bf47245649a196376a933c25b24cd405e03e80ab1c92033c0698ea31bb65bf47a380492c9202d40bf81731e563b9c80b92d8ac935bf47a3964901a6376c0678ea300ae01f412d8f2b10660e3cb818752ac9305b4b24825b1e555bf620c8d391a6a5bee25785252cd702849c181812cd55bb67ed92f6ac93056c933555d8a4a5572228c4a908a158be32b845d089153e600a80750fae0ef280bc74f0eba405aa54c5ab0c4a453aa23c62522614c960ce8514a22312dc25c8401084a1bcc31693f30bce18543689324a15f4d2c01d80572c5d1e7e29f91028a8702ac01f908f1e6d0f9e12d81338db24fca03ec07d1d4610547aa813308263d34108c52927a904ce03e8ea3081e3d042098f4d07c20f746ed8f3700ae00ec0998e4922861cdc3df934b075a3d1c22584af0a4a569a099c07d1d46103c7a083e11bb60f7479b803b00ae104c7a683e92286511c39b8f47095e592203ec3e907ce1e7c7a680cf1c9201f406890e31bb6062401b80ab0e8e431409983dd086a3cdc888906d288e056c0ae844b1e8e139c25a8ee682671e7c7a683e7019e39240688ddb006e02ac3a390090e8a1f042088f5501b23cdcafe934b1e8d04b628d93d481b3423c0288f472882) (q (ReplayFast.packedGroup 6 0x37ae25794f09a9702949574d4987424892418d607205d178620092ee8b47352409685e11ebe168c8478f711eee3da420b88311bd640f472c8f7b019e08dc759808308264c1c39a4d49906237ac81e8d4b1e5a35247a68f7a9eff08dc0424d4b8bc23d7c2d1908f1ee2148c72c804d07763ddc7b48417106237ac225903d045a020c39d87e7093611a41eb941b00aa24c47594d498bc23d7c2d18e59009a0eec22e8f771ed220c46f590230cf602846a58d49235e12e49828f7f223a49da7bbc8311bd617847af8e59009a168c1dd844b207a423c7b885231ef608dc04187350e761f2486287e71fc20a7c24d849f025a3dfc23492c08b4740f493a812d08323ddc7b888311bd617847af8f7b046e0f747b48e590a46020c39e87350e761cbc3e490c50fce0a7c7bf92ab08d24b0424f844b284e14fc2d385a30c4215cc29495b4a5831a4429486310de61c9c289838b2b414aae4188deb0bc23d7c1ee8f691ef608dc81e80830e6a1f2472c940d24ed49d62f08f5f07ba3da44188deb1fc21f4c39f92aa9eef17847af8461106237ac2f08f5f07ba3da47bb812d095e1494ad38e59906237ac72c80371ef608dca74903d906204bc6f54ef7845a00dc9cb8fd30e8a0024a484831a82a17847af8d4b1a920344759903d1dee20c2839c523285d3bde05385e11ebe03447598ef71efe106c02383e3077601aca3c83d70b0210fc131826f042204b423e819105b204947bcc27f15cd3bde7bd85e11ebe011c1f183bb2132034475985ef1ff23da403594790a623f243eb897f0daa03f4ae14831a41a3da22f0c39b24ea396401f88311dee59449d890730e821d14225845320aa3dc47bc8f690746105c9608eb31f96467c0968deb0a4a12bc95683e128f210ec96784070bc22382967c6210ae616a430392db1efd4b0693a8e59106259449d8874520aa03446f5812f2557456c7bd4f79a4ea3964418965127621d1482a8ef7007e49f44168eb301a237aa418d2751cb24aac0ad964b1ef212d491a92ed106249d472c92ab0a56592a955d2751cb20e6c839844b08a63dc429591e8a4eb49d40698deaa52b06342918453095244649df95870fd549d693a8f71215e49da93ac0d31bd600ec0979295089649d40c080cf1dee3acc0c69089082645440965295a3f649de0678eb2a3f700ec8fd919ea44f037c976823c810300e4040521da52a4dea8fbd30712d61d049ca51a38dde185281ec04702b60e847bc96512c964b3c81e919908c248d40528137021a0e040339230a343001ca8c4f7981be5942087c05f0de6109430d861504d215cc0874f7780b6184c3e987571eee3acc98d9407031242d477b4f77a39200dc0678e58818309bc209819523264be43a7800b01813dd6294812c9eb716ac20895009e530e7499d4eaf94ae10d45294929800200144944e55807251326f3c2592705210e0eb857d2ddd10f63288568825b04b472a8f75019e034c7578de7046e210c7ad803b189a1cdc39a87bf1fb6403c21e83af223a3ddc794853f25823de27b2c2590bcd210e0968e55019e3abc0698de700ae3dd442190230a7e3d9439b893110223ca4915888d1eed3d960968e5501a6379c88b8f7490873dd40968e5501a6379c11b80cf1d5e0f747b2812f1086020a3c0c6270f0145062bb82712345406e829827e918f4474ad4874e825b04b47ba44db802a3d1c1dd412d825a46847ad412d89b6379c053901b1ef2231c7bb912b1eca0f748a0805322a60eec29f844b025945067bb86291bce08dc12182670c622cea463c4db1bce08dc4638f29261a4e5a463c4db1bce08dc01b922b07ba231c7b2501b89b6379c01b86271fde3d941ee91411eee48ac79482712035450626d8de7006e3fbc7b283dd0c4e16ac05593610e923ca440b914122a53db62d593d289b73dd48d08f5b07c6011c1dd844b215214fc0968f772de2422c794412d89b63db40b5862929721d2440b85cb1fd20fc47bc812d285d46ee3138277203516be229816b0b5e4f128d0c4db29aa3db27a6c74d22b53bce2308bb180a2510226dc4db0302034c6f380cf1d5e3d34779818d23423d6c7ba803b046e2ec462683eb0e6e40a43df8f7723e2498c79451a19e9a3bcc26d80cf1d5e06340d380d31bce0604024938308c246648478a0b086a04bc7ba915709da08dc4d28675203e2daa89ac4152605136e72a8f75226a3abc7a68ef3031a069c0ae91a11eb600fc9d8926b24fa1d147bb92691eca41542a683a3082e3ca4027919f1bce01ac1f088a514460f5c18c80332902497c31784db0875468689a8eaf1e9a3bcc0c6846100a2423ca2083e32c66379c01b961ca26b3d34779815d226a3d6c068846100a2379ca20803725563d9289ac0d11bce3dd47a68ef302ba4c4c9d850dda26a1d4a305c60b20393d368d08eaf21ba3d6c0678e55007e3d347b280d11bce016c8a187370f7e49dc8cb51a19e9a3d9486e8f5b096a02dc8d08de701a6395401f90b501be05dc9768189035a4c6c9a3872aa3433d34b1990dd1eb600ec09795bb211143768658de7025e437475790871ea6395286ed0dd07424a7a86ecf4d1eca107420d8eaf1ef23fe47ba4f4da46a12d405283a3082e101c356831b070242d27a3c3d5189247fa7a0c50523fd3cde164827e9e57523c8d08ee78c4615dc2d5840d0c053a8e32a90be9c93) (ReplayFast.packedGroup 6 0x3f417d851b09da58dc9c194d903de5acc10d46979872593c1b496492ace03f417d88870cf203d4a6c92630dca1c5c38987150d2e49b4427969114d22aac1458a3a909f2afc5368aa715762ae451e865f0bf2213cb7ec59f07f55a4644380f50e2a1c4c61c964924da1244522ca7515960a2c522526d81ea0beca6c804b0d8202d2872c0991445221eab38c392c9e0b6c07a926d110e22540508099010e439410d95b103de294a872c0f9014203f4018844904be02d2443c0fd24c6531404396fd17da221a551c08708912a865508aa2987b03d461e4c3b98762a7a61ec8952c9e0dec42f4c39ac9e0dec44a815b10be30f2402c805187130f687287170e3a056cb24956701fa0bec61e80a12e020ffcb4880b5002a006c10d569181fa439438b815b2e0258f41ff82fb2ace592438e8c3d0142593c98497052b621c6c38e956b010e4cdcb48570185f603f4ab3964921ca1c7438b8c3d0e36593cb809707261217942d1941716f6025c9ec815f1e3d5c0617d80fd2ace5924872871d0e2e30f4b80970782b603e405a5701a1ca14acb80970585f64c2407e88952ace5924872871d0e2e30f4050871b2c9e0b6c0f781f52d2255ac22457018b8a097a61ec15b0f4258f4b4c861b187a48448c3d3090bd143960ad964f06f65924ab3889501fa217cb6e87a109da4e1c8c386d70e2a186c61ec263187a5c040af90e502d238f2b80d0e51df2057472d50e58c4a439261ecc3d0b455bf605092632b615be60eb865688930b0407480f9054a086caf083fd07fe2fb422456efadde05b40af8efcaddf3d640b08eecadbb0bec0698138ad234f64ad3566780124712b28c26f2a5d593e17d8396ac930bec1bc8396ab630bec820821b0c7a076a449c37b0351220e4418892951301d421095b091132a2454784911515220e4418491111158de1fe84e6987b594461e55ed82c23a22af2cc2b1cc5570e389871b09d92f56ae18bd51c71570e0ae81691de956d6344868b0e3d56a6af6861aab4f569c77a81611edd569e0b6815f1e252b26563884d0b092b1e2c085b90842559c30d4a4195922b1c520859314852b1e2cf8ac69593291456585951591561e1bd8c6a954328e42cb8aa0aad7023c09c444988921ac432b55678d160df4aed551f81d2578410d83a30b0d53ce1bc868d044a576a635cc6b034953c62988c6907a2161a620cb5d07c920164028c410b3230fa5bdc09916fd2dde29f8b7b16ed30f60af8e3a987728e42ce8aa290eb224c2ce8874987330f461c8593187531aeb27815098d30884a784b7b8b3a16644664b77919e262c2cd897c96e72dcc5bd8c6b16ee31a2264c4cb0992255aa78c2270435225617d8377072d221e4438885090e22529d9c6b927652ad61bb831a945f28bc55a8ab309f22afa55ac4f509e62ad2517ca27144a13c451754e9879e42faa73d2312a4d086e07c94e6842f086c10b43738d3a21441388372a47b53ac91e8612a99746341d854b7891a5032964c18d1f964b2290ec03724394c3e0c8851f09464c3aa48c5c1080d405e80b87f4a913112c5d8546b87aa0f5c29882270cae1f5c25f85c12315516e2328b94a8a712bc0c084610a4e139aa26c05712d549fe0c89636a45300fc914927ea8731184ad3518f895e463a925c03b249642c2a0ad37b02d6441aa03c19122691b060fa86c0842f085c01953d38a6a00ca9e8d2cd063211ec22181589a77060c69d53c3857651aa9dbc39b05414e56317843aa20b00fc882900ca007028c214900283cf00e403d41e383ce00140f14f77a72a3ddc6eb5395845e08b470351f38aa2152c7c65007a32a47cc80347fb88161fea3ddc5210956063c20587bb2acd4df62329426a06b18ec81a4c258a6a076a606cc0d064a30929acc6510c9613028d8d0c1102246c2875c03921d54d1e229943909a92c9631d864b0add2c0e5918b030bf22c9299dc6510c7a119a5bbc59516ed319e1d1933a96f306440c68f1896e72dcc6338b750b1e2de2633c59d0b2e319a5b9c59f0b2616645b9533b882e101a1e9c31900660f4c0938480a67301e409c526782fe499a99bc2d7059208fa3b8c7711fd5247e01d891ea28316cc31391408ef34d9c3bc8fe6a5370e84990929aa60f204c7f453038ec61fd294bc161252e063400181c50eda467a923c4bb26fa4ac40cf96f7266d1b7691582590ac6481c21b845d08ca491a365d3212715175636585d50dba532a97cc4bb12b2589c35552ef8b72109491952ed80a20e8420c83e321320eec33d932108ba4a6a96fc3dd24554b6630d8615044a161a968c161222547de209816b23ed4b3e02892e507794ade0ae92b6a583505cb3352b79f961d04a0e52afa9c21d443e68fe0a55706448f54d4987ee3522953c037239149de2929275883210ea912d5ff0e6d1b0e13e8c6c8d830be4a6c46358d8218d436151cb854a0be4171505986f606b25e7c41d08752f16330905925e52f0e47788b10516235257acaf517862bbc27c8bce95eb2f1457684f115e92f1627984f5178940f616582dd027140be1d08559246d0f7e02383df00d6027a7b8cf711ef708b47bbc23700f93dc66f4822f1ba13da62a8807c9ebf014cb6e4f4d8742547a7a0c39d2bc93cb60b991ca93f710544fd48438ab6210a759c0df25d90dae25b92a685e70bcc1b54e59824a3d02090c121256d))))) (q (q (q (ReplayFast.packedGroup 6 0xfec2cb8c4518de04e4047c08f0799027604e813883b30e1c04682bb0e3a0e4c07e80d90cfa0d341a7835105f658f409c947b03b219142b441d9811a0d441a78369057603a407c80d90cfa0bec0ec8568870f023415d80e901f21c3438e839301fa19cc06c867d069a0bec09c8099012e021c1c383cd16b235f40ec86bf877615b2224d69d1cbd0efe05a80d486272aac55c84c51599036607e80d8840b09bc48c40d9811a0d341a780f9016a0c4c5bd808d069a0d3c1a880d9176e2eec2658a5881b303e404682bb16f60efc224820501b20814224808d057630aa189c6bf011a03a42248313069a0d3c19f882701a2561c42f80d31009209e35f808d05761124189834d05f6209c06788871c8a36841168b36904f1afc04680e908920c4c1a6834f067e561c42f96dd100b388c71a818d15e11afe5bd80f9077e023415d8449062608141a6834f016a39dc72f85511c8911263398b7b06260814046834d069e0cfc17d80f901d20aec443844914a658d442f936b2b0e030c1b792d5273e05ac7dc444996f603e41df808d06260d341a78a5302d6112404682bf057603a407c80a7069e0cfc17d812b054a35f403e82c123e63bdc052885f0cd2381c1bd81d8889302341a7834d040a2dec33982bb14a605ac18993d908924e7c5bd80f9077e03a4189808d069a0cfc1c986312bb615c4113836f26d65a744718549027a31a235dcc2b01b3579406c8e648d2f1a345b98d7c8cd34dac7aa922088931a346bf8bd11a5d0e1e1c38bc2879b023415f80e901f20d3419f8351054a1a34a7995db04420dbc1b986b121b62f0c6344373880a521a1b7c40307fa00ca189c52b062507661d382a52bb6019c0ec803286d3100c2754313811a0d3c1a880fd09d90b0682582c102d638e2160c161209508160468351069a18cc2f6408d85f6023416b839683d7106428a409586de0c4a049c4f506ea1a0a046c67301ea03a461c809505f609048158093011a02740f580cc83e7223c09e8032819b21fc4408032812b033407a8c39012a07cc21b8c3a83e7025421b82fb0cfa549c102930906d2033407a8c3901fa0eec550882b27e61f5a04ac369019a03d461c80fd05f6290404a867d2a4e07cc98482050a621f5c43c939d2a3e159cab583ba812b30e407a80cd14820bec9ec82c1012a410431e956b0b0e0e8cad84095987203d406682c127b229041b480e92c9e0b6cb249567112a03f417d956b01290b0643a813c812b0b0407c82fb054a1124af080310a7215c404a83cd2b510da607e8c3901ea033417d94d90e2e1c54b24867906d20dcc07c81eb2056023404e88051106547a1b9c0fd2c9230e407a80cd0cf20beca6c87170e2a0da45bd93d886d303e40f981fb148241242988585158e20ac1d188832a3e53c41dd40cd86e61c4c1b9871701f20beca6c8679019a03d40748c392c9e0dec1b496492ace225407e86690e2a1a5c2778a2f02720264043888310763f145f695e10c9a086c20b947915925204afe86e48d2f0bec09c80f901fa026404b8697077649d473d8f93092241d234bca8b109e2afa334cc3901ea59241b98a5f0d821c54522437381ea30e4b27837b06d25924ab3889501fa0bec43d93090d2e1aec4138a490cd2215c4348aad151e2b445698abb098a0dcc42286be90d303f444a95672c9e0dec61c80f505f621ec9848697104e2924334964906d21aec4348abd16fe291c04e8a9c90d303f461c80f5104e225434b888901fa2254ab3964f06f630e407a82fb10f64c2434b88271492215c334964906d21aec434869b16fe28ec1b98491156128ee41b884507f63f4404b8a3a94932aa45608491156d19a632e86691559215e41388952ace593c61c80cd10f61a5c5bf885704ce18cc38f4a47957628f45238abe90d32abc55e849115a1215e07e82db03de03d4441844900d607bc07a80fd09da0bec984837b1076215c2898fb31cf6347c8818f9290af0b6c07e967511522a8a41dc4ef2cea28ba413c69705f621ecb2782db2ace225407e94c503de1c6409c808710d2112235dca69143a299453c8a7714de29b4334869b09ea1314341849110a629d43fb86bb0b8e1c64539469785f621ec98480f51872593c1bd83692c92559c44a80fd0e3a1c6c41d869714d2287453c8a7514de29cc334885714660fec41b88510d064e8427784f90bde17d45358a711f8a19442c2469785f603f41b493091076209c5628aa915821a5c5238a3f03ea4cdc04e8a9e904f0bec07e8369261220ec331882715962b3c52388571485291e1fd883710a209c49d0482785f603f41b493091076209c42b828b1491215e0fa8097266d209e2e385f9211a18ae42b88270c5520ee5488ad514ee2abc5618acd15a21a7433485f90dd6215441d83fb148e04e404e8aa490f703f461c80f52c92295452582fb10f6297c2488a570e3a29741458a9b9462221e04b813890f7531417d887910f6292c4438a3103d6086c0468244910f0a2c38c8a5c8d2f197c3328ad0819b03d434b80fd110e570c06648878e2a1c7427640cd85f61a5cb248c39187a4e0c984888701fa0284b27837b06d2559c44a8aa70a4e1c5c09c8b7b2c7a5a642758097010e4f6430d84b1019a0ff410d926d1f8a520487293ff08da2a6a936d0e516f23b52553c4ed15162afc360884f8d3a213a443c6970142) (ReplayFast.packedGroup 6 0x4dbc271923891cf112c69948e5820e042c15d818691ab105c69b44df89be119a3efc5b3081a1f7a44ac5ab082a1f7a43cc6b9268d21d643a8191031e341caef8cee90eb342c6bb818d2bbe3482413c2a7055612eca1648058de6437a3d7c18d02be43ea375c64127d516c62c68b388657034cb7040898c660cac2d88ce70c62364404486eb1ade36343bc80d1196d1de601b8fee8dd702243188649086e5ba22e9c51f29fd16c619580890c620b4c168828101a210dc2d88ceb04e231ec16982c7048a1bac67145b1811210dc31882d301a216b431082c70b6232f41388649048a174c65796e90b96326c40787dd1dcd16c604484370c62034432786530b86107431085ad21621d2440b85cb0a7e1e243a080a305a60b1c15482a50c920914b7485b129ba35aca508f2900fa12848b2820c8b6335cc8958d8e879b152c3bc432b819e022207cc3dd2dd1022616982d10c620b1c16a80890b62022443c832b01f251e41e68ff90c6635ba044c6210c62022443c832b01f251e41e696cd0f5e034c2e286210ca6190444a900d104e159c6a788750aee2012413c5ab104d225640788190fba5bb43a58ee7000202ac66c47af85a60b44143889510ea14fc06987af19d522562e286530c8215a469e822f0a962d121e6c87901f251e4195808905a60b4431882871a065b343188d190aee2d1c5c7822f19e621d429f85df1a2a3b9c970881c81f303e41e686331a290f3607c887906560b4c16886310c420b1c16a83cd046e015c44185b18c66364a1e6c0f90c6632da07cc87906560224318862101f20f342d88cbd0ba631ec2d585cb111f203c40c8fdb0e964bdc444c001015516c611b8057110633acb669096879b346464083cd198608c68588fd51fd103e643c832b0c62171404482d305a20a1c31086530c820b5411880f9009614fc2b396cd2c425afc12a805500ee0f742d88c810dd708dc5a045b18dd632f464a841526b63fd4407878d0b621742375c2370dd508c6318862106d208c4444854b1a7a4fe444148898c62171432086530ad20da4b668b448463171432086530ad234646408cf30b5608c48148d03105633f243cc6310c9120163188621100a33ac69e8d610aa221e2402c277082a16ac301881d0e8620444028ccd25a6334a195c0890c62188416982d1058e0b5419586331b1e3444b088d8d04ee105488e8057295a1d3c3aa83690e8620443ca82952162338c07c804b0a7e58842e88ff504aa0ca46a3432ba8f20cac3188d8f1a2235ac43dc07d109f52843c4875520f50cae04482d305a218c414382c7008a21d4b1085df109e363c688956f1a8e09dc1f183bb071e0e5c3278641054e0a945ed8bdf065a0cac5f5961914cd213e0448875008a58842ef853f0c42095442748798c6218843d78d912c0a10ca427cd111b1a1ebc67140898c6618c416382d3048a090416882870ca619044278567074207e431882ab2d9a235404481fc909f18843188229058e0b4c122864928f2213c84c888910f621e480695631032340c3cb940a9113426416982d1058e0b546c98d610a9245ac0698cea909f363c688884f1ad5220e13b8415295921ee67e884f1a9d21e668a884f1add21d6022957890d3017cb76485783ba097a427c05f081e09dca56484585da2f1241dcfe7114220ca415c3dd2045209e2e5853f213120160559397007e349a3d7cfe7101e20647ed90110e9624a405547adaab21d22375d4ad05260fac9b1878e8d3b54dc14945d38a7e0b4c16882c705aa58442a58549191e0e1c64b43cd8a7e34442a5854919e60e1c67e43938a4a12bcaf5438780a655e21b8c78323a90da67bd82d305a20b1c16a9611045e323a07cc04b2af103a6137952c81b309bcaad8840811f157c94d408d96fe023415d808d011e19cc06c867d069a03f407c8369010e03a21b4c8e511ce124447940f987420e9c2b640e981b203a407c80330a6a03f433e80990d7d04fe2e9813e86a31ac486d434face615aa0ecc4bb26d502761f1856a812b58f4a3d408f879a07641a780950996023c386808d01fa19cc1a6833f06462cc45e08bbd173e0bcc34c865b06e220dc41c88510fee1bac31286bc812b02341a880fd012a0d345df4095811a0d3419f8351174e1c3404a808d06a20d345ec4095811e0d3c0ec870d0e3a02341c9832306e21a7404a8837013a1bac42987af02c241fa04ec673011a0d442fc85f5013a08a41b48bff29e631c204ec0d9011a0d4417d809d17f62df40fd8219012e08fa04ec2a529e63f3c5a540958f5a21441c3408f869e0764386871d01fa19cc046833f06a20c8c04e808f106e1eb44288095099631d41c38c18812b3154609869d20fe533404a813b09de224c58c409d98e6132c628408f869e076438e808d01fa0d4417d808f100a132c5b1809d1851201638e8b81013a3112047c08d06a203f438e8805069e0764386839305f608a409c83fb0b2e209c2658c29011e313a413c2290e1a1c74046839301fa0d441b48c52900b197c32d8c52869f1c74046834d069e297417d808d06a20cfc1a7834d0ce61c345278a5f14c2298c32d869b06e2201441b88510dd642342fa8a4b29e6296a402ca5f2dfa2a6a1e6c2fb110d0e1e046835106460dc434e809520fe5334375813b09de224c5818b2329e617d45904369811a0d4417d865f2dfa)) (q (ReplayFast.packedGroup 6 0x15ba77bc3a70742159a6c6c3792c511fee1d083a31f123e5c7b087fb1e092dde2e388ec91932ddc46442bd874e0e84018801d0ad6159c15e820691f70e8401283f51b1a23ea6c9c3ff074e0e842f485e504ae35ba6c8c01d005e042a6c7c48712c1137e33b84de9b1b032c5ce4d3d84de3ae24bbc9850b3225da467c8cf1a7a262a445c68b0d3e436a262c4c5111535ce1d083a31aa215dc6b14b9d84e22e726b7c66f0ad934f62cb88cc83bf23340ef89169a6f06447ee4d33881e0f1a697c75d0f06586a690c30d0289347e4a78beb891624fa455c863092e253a440c88b086a2202451cbeb11560704451491b80be48a2467c5930b2a233a2c5c21d0b15243e487832d123523264bd88c90b3e25f267bc8df064a235a5f5c1b7036a24ca54cc8db065a23da30fc68d05b60b7c345861e9523124c24a8b7092b7255c4ad8a79874a0e8c24b848b10ca50644aa4a478cea159a4c0c453148d02ee00680091fb23f6c05d41ff884e028c25c949083df07bc0ff8032909300cc637923103b51ac69858e688bbf4bac24d45dd95320c941998a9086cf16e420d8a78826f4a14877402999ca338c2ad8561026e45bc0148e6d06ce177471c85df09d2060c72b86b11cf6200629087fa8d63177c672856119c604dc2ad916f06ce139422d924928c613a40c185dd08321bc485e90850d61177e36b81368bbb156c2b0916f23d205dc22d94d109d10d9e2958136805333942ad856119c604dc8b783a3082e00a4911923708b614ac272402980520f8405180d48053007c09b8ce50ab61584671916f082e0f5c1ec846906ce00a415d8e570bbe10ec2ee866989ca040c27445df814a38e40518e270a36149473d8413100256ba014c4050052009c02782071f9218bc9ca85e9130213840864367826e105c2ef852b087504de2b18e631cea114c6728ce30ab6158429f83ab0f7a1f0c7ed90090a4633dc09d83671c4e212409b816d1cae56343348315047a42bc6d24137814a037c73a85231cc6114c0278ce519c653ac2678e7b07d2128455e8eb3031245246d2823d026e019c442810d2a72539a424c52308a60eac3e190090f7a056ca7584cf1cf6128420c943b0a5242bc4248da507c239b21b3ce751cc6114c1d587c320120d9c0ad817529d639ec9c98529070631321b3c0df027639d42918e6308a642cc73d94eb094605b42668e5717d6563435982bb04ae0d942338367062a110411e910902a533de67b8e749a070424aeb810499ef38e416093728177063405d4c9588a60a72647c47d22f642fa63ac41b18e72ffc8248614974712e4a314b9d84de3b02595cba316560a3c5ce4c7195aa0ef2637c3a727a531a60858b192989253609e89490b32253262ac41309464732629c625110609dc000901898a3025c28b4c4f881a46925dec2c90596031c590828709de17bc94049d793ae124c24b8bbc805b44bc0168136989b12ec21393248c6b110423342af8c6a4f8c1574c45824a597a443c305110d30f62f191749877138c81846c186b21b0261cc2f7069a0e5a443c119110d306625784e88eff4a740654017804e005c08242eb85d64a2a335c66b03be1dfa609d07d26012ffe30a82250c35179e2b185e697f714e42c383a700652fae71c950b1cad2f7e83e869497b7116c231913890670e3c0b494c2878f09bc1e385ad000a00041268fd710652f66020936697a315247b44ac180822b025e2c0470775030625580c0977716e421493dd21b645bc80147f188a61fc25dbc2570bd9045e0ad965702d2370408b8bba812b1b8c04a4117822e2edc8b58dc2822f2edc6e194e3022d2f060e6959c977f095cb4041178a7e0aec0279557021a28ec08b8516977737045db8dc31b7e2eec2a68dca97772edc6e1803f075e578c3e34bb79916321c1d0919908c23bcc29f91511b8a372c6e4930b1b56028c20e8aa7174e36fc9cb87410f92184c004822f1fa52e9e8cc8aab235d2a9e25993ad09d50256a3d8aa701292e0615d960d159d1b3636686df240e158c22e96f9159d2df615d825706cd1826304872296f73f6c2d587a500164bda5b1d475185920362a6880c969745bca274b478d1e1a341ea4b45a5ca179259cd18d22b52cc62be95a2964745bc22c90f524652c8616682c903592c66b04810696070144230834895ab4c849774ad3895e149c83884e495a30bdc17f820c959f095c1734acd82fe526a565c6c50da2436a564d33722c12b1e82082f905ee2cb2532c22d00722992562c2d705920912561c03f0dc649342f24ac18a9a4d9a2bcc5ad2301142e2859444842b08542fe8578957f128c2089370957b12ec0a94a558b562952447c88f1fd12aee0bb84b5216a3acc0d64ab7a6de4842558d2c310bd2abe20c8406955b05f49bb4aab81c2013c0c182bb08b60432554c419096e101a553c40124f64af2535c03f14d52a8e313823729552a8602b891e953f09bc8694a9b88b240ba03ac0750b020f6253cc62f0c3529de2bb8a7584e233da40fc57704e2207a538d47d1fd929ae91f93d694d314fc9084a6580ae31343a692f694c71d243c494a094bf16b48a74a5b88be43e24bfd0990a6225fa52ac62326c12926b7280aa948f00fc0b284a9277d2916af086569483109431690e094770aec0279594945f4614a624127824e4fc2494c005015d23ce9318563240e) (q (ReplayFast.packedGroup 6 0xf922c5c09922190e661d383a312aa416c4644215842a023421a83990cee13d61d283a31276256c4338973090a50644b44399842a023421a843709ea1c9c44583a507460b5485f83ff07fa0e84015839889eb085426fc08d086a0ffc1fe83a100561c0c8ba8399a8c2026489742158e260852193c4370119085610a866d0d120e9c1d293eb0d91085638883f50e1e1bf433683fd22ea143c32f8a03042a0c9c09684df11a617f41cc828f131d137e4b78933051e23121ccc4f511a613c41478966864f1a943368a031fa645d426f83990b160c9c14788ba8b1724b4499439992720c9c49242158cda1c441fa8a030cbe0ff417c86fd22ea143c77b86a500620e6410a8a2e87330be43598399006200741d1820d0b1622cc31585a31e4a04b479385ad0816114c251851d26e1197e33686c70cbd0db6018801d041a098c459862b1c7d0be617c8369886a023217cc36d0d3e1a2c17c83a7074a0fd437f87030dfa1b5c36886d9230a2b2c21d9043003a0da404c8fd32ae90da600e802f004a00ac1d18bfb058e09144658d470c56178cabc8369117622f419288b686db1b14368836d0cbf4fac32f436d8c661c9c36c836d0e0e1a0c56547078bf21c9a382c09b04891a9615386a50cbd1a0e16383968cbf1a2433690da8c5733dc46d458b86ba50820efc1df12f513e61fe83f50de2143a270c1792d69137e43b887d051e22421b6c2db05a22b2a1a8c2d106a10cd61869348866309dc01f8fe285f30e9c1d2898285e7025ca4c42f187420e94adc42eba63e409ca4f421586ae5082049c675111502361758215011a024c382808d05e2250a049c92b1286254c04982f1929e22ac4a183a3092224f4a888bea812700c400e8025005e1c3c4a88093066a0ccc066891101ea218c08184931279024e38789510126214c3fb869900620074012802f1fa224f40df81c1019a03dc4314093aa2e024c27784f1114e452449f42eb811a0fd421d4215811a08541fa870b08750856046894322ea347c1fa87190875023621c82f306da253c175821505e20bd4176892b10c6244407e808d127a0474243893e842b253c4a589530c560854495871705fe254432d8681106e214484688ff06f20e5c4718c390682438210ac94f129618ac1d383a507161c8426f88371072201c3cd82f9064613e448e82a70d4a085448886790cae0b6c401421589f22474352832312a60ffc018801d004a0fd40178331019a238c270861d187a186c47f89450b1608544a344f9864a244436088e285f3238c36089110cc20ac2175c43912960bcc1b6894f0c561c0438689511256196c178868110721e6c27c82f9060a2444431833305d518ae1d383a30b26416c4a344f98872252c179870d125618ac04b902b043213e2315c36d129e10e4179870d12560bc4380862b127a254432d894b07fe0e9c1d083a320b6251c2c98681106e20fc40387ff0cbe251433d902d0ada07e42f4465f87460e9c82d89470b8e1e647e388ff03ba4eba315c863092a253a27cc28d11fd0db61b6870712a50db61b6871112a10db621c82f31fae252c4a385f50d66439438d89451256171c2c6836d0c564e82179c439129622fc179894f0e360a3c49542f38872252c45f83fd074a00bc1d1865f12561c5c386895112a60bcc41b8851211a23fc1bc852908f624fc47184f9114e031c5de81a7072e55fcb2344f986ea13e4341465f917e10e4147894a89bf1a0432f84df1279260e15286790cad24b64978485125924ee433895b17da12446c748d3925e13c449d45fd89ea234a2fcc2cf05b60e5a26fc3a1074a137a2fbc5f90bee263a2fcc5f90bfa260a44dc37b023231aa27ad18109ea226a8c2c2df05a62b2a8c0c4ef09e24524460517b9c2637a435c8e068cff0e841d2867f08cd243e100890e83e707cc44b50f987fe461c2f242bd86a60ffc2f482bca12f263448b83331271234684b88d09197233c46589830b3e26127b4c8d10b8e23324bec3ff003a00ac01283f5005e0e8c4bbcbff17f618524b0c59311e907ce018801d004a00bc0f985c71121243e1d383a11ed1237e46f833311ad2436486890e92af1a24345872092ab25544c589551306163c4bd495592ee16342c9897c8b170e9c1d1858a90e30b3416e824490cf256c4338495092625ca433c86b14f221c2432c95510ce43e4432495592aa43e4246895692ab25842498954a25f45ec8978961092e25a28bdc86b10e2122c433517587fa0e941fa83a308f6459685f81250a292a6654c88d6a2930e941d18125090544e603c83e4a25f123c2468972a1f31224242886aa1cb0ffc1d383a11ade19bc0fc85e90acd2dde47b8b7711e143864a7891d122242f619688448bef17dc4c449038bea240a486c3330652243284bc8b7066622f26b7c3a7074235ba817c167205d0d461be835094f3124453c40bb82ba02ea554c3a5155121d60c488748fbf0e743ef48f3ad9223ca34bc6890d2d41fe20595f0a0e312bcaae505d807e0eba825c41b27292f161f18bc48a17110c2854075884201d2820c15d2665043e207810ea05f40448d5402380de008a80cc16125293fd629390709fdf14d4b3247a9873a1ea27ebc3a70746416a459d677116519ae0fc856a86a30ffc1fe82db06ee0d422c8c59104260c943354fd38cee0e841d284669f9f19dc82e4f698cfa) (ReplayFast.packedGroup 6 0x1794132837d0d1617141d3801d0056009401783a31fae160c5fd86ef05a6436c04982bd03bd0bb612f83ff03f6083c38585e506fa1c3434583fd074e0e841d18d5905da3f5c2c186ef21b6024c2728f8d098a0af615e90d50d490bb60fd825f0e1609941be8031074e0e944c3891505da0c8c19690d51242410c04986a485db00c44c281fb04be1c2c132891525e620e43cd82ed130e196c158426585ee0ffc2f4834d21f1097e046843704bd07ee193808d074e0e8421a8265013207ec816886683f70994068808d01a6026c10783a1074623240fd8f851cc634cc75e42158c5245320fdc20f07420e647cc40318062085404684350cfe13d2018c215054a083c1d0803103f619d210ac03105f20852159c3a110a1085610a82b3016600c40fd815b041e0e841d18f851cc6099490680d11d7909961d083a307ca0232018c031041e0e841328f9885e300dc841919a856700c410788f511ae23dc33082f104ca4bcc422883f10720c8c46f8a990ffe1e6c15981dd06a2154c476435187422c9455a42f1811a0ffca0f4265841e0e8401884331062233c2b581f912c223c210ac03103bd07ee0468437106202340fd88cf03e7026c8ab41df811a083c1fe83a1003a00bc0868105086a026421b81df1aba357c10a84e90e523e3c88481530a463c0c0b0888083bf0ff41d083a501265414233409387fe19dc33d85e48063023421b85c50062024c4c588f1121e077c46781f284bf10d438f41f3922e4bcc41c879b074215ac0ee82b283bf0e843354093811a0e841d1809301360f92049c0310ae6023410783ff07420fd40ef81f30126185412f8351086a20dc6b087068127083c1d083a50746024c38182d51a9e189485f8d610de6355423685fc84bf023421a872722ea0d541bc90d5225d07ce01885c503be023447a8803012623e42fa8435106e23a410a8a7883bf00c42e2808d074e0e840ef856f0cf613220efc031011a077c47a952b086a23a433f8a7883bf02341fe84350e3e1ca41be81df06a613a4178826483bf023421a871f0e520df41d190d50e1e1e6435240318062007441881f303be14b43108b7704be0da438f872906fa155c61c820c8aaf0e841078f5d0b8a0ff413380b309d219e47c6425f8c422ddc2e2825f0c422ddc0fa8b770b8a023400e802f086a1c7c394837d0e364354082452d83be20c4046820f064e2ddc4c5897b0cba14b436085570fd220e439892f30d023da448b82e505ea026c0fa823f207a21ba360c1df064e26345bb81f31062171410783fd0742077413380b31eba0da435c84e91f1919e635c88f7016605b444b41df811a10dc36481f31062171410783a1131625ec478852d0cba1b044668d5906d21cc441f87ff0aae07740ef94db0cf2222c39346c18cba083c360891725e620fc3ff88570aad1b2631286c88fef02341ff83fd074200ac3fb46c990621b24310808d106e10d4383c4f5042b0e841d28677042a119a364c20f074235620f9c831011a0e9c1d083a503e61b6c19387070c4a20dc364843510a35bcc27a4837841e0ffc1d083f527ba358a383c323131623c41ac883683e702344188437041e0ff41d0802f16ee1c1c1b4872906a6055c2748f011f1a05840f94707811a0d043834837908a245a418c573011a10dc4aa4803874e0e8400e86412c4215ba33acd5b159518ae10786d9074234fc6a08aca83f7083c1ff83a707420e941fa88cf0bd23d3433a86d903f6200c9ee897d15961c0c821862b1a7d200e1079185011a35cc56582c70e091fde04d94608a1b0e941d1850d2832228c42d886b037221822fbc16b1a6d0d462fb89070bee240c48442158d8e436a107c36906a20c9c10a820f0e520c1c3fb45fd925e0a3c460436d8a521c921a8c08d07fe0d4410a83270bca083c1fe83a707420e9401594610bfa10d406986730e4a1fdc22586712086119c274818320da0db23fbc3270bfa19cc01583ff07fa0e840469461013236422fec215041e1c1c0464351842a083c1a88d6f011a17f4383c4350e5117f61a883a10c6615aa263c17f1d610d460468351042a083c1ff83fd07420e9401583a3086a10dca308729013219bc34a82cd217e21921a8c3a50cf60e8423383a7205a112c10a820f07fe0ff401583f5074614ac319843b283e13a433489570e521c946c9883128c202cc34a904301a241b401482c70596436c82486ef06a2243484b88d10b2a261a1a8c3a31c3a39447fc8e5a841f0c9c10a8369011a131c1d0801d005e0e8c33f820f0bfa0412107c3ff042a131c383867b0bca0da433f808d06a21c7c1be844b02b641d438d8b77003a00c438d820f0fee0e540bf8e4b116623d4474809b047e125c81e885c8fef0e8c86a870f0f3341bc897471b86a65082383c215098e0da41a8871f06fa1a2c1fe83a1074a0e8c23384e9030603dc34190db0de211ec897435186d2131c10a83ff07fa0e841d286890ce21c241a8846709d2060c0bb868321ee436a286c3a50746143423d467f87fa040c274867e84cb00740178c3904c9131e263808d099310d427a44c78e121c1a262c4c512ba225c2638974898b132426288848e331c647dc86271f791c6631286291f751c1e1b487068d4b0074017810b0d4a43b2383c70701191c3e166910a8e0f197c8ba88648d4b007401790448cbf0e841d185fd8132)))) (q (q (ReplayFast.packedGroup 6 0x156c2b08bba955f05a49064aa7824e120254cc81b004515562da855490bb233c42e4a798e7e1f1cac74a41881659a2517c44b140b05ac839498faa4a263a4f6c47b1337110c20342198c3208644ba498fa6b2130431f856c931b3dec1178d9893170b4c4c4d04912e9261e12081f2930b038406f84c093070264342497d814a037c019497b8b0e25d680d8618857b08dc0b6838f057925ce12c895492df318c21a8c4292db0294973840692d3147c3ad48e7871e148c09789ec8437075c02780a300465784106821b01da03c44734967809e042cb4f88e692cb5c0c39d49619ef62daa4aec6f30a5214524adc2c705a60914b10495785ae412482949558ac63fea4a9c8391729179e2dc82570bcd25460b281168a5b19d429648ff83ae23fa4a7cf55270254e22f5d20708ca117492485630bd5252e0b581691ee5251e3718bb6928b50cc4a1c463257924fe9858e7a927b2aaca9c8f552ad924ee2308b0324e524e62308839174d24de97d95288b9316e431686148a8f1adc2a385c8926708d41c882989243095c49048b58c5a22d2497c4a92b89006600c941091bf16f446f46058b661812496c1fb17f524ae221847a924b14fc82e49218c5a50d248ec4b3080d047e08f81ac922f1f647cd4915a79a062428949118d8a1c82487d1e71925243636885e4921308a4147948d013d241e2dc8a40920705ec25a966309d2176c84892fa88df11bc3d546098a4e1822072c0e502b11be637c861a91ff16fc29e48fb825e274247cc30d1ec123de1c790c891eb48ec39e4805919e2012478cdd30a9637da476c18d061a057c0a244c5a11e026426248e98942101a473d5cd2679197e2a4865e89e31094278407f80fe3d22471c5732001233e21288ce91bf12e420348db884e5a3a46bc1af0935234ea3693930976067494c48d184ae5432467c4b90b82101a466c76f2939232e4739684919305cc74b48c580465782460c2e105b6069485648bfa61639f21ffc0a107fd0dc61b88840917b1bccacb87d891771d743c18144916f109425790ab01421b042e0818117b64e1a45ac5b9242122ce3c194a11db922ae2578427080d228e2d688a286e309bc1b8874e914f0b0ca7d48a38d720134a8983bd089614fc8b39684912f0e7425193432c552246774937f1e9d222e35c90b6910b05cc440c0df10fb3acc35248778a2a548c287486fa0f609dc9ae486ba84e4df48da4867871e5662432c27125f9218e6ec937f1b7d218607393da90a7214c7db485d884a4f747ff84068f6f05b43db94de90b705b4af6485782da05846e04853831206349bf8f1690a303f410641ef8d92130200ec01d03dd212600e884883ff00740ff483f803a488a41cc01d154d20de00e8b4a90630074a724803803a2aba08fc01d023d049e00e81268fff0074b6847fb803a491a10bc01d042d046e00e811a8437007410d47f7803a539a3f4c01d20050f4e00e83d28f37007493c4799803a5b7a398c01d2d711c6e00e92308e17007491b4611803a1842383c01d28011b3600e909c8d9300749d646c1803a4e62352c01d1a951a0600e92908cff00747f94679803a495a0fec01d03f9101e00e840681cf007407341f7803a07da019c01d006517ae12b86cd0bd519d63a18783149119ae13885b3242d197e22983aa8193007494f80c9216919760fd8586829309bc0a4462b8fde1352304cff509cd17d61e2858f093106562d485ca82930c34255819524b21d3c3ae87830bea05222fec1892c450fb62d98271297a12a41f695d28beb0034125456f870a419c14345578d5e0c7a2a9c3ed28ad14b640e93b48a1b14fc87544f98d1a583a27ac73f24dd13c63798c7289bf4ae43bf44c9895e4e12262d38308c206049a8919887ff423c23081812332352450243fd82de45e21fac6c524250e9e00e80df2d850e961c187268747087482443a187422b7457c828b161d0e861d08ad9051a2b921d0c289051e2c020dac99b037206d40d8899e8733029425f930486d319ec8964351a9da51e484c8bc51f9240e41ef432783024e0c05084b505850be62cc849e85db00ec1d842c3803a037c02492b102a63acc0d68b210232048c92a82c302090af6097911f22ed0ace02f840f23b6000c93e426588d253b212fc01d02ee12d406f92fb1d6642d40248d4b09d24cfc2838227964259b40d6420faa0649ca0fdc01d0442089c01941f3a7b241245ac41df88da102c27d409397a245aa046c39d09464622018ce15045e377a017c6090e5100ae20b83dd07ae53e41ea402581460a0a00ec08d086a00c400e91750e12143200ec08d07420e8c01583ff07fa51840688437006219cc0ef87f70d12083c00e83a5004a0fd4017886503e619c42338695020a05dc16382cb030641f486d8bfb0a22024c7cb85210ff507ce0f985ef00621a24046820f07fe0ff41d0802b03be518443280d10ce2436c34a84f905960b241818b21050e23ec5ce8907051e22d20f9c6eb0061077e32f808c81270ffc1fa91a2806300c404981fb06d218cc3944031812607ec018862b03be24dc0f982a5054e2454192892083e700c40ef836912da07ec10786d107fa0e841fa8acb11161a3c855898912ca13c46ab41df83f61b5c046868d159610d4159409389be07ec04683ff04be1c2c2f485e505da024c0f988ca8127097c1ff81fb0e16) (q (ReplayFast.packedGroup 6 0x177a5cac4612b552cc623091e8922b112c9034885a0de2e523eac1610952447a3e5cb95235e119459893808f532b1487f45ff863211f425e8152884b12ec212888487e70e7425485ab07e61d7c3d4881d0f9615dc3ea92510bfe001c23486e7122942463a1875d2ae64de2602c19121211b7e02891032d56301408646ad8d5a1b7a4bfc55f228d0c6e18d86ad12fd20be08396ab105d452e22e847c90fb12ec43e514988ba0daa8a3d24912d944b61ce912ca23f447c445512f89762212896c5ad0791447e18693028dbf1abc203423d8576095ca9c81751aaa08f499d9533062a1b7c1b248a1a5a6228489a4d5585763552833d0672c4d442e5e8856b221602cc514510b8ad62f445784a67970a02cc53351098c4a52a413b88190f2e44c2269c6b90aa24c7c26987c507e254f2269c4d3263d04de0b6851f026d21be312886ea1f30ddc1bd895882ab12ec0aa50f7845e152ca9d4137832204dca03405d80ba3b0a851d0a307e205ba876c26313ad35961388edc8bbb00cc32881da82cf059c2ee405d81561d047ed874910461e546b2805d1f4543ae84e80aaa1cb495431a810695132a2418c884ca13b1d2484e8740879b08bc1e650e1a29602b286dc2771e55359e83783b313e101766b3805d1f4940ce0209032a1af475c88d50bb861642ea868c3cf0c292cae1868b2a9fff0e747ff50cd88da244c617501b84ee10542d98675108e1d3c80d4fc3a0025b4a3abc7d30eae3f0a453c0a1114d43260bb8ab4a18700ec94150b7800248f2856cf7b16b542763ca88231fb601726a8cd431aa1425e06f95e11279047e08f90b4a123063c6d5508d830628ea843c52117f5420e25a817d20ce42d2839c03f03220e3c0b480ab0e8e431486650679d66541ca85411f896a029402781771d66047a823c5212abd4116314829897f7104c255815f17f65552819c5512b124c7a175c5ab05d52ad68ce8eb30e5606b21d2cab507490f2620583c8a04f0b5416980770d9920ee41d880f0012560280dc00125ed238e47184faa007114c81f43d5831e2bca109c3d51892084a63bc4a3082631da44ac39b112a501a63bc191232631da800c72906fa1c7a7ffc89520f53f463148fd08bef104c2fb43c188c20f022fbc0370bed3fd674f854b1d9d3fce6dc854b1b593f8e117854b03c93f5ea0d95cf21c53f4e1178dfe931b3dec4c648a782e654cc453400b894616b462a800b2c25254e18c95ad021905be0b7946507f910f631f843c87830f04a13855d22de01340508181141648b44a94fd18a964fd27e3c19125653da609790869e9b04bc290849a842f085c11f4f258946281277bc755017d39562d681cf04de47126c9d4bf29fd18363068406966343d45984d919f26152c79a4d8fa5aa0f4a6b9c18d2aa9180e2a585491e690b16231845b106d084e18c95d080bb18942d58277082a223c62992f713f641ec89a82ef0c06084c2bd805d06ea0b126b7c28317e9259602d816d071e259472a4d5f82d6483a6adc38f1801305e33983070419303609790eb0eee1cf404148958eae2252372c6e52062159488d4a5f871e297c40c879721ad301e2a484532b0a0eaa602c5632a4d300e5a38d74980309c433a90c297ef05d455c425f82f6498c12f4be1a76e5a92543d14b27f5275e4eb8a869773100425984b114ef518c2f2497f9a9640cc05284068df310a413e86f88d8756cc361426d8c4e09b249ed6b1127900c67bd803091a705749644095a6a6025223cc41f08f11a2e3458d5a8e0b109c46945ebad8a17aa1b4c68f06d112de17f8704874f02941d340e3896e038a472c0a528d5199e02788e48bab02242ea42af8cce0aba04ac1830129207e312881e8b23189c53b42e985d216423fdc97f28f113e605287fa85b70b7c16d827f09f111d60529533080d038e071847497470b3c16f8244954b03c400c4a978b72028442e4a8d8032311a30dcd8d0c352a1e5dc89da95072a0475d818d1dfd2a060c8818f1d1511e623c942a94ff12dc5d14a7d8702554a539c27f066f0b2434a407380ea01ca197ca97151a0c94540432d865a0cdc600832f180d290e53e8a9714860a245394a7d94fa0a341458a3694fb28cc1478a668d870e0ca699032865b2a94543832d14fd17762ee8a7b15060ca453e419b83361b0a488c91124261c82199c333181a305a199cbe106660cb46074be198060ca46024bdd97c22fdc1968bdc8c372ffc13f861a9abb3f148a3438987120e1430d4d5b8cee411a6abd42528d243426aac0df009e489c0864073aa4601cc8a343ffad8e0ffa6a5c6af063535261c194d30635350602494949a7f0b7423e8a888b6f16dc2da86369a6f002472a4d1f921a54ca67bc6d90e49324e4b685e48497073c12545f780ae17da631cfd92b5d310e0209326987b12a450245d38e8e402486287410fb605ac0c884130ba633c25fdc7690ece1d747ed93ce97db010c4be4beb80864b544be490992120a425dec19121dd2eee1c792a48ba74aec2e94bb79f963e7a5d3c66f0d292dde12e85ec969701d481c83df04830904166847c931b26346d24b2582de59ec80591d288ab1154b674b0f8a9a49a2275c91308f612c42754b03842e0902580c4a902ca4f2a57cc4b50fd12b9688c93290fd6000cb564add8a421d6a341c2d10d052b2eb2285e48c5b1fa425988b50c5a) (ReplayFast.packedGroup 6 0x567c7a98e928097034c2f7813f0096131412c88f32456158cb508689174610dc5b944c581a617bc0bd813f296a0f0631383c1046e04bc041873d0e6a1e543e4829f244d0f066d9881f1b7505ee1e080d3101a52d426288b302f6498c26d8de91c260e3c9ad878d2b2122cea5a84db1bd2372c0c691350e9e1d743c188ec898b52d46fa8f5d223a04bc1c787550f2a1314780817b24c656447cc44c5871e06340af84c4901b034c1e094b5101a21ee193841904a120366f394b5101a189c26d92390b46567c6e6480d8bde2e743138aa323151d5e31391312a6e4032262d0dd22690f0602580a10bde13143ab813f204e09dc406911d0eaa1e541e094b51ada3d9c47994471f590f0688e87510f9a46540c0908f08c210b48a88d8707812036a5a8cb31bd237fc479886f1c251d5e26285ef027e189c13b94b51ff22a8c64e8de311e6476c70040858bde0214069875700fa36e4116812f101a020a3abd18d0eae034c6d68e9b025e3dec31380830e6e1cf43df8795201e3a94ac992671d311d5e2f790cb0eae01f46dc8039027e3b1c416880d91661cda3abd18d219617bc6d6813f025e3dec74e808323ce0a7a042c75701a6021403e8a65101a02842d98371238237fc0c8818d1c1a21ec6e5480d94ca37d470988a105d606440c6844b1c1a372c2929388810b1d5c8c6880d082a09dc3138ff9010a37544818b7524ce37425bac38f2975240e0508191031a37646df887b8a4a240c91b480d848615ac40688830c4e08bc0428df70a9a2d5c21b8b74901b09dc0428dd321a63772042c12f1ef6021488e47578bde034c09f8445888a01f4532887b1bfd11168c68ff915463752012c4451c46203413c85ef1cea2f8c73981910eae39a420b89e71cbe430c6d0804507c253b4a3c9481004a0f4a3abc757291d2f8e2228e751c462f8c7fc8e6917de2a8c6d04bef87c250ea5f1c4451cee20347118e7521b62f8c13b90d31cbd2f8e20b8e750c4a16ac2f7805307ba52045518da128f201ac2b9897d25b638d226dc41509b520362228e75231a391226dc0571fed0f6620b84db07b11ac63588e72888b203422280d49683393c1868e30823f029425a811f2d2a48d24f3c41707ba454c029802b2882157421f847d127f0b742c28c48920b24fc73646f1823604e2370cbef16820a3c5f146c78a561b82222c0450bde1b1c66386f129da51e403583e1050609c447e84448de3389c710866b8aee1034313866a8d8f01142f786c729da51e42b882830de20f4c052919104ee227c430c19122911bc61f08417168e01aca3c94ed0bde11cc01286f08d8f1b1c2f788610c6641ec7368e6b04ee189c290852b1add218636385ef095e106429290ab050618cc21d809910c2336473682770c4e24144f38bf5080e124c4a18bf290c3106420a8ff90052251c2d98e570282094471c46c7808a17bc363841729da51e403583e1168e0094222c57100660f4c22286f0804b17bc012827711f91bc629284af0ae219244018a070a6e0b2c16b821d10c21782363d0cb0d8e1bc483dcff924911b1e25784190a4a1b1c7fc907a8de339bc3788e6ca4931c8c73d46c79d021b1c736507b9cde1bc691c8e5c88b314ac20c84af21560f8c8a98bc508b246bc378907b0a1d203640680d4a47b46346d25149831a38da7fbcff72a3105060af81409fc70364735480da292386c7138627045e3f8c86594791c3e15cc4064fe39c4e38842c8c40d0b21220e11786271fc6000444151498bde48f4924807d1cda105c03583e129022fb48a48e38a49317bc3139249082e51e403583e1290215cc5f6918d1c5a49362d992daa49348f48d5480d80822032923ce651c6216ac96d4fe3845e09dc3138fe2a47b3fe443d50c9896a432291dc52518310216042875085d71894175507ba0de049485c4723ac0241ea363c6250b5609dc02f907b29061d4437387cd281e143a09fc417014220ac026802b07ba510433d868f29021164093847d0a4a48dc93b813f0a660224a5a91af0bc21bc4363817b217241f460986950e453f8e441829300123f8c3c7523984ee434a91bc41f095e101a86dce231cea39dc86d8e68a463399486d8e1e96c72f141f1909912262d8a914d5931d59489eac98eaaa447350c66d52219c8246347315217a9022fb2909c1892c812b9eb658ae6a12f029484b51d7896a475a901c00900023f8e3b98fe2a3e712ec6aa44d382da114c269449b88a6126a6aac1751aa9476e898935b0f19475e0bd84e8805f0e540174939830624e2883c38f220e52ca8e2c18d2bdd46ae721918d1cd9211ea5c91ab108d46f68c68e9ea36b0b9c7e4946ea357001490151a580a203dc1dd483b84de20ec7f351a39bd2152c6e85189a8a60f02856c243215934de8c48b8c83cb34dc0f2479f9fce112c3cf509da13a42c28c9c4bb080d463611781cf0f01462e6f0952f1b85462695a8bac9acb09bc6b251878de65b8c30b8401079e477a47cc8f91e0946168988de4950f0e3c543506982ba045a480d1bd038517ce3ed85f2917741a4ac74251896a05dc4404141861a063445d874f26da0024003814104a117ce25185f31201215e42b8de502be371a8c0c16520e945e678f854d1dd145d669787688fab16b43ea5167839e480c9fd5149831a47028a3c5572b66462a88fc8cf22921f2a2efcfe108da))) (q (ReplayFast.packedGroup 6 0x136c2a7888513f615ec34c8808907720ec21a8439185120ee6258437184d01760bd862504ee10542f780b7213a20ec012803f0662136c02e950f110920ee0bd86250b56105429184531a4223f4b02883b0a9238e247ec17b112a148c84e8043075224240ba88fd1aaa0aec25084bb12a62a8c7ff94ed0e824f1473548fd8c4a09dc2f780b70506098447e49098a46189413b85ef016e0a0c13188fd972210e45c6489589462252283c181296a12bc9bf80df09f24bec28391d690df4cec2e1480d80ce2fb2329d4d502f5131632991d0888b4d549cb417ba1b602dc0bd84c5088a21bc025880c90df05ec262886f0832220c222926704ee436c26185232dde034c6f08dc3071e51ca441d267225d21f606f887c90df05ec262844521b623f448444458bde11144d0886f04f2034c86d8882888b034c02480a1016e5bfc8138a650dba1112532d0db19663fe464e486fa4ce17bc4d080d30a46436c4378137109e11b46f149a1882e0f740158b471c92352a484c0d324ce37846f98df10a4206445fd825f1b8523f693380d31bc204dc6f948839bf63fe4703486fa1b638347fc8dfc90d304b45578f82898b02dc262901b004913160bd90db0bde1314434804f203636747318a650c4e16cc20b947907c201aca40857312fa4b6c718486982f6131484e922102f605ac437888317de21a403e8ff91e6121a68dd88692cf5220e7c991bb1e6921be0b585230322501c81f884f0ea6431495d484f882a06446c994068be305ac1c790e129721d243a38795218a2422262c0b7098a5bc406a44c584ee17bc84e84c50be23fe480d91aa8be317bc13b909d098a01f42f8884f1cd917c66af807c898b2f1422e83e32132105ca3c8351168e192480e88fd011d05ee86d84c502f617c40698df68be317c40bd84c5014e436c849880d81a637c22f8c17b098a436c88485f1159a034c6f045f181a6374c4418df482f7131413b90db016e2034566817b01a617c470485a30a460e3c09b816d28e6383c6e68825883213e22f8c0d3016e05ec566827721b610542f786250be237941c7886f297637ec0c4818d13ce4dfc6e345f1a212189456690db082a37a47fc8de30be220aa406c4c5014e436c849880d104a211e0698e08904b131406984c5101a029c84990db1bae220c703480d81a6436c291880d1bba4634709480d8c4a09dc20a85ef016e0a0c41d853f204610d421b8bf48be314fc41d44db903a209441187430f2e4eec9af80ac898b131486d85ef016e136c80d8e650c4a2dec20b947907c201aca40857317da491a26dd01b1b39131613b90db0bde02dc2f88025101a136c29f888f098a432c1f187191f723fe47d1841728f201aca408573074e493478a44c5a1b638247098ef30989136e8a9919921320f7426d480d816e17c4012880d0a7e223c42390cb0ff62682423c80d0a7e223c86d8e091c263bcc7fc8de6901b466484c880c8be317c484e90990a7e157442390eb20363a046738ce914ce189c4a785b328f238ec2b992da908f148c13b84150bde02dc1418263171a10e45c886250c4e3a042d988468be3148c13b84150bde02dc84e90990ff651d41418261171a2e3c21c8b910c4a17c44238a66a23b0634aa292dd226943ae20a8625107509e605380b704f1437620c91929a970134050882b082e0f74a20802b29021174093808f08f9054e0b980df02a6352c96350dba23a1d3c3a8878320aa5b948cf50d380f2427605b80d4a12702dc83dc4c304f105060a08dc2a0cf04bc2919414a05302b47ea88ea9fef54cc6334d3bac5a250c69d4f2b9baa4c2c6ec4de79c0229546ea4d87929e168a6b7c4bd097e518c9c54d57a35e454a696c2e1059e04e2481c0a5120625f2355c4bb0d5625624facd2d13ea10d45044d2d8c4210dc4f94d29ad0a34a43f7800523c12fde2948bf69a535a14b4687f290f32f4443c4d2182c206348d49544994714a46f94c9fa87a474a624ce6b1ff239ea5f1d4a100f9231e4638e0e96f739749188e62910b16aca8045eb8d1e221211ec5eb04792dd60ba90668dcb014c37243c9873a0f22161c17305852c8e205932e82c7058c6904a978c5e2a5a1ccc64d07310f661ee83d884db103413646398c8218e212fd26704bd179e31785e68b93106c2e44ae788364d12472cb4711c915562d6855488bf117c591408d88160232161c0a50585190e1548d568437191410d43998c860e6226fc42709bd2a8e20a8b7a94cf3a047fc8e6e94cb398c7fc8e5c87e7188c1f949a19f723fe47d1499d895e4844855936e8c7318e431f863b28b5240e08d807691e7048408544db89b6381a476c41707c201ac90b48698e8221a47c248b3824e452a217c42f080d20367bb85ef0e32203401e94ab1c12328c64f90ea901b3d246968d29213a375a3abc55f08ca440a26dcdfb1e563822262cff91c010f064d0843713390a5e1c7829084f3012c012413f882a16cc13c81cf24e202fa042c323031a057c5738c1314cd012e042817b027e012c6f38eda809705ec025813f1d7a034c6dc803b296a3ac42d586252b3e564c749878f10221efc8ec9092827f05ec02580d31bce189ca5a83c1082e04fc2d18dbb071e09c411b812f22b6440414b413f8c4e16ac128813f205236bc1388756827f3aa4acf8e8a809705eca5a804b1a263ac44798edb0c4a) (q (ReplayFast.packedGroup 6 0x57f43148099145606f44d94b7b912e060c3048897016e20bc0d38c2916f606340ae89050c522c74589843916292c7621a843716392dee05b882f112e069c6138b7b2bfa060c21a809918922bbc1a68934989310d421b8099163a5014314844b20da3c0261cc47b2cea5962614c8970306182405b882f03062e22613ce37261638ca5c4c0b7034e2e245eeca27086a288a5e6cb8d171e2284935930b1e152e3e05b8a8320c63bea5c6ce31153e38e25c4c18d16f706444508a82912f0f84afe482f883612d4b5881ad112e20ba465d0c10d72232c8d84aa38c5243da543d6f50ea21d4c3e690c52aaa52dc0e1489b8f1e0a4a1a0c17301be0d341a0810511364b1a3ffc0df014a01444a782bb2a1615740eb87ff0419079e116893103cd299e49787ed1ae51cae02181350e56299692a8d3094b72a7458981b11835281e03580df008612f487280991ab927ee08696ab29b118262578608935b2b7c57d8289161524d64d88b0d0376289a484c22d03cd234e29088d291fb174ca5c48e99a663e02472d30b1f4122fe45f8fa6878326445bc8629078111fe29284af08fe42e2463c19108da2bb245fcd331cf50dc670083711bb9228e1c79546914338dc78d88291e31225e29290aa9013149445b47cb80760634b2646cf883610d421c87cb2a251a969858e70862f060c55586cf247506b620d84b502ee037c85a92351d661a940d6831705c214ac4044487936a26b424389ae912b22fc737488fa1060942417c5250836029441748858a46215a109c41b009a20ac1ee8b47288210f433d91d1260a4d64298817311ca3f14109486f909e215a431c12f252d215e35c816d114610d45e6484f8d921b923dcc7b90ff5212e2e085bf2702446a423c52300ba39fc6d48191094651348f58469005639c2417c8cf101120362309070901312d40528bdb23d11f2e16d8a5a8f732f1422e83e32132011c20d94ed00d62d1c88f8fc5063207f404f47559f6e0acc7d5472380ba14849858f0f1c0604bc46946539e3a3eac708803724f9191e705856982ba00dcb1c454580ba24d46e7454380ba38447db8f1d025e148c09f436d8c621bcc1b64507a0a202b220ac4c32a72355422584a114090f66207805d02d6225c8318f970312106425d9627073314a43554331877610ec225903f2d0a3dd218ac63908360f745d88399168e11743e54279814a09e433f88cf0b7e4e0213cd10300a2037c33f85bf0ad219f4085903d184a240a13bc05108360f745d88b47077a119422e86810a860f620bdc51b21ad04fe0c690910ed2471209bd00b2971017602e90db027e499c18a813704f205ec0c691350e9e1e0c06995d51bc905ee0698dc6826f04fc069817b08a6148c88e82770bde02dc14184c3062a017409f926721b6370442b81371b92153c05984a6862b017409f817b0752099605b825f9a82097c93380d302a6094e20c888282a7037c0b9804905864394a0b950702a504fe0bd80b7066201740bd90db0bde148c229911d04ca194c09f8d9704a638b412b8e391ff238cca3c85712369094e291817b08a644746878e38827f0174329826502f6130c13b83a9073602dc05280df02ea078484e93bd062a105425d81d921ba2af47598d55061616a40c491350e9e1e0c09f8253199e0734406431582f60e6c2d98314882b1054670823d1c8e571cb1291c0862b10548d6940684cb148c0bd8453223a130c13b84150bde02dc13287a1030e0c5480d8e370506129e2948a6c84cb148c13b805d0bde02dc3298283213a099425385070c6614a45fa86271cad141e02e86530bde02dc141909d04ca129c20c84bb110209dc291838f0a9e029486e85db0832237c0a5c5290d562f9c0a5819f18722f72132c52304c9129e25380df0ca64274052817b082a04b42d9816d0bfa12842a285068bfb0e6c98c45458bde31240219479109a281a283cc671891129e2f780b7050609dc12e85230a9d09963918137109e09947284315832253ac96e80be80bb02dc18a80a720f60172218c507064d017618a805d21b6211c21880d3062910c6291817b08a6447418a805d21b6373421896f70b4604dc41288c688630c5402e90db0a4605ec229911d1b9a05cc1cd84151bba47042fe95c6862b05ec05b831509860cc218ac17b016e0c54198d60500490c5602e817b0a46114c88e83152c0a38ea18ac431066201740bd83a9016e037c25385a3057635540ba95391eaa542c9de84bb097a47740f086472676195c09a867705c60c5442f905906c1129e29182770bde02dc191828304c6153a218c52302f6114c88e805d0eaa10c471d8d231a4a3ba42d7816b053a50bc3318545094e12943dc884b0d7910c62f780b7050617bc0bd83a904ee148c229805d0eaa168c7aa8175014a0e6c20a8261171a292c5c4843102d64cec72585c311d2571a3aac52304ee17bc05b832304ce0a0c2a7cb8d086a2e1a198c05d02f6436cb028da680bb017405b804b066201740bd90db01a6189413b84db114244d46eb8755159a1e548c244db831206340c88dc726fe3812198c05d02f616ac1d490db082a148c2298d21112a0bac88485ef01a60cc45668dc1104a04b2198c049014236fc6ec88631ba205cc06f8f55083212ec417886f080d01760bd86250b5609dc20a80b700ba130c012803f111e314c54390a50662) (ReplayFast.packedGroup 6 0x1cc03f800b0172034c5668df71bba343c70940b98a462b3405c812f215e04ec0f392971dc1079e02b81e6827705fc06f81d9157a0c2c0c4934e8173034c566813b0562374c6e181cf0b5a09bc0c6816109524bfc99187870e9e1d7c05c80072c610ac62299033203236fa09dc17f009202d40698acd01be076455e867f06160d1c0c485bf020a40f40ed837300aa4d32005c07f00e62b3400584510183015c09790af03ce3ce2005c07f098601cc0bf80d3159a02dc00590af0182069c541824305b63dec0b08a18818305fc02480b501a62b3405b80df06820b0c8729417207a0bcca83827f10be0c2c7bd826f269e28cc0d88b3e801701fc261807301a62b3409d800b1be6370c0b080c08017114c80c8dc9001636fa09dc17f009202d40698acd016e037c1a082c321ca12f4a0b903d2a0e09fc42f83472252119c33d813b17a20ac209dc26f15fe2fa40d88a6e80ff01cc0bf804901a65adc566813b1012141403f8e088a0b01cc024817f01a65adc09d8809159a02dc28286030d763bf469e8f33031a556c4fb46bba84625e439a8ee51fb6439a301cdd71be255043148e068a0b05fc02480b501a62b3405b80df105e076455e867f06160d1c0c485a92252112c9a78dd71be215440209541263e55243e2413b80e6034c56680b702761054417845100ae04bc26d818d04de27dc3a890552846242479c44db81763c0a228c07301a62b346fb8e0f1bba0644209826f039e02fc3a787731fd6384a20ace091f1e430c7da4171882612acb33939a827702dc09d81a700e605fc0698acd048605c40978f7b05b606344d29417207a09fc1378ad885b73dec09782db1e02430c78c42db80ae2a8404189311dc105c62b580d302e20b6a172c22f15c50b6e1218f7705b505c60698171031a0b942288629082a06fc8f244519c1a37d403e841309560e6c72a44158c522c74afe42e58ad628a488582b191e237d20b8cdc3153e372a09dc07302fe012405a80d3159a02840538323016e04ec06f882f06820b0c25e90e50256505c81e82f32a0e217c1a391292676119c0ed86590cf625f4378805505ca3ddc20a81710eca1e741588adb03622d3220ad289147e180c7d942db89b6381c6eb854b15c501ce05b807301a9024e90e8df280e701cc05b8093178a0f8c2258415207e0b6c4f8845104223c6c1598fa888a328141f483c685b72f1422e8465083605d40f084510d0212ec855843905b510560498bc508960f8c03984150a0a084429188610d760584aa287eb1fb63f2c98d8e6a8d7738cc9878e368a0b27c40494415978a117423280b7014a05d40f087b908a20764340830b19b64d24674409380e6141435d84150125181e0b58b8f05663e0a049c16b221e024c7c382b30c0d024e0b5910f02d602b43a487890e82024c6998efa882b01cc35d8505016e05d40f080df02ea4ef4052816b0086148c26180b7082a12ec55e8d551d6606241308b030a0e295c0958439086a0b6c9ed441581be05d49de80a50086535420a856b160622547c3930f1f2922560b580ad0ba63e4c79a8d91045e28fa35dc50500e61aec05b88951c62399472e8ddb0952103c8e64895a0322e32401cc2710c24c544a0400ba63e002c3de46bb80e6148c2618803097635542b582610d762f1c21a8bb2900714140398941100622524a0ce61261e3972401ca9f120914161f082110a09181ea6a8f028a0b106ca76846900e60f8428291f7016e130c0cf81a7114206342918b13262a10e47ca8f930c522c52282c0b700e6130c0cf83e129da51e46678523171a063498a8c4919663994314850b0a0a30d44a0860710052e365c68e3a999f02dc03984c3033e0f840d388611967148c5898439162a31243148e3b262a3992624ce39262a398a0cfc3e100ea106c5a394ed01be05d40f093bd0e5611dc171819f157901ce05b807301a92ede33f85bf02ea07844a7827896eb38149858dfa8c1316fc4a7407396ea01cc30483e3219631241088b7b02ba4f1cb6a8bb70e812dee5bd8f1098930f8c8658e351cd25bd43a987fd20fe08447394b7580e627c61ef88e187c608421efcbc521321fec1f194ed1c9240e43dc83df03f22382304cbc508ba426433d90cb016e02940ba81e10f7211440ec8681061635a49a48d7e88a302940ba81e10f722f1484c867b01be4ef434a845d07c6014420d847b0c1211448e8864518de14c4033808713e210e4829460982ea07843ff8b750802187a039c0b700e6035205dcf1b21863732039c0730c1239dc7c78fb9007e493c7a4826f015641b43a4874108961e247ed95391e2a063405d8fdf017d182605b8183105e225c62486091f0e5b547814609816e20bc0c18609007e314c95b927d1f51314e78d930b1e193126737930b0c1239f25bdd30b1e0d01ce0398b7b1896312405b8efd278e1d243a08789017634f497e4c49a7f620a43a487411e2623a63c4809381764bfa039cb7b016e037c0ba81e1277a312425d8abd1aaa3acc0398c4b012623a2625ce5f153e39d2039d47907c21a340394c4982ea037c9de80b703c211dc472c6b111ca20a47c5930b1f0123964728fb288ef010ca3c94ed0d1a160423b847d05c612f47594b7b816e060c417889716f618244d9c521016e069c4508c29031a26ca614d6d51f4e20a47c148a191423bfa4d9c9050c62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e547d487cb09b504ee0b8942302761cd40c68fdb1e12103c41a41719dfe0cd47c1413b825e508c01d87370e7642243df90c5081e0eb4ab28f08817302dc0398327034e0604005807f014200b40968079228e02743d784da813b02e45508b79013902e677f8f930c52594204ecaa128463c6439b815f1a5d01fe0398049005a04bc03c800b0a42064486194e125ae1d443a9815b20aa1f3486296b71fc207241c7915b1eba01fc7b380c1062a569a03fcef31ecd01ce869802d805a01cc04e80d301b202e4707807f1bb102e60168073013a0364069800b01722dd49878de31f8e380206ccbb11056131406040b98322148406980b70986423c8cc8ef312764e0c05c843522ae069c9858fd315c1027605b80d5001600b403990cb21320f7c04e812d01b239f47d48fb502d20efa06cc12d0a7e0364291816d27663f8c72340d99e8a03647cf409d801601cc1ef8bc51226432c0168267013a168c228838f02763e8a04ec00b005a099c03983df178a244c865844b013a0e3c09d8fc708260f1c734413b816e231c236913b175502760c8809d261e40fc728409d9ca63d8c2228f2680e700b4005807301a602740968e0f1be637642698e051c1e37cc6ec8551016e0c9c0d38dc9048615ac706818d05c90276016807301a6002c05b8521032202746ee85a31bee01045fd8dcd064e38240b69334813b01cc0698049001605c2039c02d213a002c133809d0b4601cc09d8e7d155e3ea209dc00b016e11441b98603034e1aea039c00b013a168c20d83e12bfa01cc291816d028239f47a78f951f7e153464a409d8016099c1b8809d07d604b41c7876502d202b43a487470f6a43143ce85230d7204ec0b79471067612840c496168f3b3d147c5855124d11d967238e6109a639ca1f5c52103221d9447e83eb0ee34c2c7b147658d623f1c282409d86e2002c13380b70c06069c35d809d0d9f30a4450409d9c8e3984430855115d6027457846bb8a4206442958aee8c07106c1284505a61639421b8c0430016099c20d947929da0f84afe8371025a11dc291816d10f239846c893b288ef3d147398f8b249e3eca1b8c4690a42064444e83d3039a0dc47e391f71de2395c72787711c7d0dc605d837107d705a4056904f17750dc67228e5f24c239d205dcf591ca63c9c9278f6e805b002c01685a301760dc40698e0f196e14840c88bfb2616373418a8e0086e302ec016800b016e03542d190cb07be0fac7d1930b1f6902ee005802d0b46013c05b837101a6383c6fb81530a4206445fd80ba86e3002c01685a306e2383c6fb90731b4d114698788fd1cdd0dce03985a286e30dc400585a304c60dcc03983eb82da0efc73788fd1f510efe987920d1cf90dce20d80b7111e02dc0d3800b0b460e3cafe8c53031a2ba404c84350e1e269c5778481091a2bb21b8c00b0b46106c1f095fd00e6148c0a08e7d29aa3e520a0c1911de21d9ca3840739f6a39dc8398f8e805b013c005841b016e00b403980a101a605048138373109e0dc45ba43738142106c23081810d9e46249c3861e8283106c005802d00e6034c0508ef3109e05041b8c52310ae31dc09641419de638146508de5062a05246e34073805a002c05b807301a9043eb5787b880e7432c1ef8073021e31dc52f8629117d00b6027800b016e00b4069814082e302dc0a0c15304de0504ae58df2828309bc2d68191082602fc3a788110f064bfc0088171028237820b8c26f0b5a4b2c0b88dca82a721ec0b98153077d0b6e2918c77025a297c3ea86291e3100b6016909c84f352e42e9812c842729ac7cf41ada61604b2016c04f001609bc016852318ee04b435c8a5f0c5206b410985af10d1084e291894108a634a20d6c06b07c217c473d413b871e1ae40b68a5114c21c5c52b410f825a58cc98783c71ca100b6005826304de106c05b802d02b604ec087825105a20b4c43a81a71ef104ee62583c7015a104c3a48f8b2b063eca087c0b7035a02dc0d3800b04c657f41f08bcd031a10dc21a8af315de18a429088be805b002c131826f016e00b415582a705aa0b44169887518d63de2039c6b11a660f1c2098f9e805b002c131802d00e623941f084770f42294a039c00b04c602dc0d6889713662e245ea86290c6214ac5e4400b80e601240bf8acd01a65adc09d84ef1012002c0878f7b025e09bc0f38f490a46020c94b873511223f6ca58410f80e62b34005812f1ef609bc0f3807d0c5223d4041400b80e6034c566800b0276084c70993e905620dc470083eb0b52017ca578621021d084e039817f01a62b3405b80492d6e002c09d82431012084c291827901b20ac46ff86310a5218a41178b6e85630f741084279992201f431486310a52084455c83dd02c209e46df421384de16b47bb8dd71c0e475431490110f1a529a09dc00b00e605fc02480d32d6e2b34060813b056204bc10981e71e864c3c7a742b19c1e0dc4700819107e24194a5f8840827704ec097821300ae2b341378c5503ce3cfc2078f7b00fa18a4a564213825e079c024817f01a65adc05a8acd04260ac47a28f3d1dca14840c896bc8563028405b84610d9e4fda109c0b71ea60b0c7a28f3d09421484955413b959a034c03f8f2a8183028477982128173375c7798f2a80ff16b413780d923aa37f43c4819108263bda005c073159a01fc00580b90182) (ReplayFast.packedGroup 6 0x148c17984c5031a4244254813f13020acc3fc84d309fa136c5178bc507be3e2227ec523027e104c81f848909f9136e3aa83511f2d134e02181a70a5212a42919467140a035c22584951632042c3398bca898b017479184c5241a3c3a262c04307c251e4035809f1f9242641b9441588962f121efc52907c22c4a179c05d00160614043802d1c7a12a474283df05e639c21efc05d0016061404381c5016e03540168e3d00860f84a3c806b013e3f2484c90191ccd0dc673c8f172daa3e92179c40f00be47320e2c00b030a021c02e80b701aa0bcc1ef812b00ba0d641b8841501ee2f142628769038a063479183731c79131602e87432182131409f93b11e09131671e931d1ccd105604b812b00ba02dc20a818d1c7a52e43a390c503960e2c141832c882b07145138a190ed210e43a18a2b05160a3ca5c94731c790dc61ac8e791e2e063428342f3816e035409a82f300160614043805d0ade06941bd837107bf148c016cfbd1cf200b478b43718312025c095805d06b20714196876901ee1d0c5e2837107be114c733813f1e090f7e73c93fb1f210d661ac816102d638f21acd66f1cf10bce05b82f301a90cfe0b5850685e7026400580b705060174043809d034e09bc57d4087830a002c02e80b7014a037c7aa8175010e2b3402480d3016a0a0c1a082f3020a0ad41ac834703b24b1c1ad9391042e09bc3398031067e2d0a179c087009205d405a80d31eaa02940c2800b016e40f417981d921ba0d1c2e1948522524cec299882b12050bce0438175159a034c81e82f3282e02dc02480b50682002c1418f55030a01741ad86fb2a0e4b1c1a3834b22520cb420a826f07bd1056a60833e87bf2bf40d88be6867f10e4390432d948610e454a8a6d051228f2043c0b701aa021ca8580b702ea037c0c2800b00860414141826107be076419f832d04de27340dd8b84865b02dc141832c87bf002c05b828300ba0d6c137854e810f02dc06a8f55014a002c1ef9099010e5a0c86e408787be2f1484c8043016e05d40f08f5501be02940c2800b00ba10540438c6f270233b40b58d82882b0d445e29099008602dc0ba81e11eaa037c052805d010e31bc9c08ced241a35d21efcf55014a061400583df267610542e190dc882b112c02e903929da0e5420a83eb08a340fc222d25b1f5510567db8f9112363e921efc0a500160f7c0ec808717da521486e43dfaa7205d40c2800b00ba02dc1ad8ab5094212f47e294ed072a0f7c1f5816b08a650ba1f5c05d1f2e4c3c7c443df80ba3edc7de8f911f4a401c7a543c78c5244821b8c3710a520f065f8828916c10dc65a88be5183e0a2c21c8c2086b714842918fb6830b0d6c0c28371016e0d6c363800b030a034ca5a805d034e027405b828300ba14ac1378a1d15fa14840de8f5103ce38421cac05d0d4a39fa1adc0b700161b1c1df835b00ba02740d381830db60e5429593f7172a13a423184b30d2a3f0c21b83c707820dcc0ae8a22878f39fc2908b12877f060c1b8c6db24750d6e36381830016017405b81a7013a0d6c1b880d5219614ac0e083bf07833c8c7ce92b71f81070609581c112690efe865805d013a060c29593f706e605744c88a2720721484a7686ce86e73c144148f2086e3060c73f85210a5624d406a809914b50d6e0d38a2101aa432c1b881bd06b50dc61b8815d1e3a3c1429093fb209e07221b8ce7f0a420d6e2958b0c865b09bc52542db9756123c5d7409d831a064478e407f88a640ca016d3c70e9223a43a0400b805a002c05b807f084a04ec04e41718c6214a4402413b88361c3c60986310de614a410885130a2a110ca7491c2813b01fc069802d0016012405086310a5220140c096b7116d01fe01680b700fe238406a407f805a02dc03f80b701aa00b4005841b016e010c04e813b0c621bcc29482111152022c04c82db0cfe43e45f681710b7e0e5c16581da85b7061c60985150a26048487241718086037c25d8bed125a14540ea90610c2d04ee04e802d001618c4379852904221c9440290df013240841ad409d805a002c05b8603013a036660987d8813b18c456987d92afa1b4c5ef407f81aa0f84108407391aa0352016c00b016e00b4097807300fe027409d80d902e20dc416d800b005a01cc04e813b00fe0cb409642db816e002c016807300fe027406c817102760284097841b109e0b6c1b8cfa91f6a314c207878a85b702dc0d3812d071e04bc03c837105b6063405989a7221a2ba216dc2db1e210dc605b81a7025a0e3c1b8815f078244340c68a2086e32214788417180f204ec096812f02e23dec19680831f6a1cec19ad0c529390cb61c7812f1ef6020c39e873b0f2a431414c949d0c523eca0b8c04902e602d416184bf08023cb422e846501be0284813841b0c3e229c8d781d72bc214f481181fb086e01dc6a48123258d0366005802d00e6027409d807f025a028403c841b07ba20ac06c884f02e2451c19680b3234a04bc4ea432d809202d4100832c82e301240b996b7062904ee02480a100f2106c847846123323bcc0c09383086e10d48f184ed141620e48ab9439270e02e625893df18e646bc37e8960813b00b403f80b90276002c0968073016e0274024807902a504ee03c8f95215e105205cc00b00fe04b4039802d016e0c9c05c813b02e10b960af8a21221a26420b8c12f00f2)) (q (ReplayFast.packedGroup 6 0x644291811fa23202fc3f5402d810e002c2dc80a50836101c25a84a10f3600b408f8e051ce63e2c0b4963a823f14840c880bf0e82047c0b492d7276237c208fcda12186397a016c00b0f3616e4052841b080e128425e84b5010e037c3178043005a39cc7c582130f3616e4052841b080e12d46bb84bd0c5e4f74a7683e100d6047c23b402d801614840c8802d02d202fc3b390ee817f104c3178fdb0fb602fc28082690dce2b9a016c323001618bc01694ed07c2235423e8c45071e1c3c5854087801616e4052841b080e12fc3cd862f016e037c043926704be01240b98d4912e606de9638389044d021e00580b7010e035402880df0c5e0294b7883e3010a0b1c16986eb03c2473c581817503e6351a0c2cda3215e3982043d09d010e002c2dc80a50836101c25a862f27ba1e6c05b8185025a05d40cf81e1047a06dc0b594d5241a3e0a0dbc941120a343c7234185810e002c2dc80a50836101c3cd930f030a06dc72890031ead06de25a84a1083653b41f084691de2281c8fb87eb02b644647274185a61e002c2dc80a50836101c25a862f27ba1e6c05b8175033e078411e88fd1c8625046878904810f002c05b808700a2035405dc5b9014a106c20384b50c5e5bc41f18085058e0b4c37591cf130e35e2043d09d001616e4052841b080e12d43cd80b7010e04b47398f8b033e00fc90d8f9e810f010c06f800b0b72029420d8407096a12f431793dd0f36021c6a2877129da0f8403580bb023f3f1404f81f71add021e2098191001616e4052841b080e12d4250879b016e067c358826f017e1d3c3a987430ffa4fec8328f80810b16e420d862f27ba25b484c402d9ce64c44734400b80ba002c0168087010a06dc161838f030a047c13c852305ca081479142e582da148c02e8a671b9e42bca4e82e51e0909e6277838f00ba382c78b8fbd10a604bc0af8135a2ea070a08fc38f00ba04d41ad827903ce299c08f8f1c86630e3c02e8f1710a62a1c7d242c380ba3dcc77c852301a6218c6f641b7810e00b40b981b7083221f20dbc087009205cc05a8185036e0e3c042800b00ba02dc1ad81e7058612841988e17023e3f02198c05d1f8e222c70888cd0fe90b96465876883cf0174705811f1f6d06de0428087005a002c02e8f730b4631dc0968419225d0216043802d001601740c281b703ce0b941c7818128a6454422582f323f602dc1418f05173a0212179c0b705060e3c6e7826f01090b9602e8ded1df20634a298f6104de508c3a689f683cf06dc0c28087005a002c02e80b7034e02740f3838f030209e4097811f05ca3c7213cc05d1b9e052470841e780ba002c0db809d030a00b46f68ef9025a148425590c323d63d847798f6a836f021c01680b710f506160698087816e021c06a411f825e14840c894e1250a0722043c02d0016017408f8087030a06dc0f38fbd1e46148c0c690910ed235ca0f3c05d001600b408f8087030a06dc1c780430f4202b43a487470f2a43140f385231e2e0dc40c683e100d6070c38c909483cf01746b98f170d724ecc2d7853f21323c120dbcf731df2148c2548981140a10547b0418580ba3a1473c8e3d1cb6148c5334087823e00b4005805d030a149402190cb03ce09e41c78169010e3c8c7ce818d283a418c3a487471f621e5486283e100d623546b983730385021e0b4838f00ba02b43a4879505e60cc40db849320c6021c83a8f8924ee01ac1b9c62121290cc60b480ad0e8e431402e8d7306e50bce0568747218a01740e1818d06e509e602e85a31ec220a47be41e7a19601747428e67153e3a0a0c2c11f005a002c02e809d219606140e2838f02d202b43a390c521de070c290849320ea3e5a0e2cef9025a4adc7b0418580ba38f472d81491cfd04d602e85a31e4605247e0411f805a002c02e811f083204d40c2894b038a3ef42d1852329721d1c86290ef03120e620e2c05d030a010c05687490e8e205c3c490c5201207141c781e70312071c831852311da3e920f3d0bb12b1071620c80a500ba3dcc29194d51ec242641f1833121ba14fc3108194830b3a1473c8e5b0a461ae40b6818503ce13520c2c16d071e1fcc3fa87b50ede0cec9099470826b047c20c802d04a1047e016800b00ba047c09a894b030a07147de88fd1f81071602e835b015a1d1c862900921de06447db96850896114c5e28f96830b017413c8f72826b3a140c28e78823f04d4016800b016e010c06f8177216a2aec86481051642048c9208679023e10b404f4135805a002c02e80b7025604d42618523038a0bcc74285a32c96441a179c4ef01be148c261812b05e6252ca5c85070e8e06248628abd03960a0c07b838f178a3d847ba8453012e0f02179c5231cb605b445181e78896114c5e28e66838b00b4005805d038a061474241c58a46130c016800b00ba52e447e8747025a43141c7894b0395061672d8fc71cfd04d6095802d0016017405b8135027e39e47b9894b071e02b43a390c50396070c28d835b03121064355413f896a05dc91a8abb1d6637aa043c3e100ba418c7d7926b1f1100b600580b7030a021c0168acd02fe034c141813f0a4607140c6816103ce069c13784a683cf02dc141826f1439071602e8dcf025e071209fc05d1c1604bc09f41c59b9e079c775413f9c16079c7a5402d810e0614005805d016e0d640e280d5005a) (q (ReplayFast.packedGroup 6 0x11dc09588d281e318bc2dc94ed28f215f436c94fd0bca0d5c12b965528d259fc2b640958016022c04a80b7003a069c005841b0c5e16e436c94fd0bca095c29f898f035a101c5bd948b0d610256021862f0b7253b4a3c83e10632254c39591ff0afa0afc15d86d90d7e1792045c00b003a02dc113800b003a022c0c180b7034e225c20d862f0b7248444ab8095072e0b2c4c440958c5e106cafe80990b721b5ca7e852b03064f7442c84070e622ee412e408b8086007400580b7034e022c44b8c39012a06340788bdd144a146c246904b01322642078c15f02ba14140964095803a002c8658897184e0b0c36b852b29c613b2045d0cb0986010c2dc841b0c5e4f742e286e3012a225c2f284eb04ae0b940c6852b209613a4276808b0132100c25989570d9a3fbc1628033064214c4078836114020bcc19a8131037a2c7c9f28b04866b26bc4d8848b13690bce5138a2d09162892172d0cb112e18bc2dc8c2715860b0e77f930b1df509e602e8f171e0a42bc6e7426585e637b212fc8b50dae14acafe83b309d9094e069841b0c5e16e41f3943b0a521bcc09d83e50c2a084c393857d0da21a541638a96847b0f9482541c1836a26440e08a20844f14a437982130db21b442dc862f01aa1bcc294841b11aa4b6409d86510e4e1a54166907d227d084e2dc862f0bca1c9438f820f86062e9a0f7c1ef080d00b6362841b0c5e16e49ac84c1088653b496c87010dfa00b2102d4ed07a651e20d6c01d100623f4a8e8606810b2f141f18b4b29d900b64c1904a803b002c016801d010a01342708f5302e6498c069825300ba06b40f0803103ce04bc02e81cf010600e439d83351e5d079e02e8e03261e38420f0c05d1ee60e3c0f34085810a00720a0c05d02823e420ecc05d1c224c2c70141cf80ae017493f914312623d4200ec0b7003a03520dbc4f50fa506b6028841707ba2ec45a3802b077a1174724897e823f01744238e7880bf01746d48e7f29c21d443e68fe11de639c200ec00b003a017c1f1943a80bf047c00e800b005a0174b789099178a0d442ac855f0896061406f8199081e017c9858d8b1b123edc7a8816b007a02a47ee874903121e24b018a0506160fc4a4941999f5640fc7d2418580ba39e473f930f1ce1047e005801d243234d200ec02d00ba007408f81851f22399c90e8df8830b017409f8f6902975354705413f80ba39e48578da8810f0174043813f1f223e5c2fb8df8827f017409f90af0283430c7db413f80ba38448018e0a823f002c08f84190a4a598c128411fa16a062405b817703c20174016801d00162aec04382e1017e102420b811f1f123e5c9578df8823f017401f811f26165874708411f80ba380c8618faa817f12d405284071286083a043c05d1b52399c8618e7e803b00b402e801d010e105c20c839501260fac22984508127017405f4087803a00b4052800b00ba021c86e85a90126047c7c88e6707b2048e5f78f88823f047ca6a802d00ba23b4091411f8016029486e84bb0646220446f802d00ba02dc73c852305060e3c137854f0bb6052a049c0a521ba16a425d804301be0174049811f1f223d846b18d6102ea589c9de8eb303320b8c0fd83d928f23e2208fc0a521ba16a4a6a8d811b063dcc11e81d91e960c2c0e78fe4812712ec02180df014a01746768ceb1cf2399c72d823d02ea589c72693bd1d6606240cc804105c607eca3c8e7126ae46e2043c043003a00b402e80870126047c7c888fd1f2d047e0b4805d06b600fc9d88747218a047c2298c9f088a0f84035826f0be1047e5de8fb6812701741ad8e79072a050473f4087803a00b4005805d0126047c7c88f611ac2021c1f5411f805a002c02e80b7023e056c4a5816b03c2021c091411f801600b401f805d016e047c0ba81e1010e048c229925b193e3eaa091d2451f49021e02180a5078653b41f094791806021a08fc03f1ee604b42298c9e817f3edc9858fa48127010c052805d19da33ac1ca8e5b29da51e4043c23d1b1d0076052800b016e12d40498323010e037c0bb90b500863acc20c813f1642541c16e8123020a490c424801d126d024e25a802d014a002c02e80b7010e0fe406f8177246a42d40218eb3082e106455d950705ba048c0828849012606b47b54093868e58b2043c4b50016029405b84070b7605dc91a90b504a2083c93d81e12cc6116c4a18e5920860b84a76847f157500b600580b7010e0c8c0168093009a25cc05dc5b9014a106c20384bf0f3618bc06f81731a9206da049c02d010b0994005402d801600b4049909d014a1e6c31796f121322f141f18047010a037c2ac844b058e0b4c37591cf0b0e2c0c5ac8ce3207e3612049c02d0016427402380ba805b021c00585b9014a106c20384a10f3600b40b680bf023e06148fc8092823f002c3cd85b9014a106c20384a1010e00b405f816d0a460c8c25e862f023e47e406f8043071e50bc056844b0e821d1c3e490c52012072c268812b09121acc085940d0bd217949848f83059a323ca76411f801602fc0b685230646106c31785b91cc2114c88c87eb0fde1f043f0838f023e3984a7683e11cf611a423e83ab09321c3c2cc8c1c823f48fc73540bf82da148c0c892d7017e081408f8d9c817f0644291903f0ba602fc9bc876700024aec4b5420582da148c20d8205128205061f08140840b) (ReplayFast.packedGroup 6 0x25404e82b30ad25bfc701409d80ba191a04ac05d1e2e48746e7409380ba38f46d480951cf1022e02e8359013a047c2a192d71b9e382c84887f909f9017e02b800b211e4664230805f03024e0c21a85e309d9017e02b800b08c250cc02b801d005a021c779805f00ba1c8c329405f80ae021c016805e810f034c0438057001600b400e83e328762f1422583a900ba0d440c281992616136c78e4087a196015e016801d0016017405b808700ae09e4045926704ca024c7c88f610a460e3c5ce8918812742bc0494095825e148c94b4093831a017470580931ee5022e00e802d010e015c13c805d012a00b402b801d00ba0d64043813f2c76052a02bc08700ae007400580b7095e022c02481812d6e106429288c12cd5022e00e8057005a021c005969b00ba022c78280959cce15a46fc408b8a4a12bc0459661031a01746d48e5b012704bc01d942321120c340af873707d2458a045c05d1c7a48942a2408781a6015c005801d005a106402e808b010e3c147338f910566048a043c05d06b2021c01f93b10e8e431488790751e2e063493e8fa52aca0f847b9948124d241d429f8453159e3eec9278f4a81170174016800b003a015c05b85252d36022c7828e672d4e3d845ce920d2a5e3e2431088d4811700b4005801d083212bcb4d852500ba022c28a8fcd2cc202dc1418e3d1cb60634137830d15ed022e01680b700160a0cb4d805d003a304c842808b0126463c787826f2a5a3daa049cbef0015022e05b82831c7a03a472d408780ba38f480c8e7880af002c00e802d00ae499c05b81a701a6021c049808b03020502045c05d24ce498c04582648127017404e8f051f2e421c7b0408b825e00ec0e74087810e015e05b80d5001618cc005801d005a015c1fb8403008607640e28395012a024c0a4853f0116100426c8c8c83b30f84a408204838b017404e8f051f123e5c98d94bf20fd052602e809d007e0ebc93487bd02ba3f6c98d8f0e80af002c00e802d016e069c02b9267010e034c0a4814180ba0d6c04e80b7050609940a08afd215e2e720a4c1812a09021e28d800b003a00b4933805d01a60994097852b04f24a5c0a04057801618cc05b80d5005a002c02b808711aa0e5404a80930117484436b968b07f21014ada843b0e62250a043c0b701aa0174016801d016e069c04e80430a56021c1f0841729da51e4a4088a507a5021e0c280950125015e0058633010e002c00e802d00ba027405b81a70116034c02b83e503b210ec097840916264224290803b1f2d022e05b80d5010e14fc005801d005a23541ca809501261b5c02e84e509d2112c0ad8183053a071478281491f2d021e21c805d005a007404e80b7034e002c045808724ce015c0ec83e5025e26aca0b903d2056443414389ac80af017493380490142319c13285d900ae04bc9c180b50282056c94390af1f2d021e045802d0a56021a045c0d300860174016801d013a02dc0d3843501160e5404a852b01250256a6a83ea8117105ca769479050652041e98fc9115e227c1458898805b007400580b70b7218bc20d802d011607f404a875701aa499c09d89070de62ffc5398726812b002c045801d016e094c04a421f8a1243420fec529011506b621a83bc83230afc0c3408b805a002c00e80b7012a022c098c41b0b720284203862f27ba0ffc9ac80490322409c96c86ef130a21ac09881fb209106462dc841b0c5e4f741ff87570142101c1ee8bb100ea117426086ef0d8a2b9c13f83370359022e005802d0116412c1f2800b0116106c2dc80950142101c9338049005a18bc00e80b701e206447fd8f650bca02cc35184c1130a11044fd4191816e002c0168095011603c4825841b0b7202842039267009200740d3862f131e0964544939d12ea1a8c1e884c1130a1c6c0fe84410216505c886827f074234dc0c681910a463c42078c41b0b72028420380490c5e4f740c084b12d6e34fc4ba857d22aa0b14276408b8016025400e852b01e2022a0d6c61b0e4104c630a861912ea1bbc111821f130a00ca045c41b0b72028420393590c5e022c96c82590e024e72078c00b005a0254295841b0b72028420380490c5e02dc21a807501e23fec2f280b30e021b14573898504fe505c87240f1803a002c20d85b9012a0284203802d0a564d6428d8049016e18bc9ee853f131e498c12c895b02b64e7435987170e221c04573891104fe11042219417016e00740d380f1031a064454193471e2103c658b8487091e2c42066c7570b72106c31793dd233211842ac916f26d1025605b80d5005b034c016408b883616e405084070c5e4d644c792d90e021792033c5590b72106c31793dd18e61bdc96782d312f500b605b800b003a089c016401f803e009c066402d8016106c31785b9012a00b484c83e32de22f14825845d010a31cc380825d273900b6005808b016e00740d380950f42061c2dc862f083603c402196e727ba06b40c68873080e4d6496c86ef0dea13044c284412d56043401680670fee1792078d4ed07c20c64395847d10fe266a04ac00b0b72106c31793dd016e02542f3909907c62f1422e808518e61bbc4c592ce812b002c04a808b008603c409842bf8c5e16e47fd835d0bc906b66138b7b29aa0b0a098c00b083618bc2dc801d0db253f42f282570a7e59544c781ad080e2dec35880271632)))) (q (q (ReplayFast.packedGroup 6 0x2c764480380163afa3ffc00b1c451fe60058cfe8fef002c67e47f580163b2a3eec00b1d691f4e0058e888f9b002c74547cb801638623dcc00b1d2d1ebe0058daa8f3b002c746478b801633ba3c0c00b1d0d1df60058e928eeb002c74847718016344a3b7c00b1c391d9e0058eac8ecb002c7104763801636ca3b0c00b1d851d7e0058d048eab002c6da4753801636ba3a8c00b19051d3e0058e9a8e9b002c679473180163a62395c00b1b591c8e0058cf48e43002c715471b8016389a38cc00b1b291c5e0058cc68def002c74a46cf80163b3a35fc00b1c3d1aee0058e288d63002c71246af80163b62355c00b1da51a960058eaa8d3f002c758469b80163aa233fc00b1d81194e0058db08c8f002c7624643801636da31ac00b1d75187e0058ecc8c0f002c76b45f780163ada2f8c00b1dbd17760058edc8bb3002c6dc45d380163af22b8c00b1c3515be0058ea68ad3002c752455f80163a722abc00b1d3d154e0058eb88aa3002c750454f801633e22a2c00b1901150e0058d088a7b002c68d450980163432282c00b1a0d14060058cfa89fb002c66044f58016330a275c00b1a2113860058d1882c748249548162894f0aec253820c89b704842ee90be89b31abc1bf44d385c20b7416c82cd25e2137a262c6d72895129e0ea8642890f0a3414789b888ef12ac0c7907f1a72480c3fc41e3895216b4314854b045e3f9c409881510321dd480487970ec6078c268829906160ab4359838b06c10f3631483cc839f05b40e787b50f661fcc40a91b286b74dec3a390c506b511460f28744883f008400a810487f3067497c43a18ec21d7c3c4874712524ee21a3c00b008a188431292770a5610ec46a80d307ee0e8427484e70dae3b5c7648e290db6168c0b489130a420d1a1d0c0450c4214ac21d83f701a6235493b86270c4a00941d083f9088a107c4899368888b002c76a441f8c422354210846d083d10860058ec6883f14848658177034e2a0458d43f98016432c75f43a180160dbc76b8ec90016056c9d887410fb641fc0bb8e9486df1b5c1fc83f715950bbe23696890c250abe538826c808b0abc17780d100163b3c1388d091a0e0e8402286250b56034c7118c010cea0e3c3c7881d1d5a0a4c13682291d86105c1f0947900d615cc04f8f5b0c023b34373852910523ae45e290990aba10ec3ff80eb06dd0e8606880d3001618942d58e9f1c464e5c3a488171fd2527c29f90991d710ca62a5822f0d3a172a177c2af01a2002c1778ed11d9e0ca475c96f123790ca6319800b0bde0a0c2d982711722034c711867522ce1e3c74f825724510bbe068800b0c4e3b3a157c00b1b6a381c31382af019e3682157c2af1bae298c9cb42af855e382420f8749102e3db47f486630a7e1e24411879503ba09c46008865274e0a4c17781d10d360ca41d08df10a9208e441e877c8743454c70383dd0741107e9fd8df11c0e292440f90111bf6203c1ee91b711d50abe0058db5055e09c414a878f0f1a1d0c3c187dd2942375c0678da127f637c496f8e07074309b46fd42af87420e3c6f2825703ba17141c886330db22f5c15782bb17311056328863d0ab62efa209ce0d0aee37f214bc22d052d103e32684b9081e4594287440f89721a9c20343eb8ca2170c5544153adee20940a943e786be0d8c07f80ed00650bb63df82ec87bf02b47ea8f6c87b30f7413fc05104fe4b3a1e8c6ef25b10f260528ff687832b7c5aa81b9169d0e86703918d1bad0e660058eda86df107c31880d128f215c42c2836f05ae535c28a4395895247e21c4d4a9213e222a1b9d685213e52a21b8c4ab07910d76191830d016e26621adc523219d0d66313959e868f11b45594337815a0b0c3a44335825e57ca198d49d21fa4d2a179c2bb05850b963d382c384e2189440b87950f123fa41498fed0a7e2f0215fd4a9205e203a15ec237057a00143c042bd84e2189c11b82930f021e440049080856709c4a5e800324110796116803920aa1dd40f2429d88a62c92143c625295254dcac9427f88ba0eea13cc5b927ba25b2137c0a524be12f425f80df084218bc2dc93dd009e210ca3195331f9e17920abc0490142106c0b980df097613e486e842501a602d40ab85bf068e041481e81db1205054e02480d302a50996317843284a7366411ecd0f1b49088e1c786b915450816a318f6483fb54242a941e7873646fa0f0d60b1ced02ee93380491a82096405d41cf871e1ae419d41c59ba637dc2b58df5048618c47e84199a596381a0c6c05107ba105c5d8802b290222ca0c2c8291c29052e325869f25b104fe09f88b082931c0c30d4141a056214209fc8dd051e23ba091ce750a9a391208fc6770c6903c6074861b0e4d03a6368841b0c5e16e437e869506ce2ffc79b40b7ab66155c203409daad20ef204ac0570b7e117a049d3811761022e2dc841b0142013431793dd07ba20ac638896d0261021e21a8b6e80bf0604024880901a65ada02ec05d0a5608f202ec52b01e1015e05284b5080d00b64178602803b2ea45da828d170d002e02e800b003a00b402b808700be022c933809309de025404e852310c6499c02e8264813b499c02e8d811b063dcc6a5815f0661025678b8dcf1e420af477c409380ba499c4d0835b03c2079c09792971e3a4c3c787408b80be021c02b800b005a007402e808b0126) (ReplayFast.packedGroup 6 0x18bc2dc85e501e21b4404087210c5e16e420180471ff6095c3b787cb09ea2174358802512d21ffa078c5b90c5e106c9ac85290de603c203bc04701021c8404d85b90e2e13d420d80770d7e00943ff80a50f36101c358813f2a66210c0318764827f0204390862f0b72243204dc0810e4216e420d804709ea1c5c2ad856108ea011c2b0855b09ea0204390841b002e1c6c01287ff0b7218bc3e5809b273a095c10182010ede1b0c186813f080e21740a5818702cd052e20d861b1b1a1bbc86a9173130a042a09fc90b1172248c30d859f0e12249a04dc0810e42106c00b85b90c5e178c04d8407029204fa04dc0250ffe1f2c25486b30bc6011c027871709ea0204390841b002e16e431786a314fe518c0a49173130a110c04d82bb20be2cac3b7409b808e0204390841b002e01dc35f85b90c5e00943ff8207021a07540ad8975209253b4aec8718802f011c040872100ee1afc2dc862f083600943ff814b0432005c3b283a300c61ac4108809b1881005e02380810e42067c3628843002d067e2dc862f273a07e42f2414b80ee009499d9021002f01dc35f80810e4216e4317841b004a1ffc0238017047625d42c383e129da50ec234819f0d61005e03b86bf01021c842dc862f083600943ff80470e2e1c644388ac52696415c3e189070c324024358905b043a53ac81591cb02b6005c623898524bd01de04087210b7218bc02392df2de2481c2b1922b0eca1c6c38c85e501d20f140fa80770b32052c4388ac520de415c41083670d621c0462d414b846e10d45b84077804a0204390862f0b72011c2b185e5240e106c96f814b0e365bc438c823700a613d438b813d080e4e040eb95a30afe050403b812f138901de2208871158a17ac03b905710420e9c8b941f5878a0204390862f0b72011c2b185e50bce481c20d92df0296352438d96f10e3208dc3b7876512aa11643588913029211b45b48c15184607d41928c0888b3106c29486f316de186c9d143c5804a148c3ff4081808e1c6c04086bf25be5bc43b291410e31020638d86270bde00943ff845301021c6411b934b0f7a1f1c39f8633050609c49db8b4917e61ac4183852917fa2fd424b915a810318cc01287ff08a61c6c1d4862701021d942bb85ef04e20a0c5f98bf92676160a040c71b0c4e17bc1f082832ac10096261802501aa18c4040439f886e10e461b408181021d941cf86b108da1c6c20d804709ea1c5c2908459078a11ec24086290d7616e436b852b1772257c2034481985e10d462c447b88f6120431f82cd0d2911661cf86b10a4202043b2846d2bfa14ac04c809b08b231645048913092a20ea22cc71b0a5602043b2839f0d6211b420d86290b3e1aec4618b670b7227b21e2c39f0d62148438d841b008e13d438b896f0c521aec2dc86d70a562ee44b88406873f106c1cf86bb0e3618a4040804709ea18c456986f308b21b6c23f86bf04c619442a48a4717a50e7e040862f0b72090627888b4836f18bc90f408184d6225c38c404781021c8412087650e360f14358846d073e1afc2b8822f036e2f141f190a9008e244c5a993a5074630c4616859307af18c461741b78e3615c41e286b104821d9438c81b71fc1020612087650e360f14358846d073e1afc2b885ef0aee2d8c38c812f010102560528094878b09043b285710e360f142c88720878b0e7c35f826b11c21c621cfc71b1a1e15c21bad34b08a604bc3e390250e7e11a4a8c805507ad009601287208483035403583e1082e51dc120839f17d61f2a120c6b104821fec35f94ed08d2067c1ba42418d620f841e287210482497c05291910f96063c452424187c20f143908075008601aca7684431f8a090404f43c58d621c6c1f0841728ee15cc2b88627082229d21cfc57106ea0f8462186bf28761fea1bac3e10ffe0094afe872085eb037c03187650a3a128c27784c3075213d438b804f05ea1dbc1ba919d080212fc25e90e51f8a53b438c803b0fe21acc35c86bb0c6629da1bac2f50ede037c02780a500c61d9442684a309de13d4590816d26561c64a76850b1d66548a17ac04f00c61d9427782bb12a653b438c934b0f7a018c3b284f5276e1c8438d8d0f0ae209bca2c86ba833f114c251851d00061f2c06f80630eca130c1d4819f0f861f9c8048f4d0936474c38c812b02b653b40218a65020d067e22984a30a3a000c3e580630eca130c1d4934b075a0eac38c803500820f84035857105ea1e4c1ba87e50fc643049db91d30e4205b40cf876e86eb0f8403584530932126c095950b013e1c6c3b782290b32515217ac4530a3a1f9c804849b23a604ac0ad8679013d018e229851d094613f4423846d10fe01841d680010c2634e43e781af0fce126a030c46d0816114c28e84a30f7a1f0c3e487db0fce402430983c5164613ec24c849b099a001c030806306ea1a6432d82f520760e7c3d5852f0c6d21fe25190b7277d000e0b091c700064efa43ed01719e1105612b84148e1719ec54d4415882a34ec55585610e1521ee05188aa90f3014449642978f1a0a5a005c00b245121d60058ff290e7002c7fa486b8016232242dc00b10b5131e00584c690d3002cb2d4863801658fa430c00b2805214e0058d1490a3002c68b484980163402423c00b198921060058d0a907b002c6dd4835801636f2417c00b1da1204e0058e8e900b)) (q (ReplayFast.packedGroup 6 0x16cc0234259a7f657e43a284010f8224942f2423b8056035210cc9db13b2122c4f0420780561c62102d25d0fa2208c136417d82fa0c6a101c41d097606744ae41f588024b620cfc46d0901052e2bb82710b6605261578009189d04f6a5c900b29bd04c68ac93fa81e34f9c3f440e988160bba05dc42711bd02d61bf83210702032a059c18f1dd9022e067802a80bb0114705402b81a6022c015841b014216e4317805d0d821e6c40992670ece0e3c0af86c3061a04ec879405d811600ac20d85b90c5e4f7405a861f07fe0172045c0b50166499c09680d30c86022c1988634811702cc05a802b01a6190c933812d108225cc2a8808b12ca191a059c02b0c5e1e6c050841b0176034c02692670d8604ec07482a9058e1e2cb5b854f0a8a1bc418680b311f503a631785b908364f7456a85e501d214a49c740bb805616e40508aa90836237c05d802b0c5e1e6c20d80f10f9a499c291869b0d8604ec1c7830d0a52303a078c02b0f3600ac20d80a10b72101c25080f102da4cb4572878081e3499c34d87311a1e1a7a05dc41b0b7218bc9ee832b040900ae05a802b0a7a1abc270841924ce220c3ee87b902be02ec33f96fb0d5612a4015932b027902ee01592670fba028420c88df09c214f41ff92ed0dba0f6435588350ade25943fa40b5805602d405d853d0cfe138407892670dba352c3ee856f0fea259409e40bb816a04c405d87cd24ce2b7434d413189de02ec0698130827f3dec59a40b5816a03c41d4813f01a613bc02e8754827f499c1d484ef00f2052409f819f00f202ec1d4815f0295052627780bb034e499c317841b0b724e749c1876710260e3c0c7814915d104fe03c84ef24ce04fc0cfc05d0ecd04fe059862f0836499c05d86c300f213bc0d3813f02970174409413f831e43ea078c4ef00561aac9c19267064e060412c80d30fba069c3dc856f106a0e3c0af818f045a28845648a18816b00ac07892670fba05b405a813d81a620d2078c51f01e202d493385b9083618bc27780bb034e034c6028753071e1ebc3a986c3061a2c24583870d0c3503c693380bb10b502d6251932a805703c4015813f009202d46a0938324ce0284069815b029609c42f78283170a067c59382370d3e1b3c09e877c833f2b148b0414b871e052c3b341678142028c00b413f8056034c05092671a824e0c02287af0ea617bc1418271027b0fb41868409016e2e0a078c02b01a604f432985d90c4e03c406985d90a8a1d4493386dd0ea6090c395838f045e148c5968b3b0e3a2cd209ec02b0bde02849338d41050604f45ce869b0f9a54fc18686351706106446f831e827b00ac06985ef02ce04f409f4167809202d419586dd240e158c5d191fc827b034c8c685ef0e461d346a5813c827f0a0c1218f7b1aca2c9a09ec72b00fa45042af402b81a600ac12d82712942463480885d9052e1a7a015c5ef050609643958271048601f47bd86270c662d22012c02b0049018e29f902310c10096031800b027a009409f81530e9e0cc4398413f804a04f4312800b01a616ac3a9872b214220943214025827a002c06980250ea60afc3d74025827a0094005885b027e052eadb87d2827f0cc40054025827a189403180250f9904f6566806301a61d3c395945900f9018e069813d0c4a2b34031872b204614fc1388fe710321e5c7bd8292827b002c069813d050e1d4a09ec00b050e0af434f41279672403a012d59f0d35002e02580a7004a011409786250056155c8ad873d0f2a2b34005402b83ba00aa023c4a90bf900ae01580630c4a01f402390230a7e049c7bd809a824f034c2ec402b80c618942e285ef103e46342af80d304861cac11b90ad08722d5401588610ad62d5a015c0d30486105ca4080a1009a00ac093813d147202cc597413d837e06f45a78b7f137903c60258044813701e4856824303ca10e459780b30f222d5451c81bf0531018e031881f01360f741f187630abe152c0f293068137018c04d874f01a65164395409b80c617142b580d3048610dc7e8406380c6189403e80471ef600e41ee842104e223d441640638bb20f8c023c5d329ea01f2012c01700961b3a00bc0170d76018c39080250eca207c38d402581e21f2c04d86bf008e0f748a980532882018c39080170d761c6c311853f089600943ff85232a8a55643f940f1808e018c04d86bf005613d4029944107ba454c2ae836913ce12e40128417002e1aec3ff8717014a253c47686c90ede220438c86b9234a04bc4fc409b802e1aec0318721004a1ffc38d865f0f8a205c80640778076148c1ba406380ee1afc38d8631002e1aec04d83e30c52252408780770d7e1c6c00b86bb013618a45e283e300c614a43588631219a1d9204dc0250ffe018c29486b10946005c35d8719013644b43b2409b80c61c6402380770d7e14a4358851b004a1ffc27a948901020c543e54081aa8a1fb496840778e3600943ff806308a614a435884a30a36005c35d80470cbe1f0c00190090f9653ac0ad82f480c74f5403186bf07c60352031c0250ffe005c35d8047075201dc38c871b27aa0f843b285230cbe114c03187c30d624024b4295450ede47cc3e54077802e1aeca2c871a802f020439085b90c5e106c023871b002e026c7fd82570ede01dc3e586c3061a03c4203813d1172166c49140f181021c8404d802500ee) (q (ReplayFast.packedGroup 6 0xba69d88f7f0e890afe2c3861683ab028c121902b00de07543834297852e009441a4297805620f213acc070009045e3d78dcb022e033c6cb411784ea373412d8dc7022e1ebc319852b0dae2f3c12c800507ba371490c8dbf048659ec11787490e821cbc3e482971b9e189c2bb92510b4a2dba14bc0a30f3205ba13ac25b1b8e045c31480ad0e92205c9658fe7115a001212dc27504b6373213ad4b90e921e5441182751b9e189c8c68dbf04be0fa468e8c012b2618141c58dc10dce18cc2948cf684eb029c3d787e90942097c6df908b0a7e09ce07896db1ff5097ea6a8a05122a001212dd4d5000a148c31494b90e92205c12d8dcf1fce1ebc20e80a31916321c29f854b1b7e014c5ae844b28621284425840684b718a4a5c87490f2a24cc3a087c91046205ca6a80050a46045c6428c890b560f7c52a90290a8e1ad46df853f0a822d748a9844b07ba50c46e284a51dce494431b827504e611ba0f9c39d08164b8a0f7d20f1bb1077e20e816f1a86028c0ef92330b7616f407c86490125077e0b783dd01f21074200922f1a86156480e893f0b0a192487182d712da06a20b7c41d014618bc2dc87e927ba05bc0ef83dd01f24b7c2c0941b2096110c0f981ef0bca309402883d283e70f74a0d8443083a028c25988311c922d120efc16f083a18bc2dc93dd0fd2077c25984b12422097c972815b190e326c3dd8ca883bf05bc04581df1b2e36846cf8da302c21eea0efc41d02de1fa49ac85b90c5e4b6435491730982111c0ef862f01164e7436c81870dbd077e0b796570fd24d64250841d0c5e16e40f992d90dce096c0008007015e1d047ec87db2bba371429081de84b74b64373825b052e37ec3dd8dc6852f147ca5c87410e8e1f6c86280e91b8a063c95d84fe83e71fa4495816f26b212842dc862f083a3814502844b240e01443ab92d91c1a090c6ec83bb0dde08bc21a898516d6407c634416f8fd212842dc862f083a022c57c81f3002a0154038806f018a0d9c30c86e72092446c225829704b63814291816e84b73c9412d8dfa855f38347928e06852f367c6d1825b8a4203a20f9c62f083a028c14b82790ac6096c16986eb1c9232bc121941b03e50a5e20e862f0b724f74143c2872236028c366862f0b7217947fd87e9097e022c9c080df2bc25b6a143c62f0b7217947fd808b00a65b6a12dc62f04f20edc366424f8c2637ea0b7d4311c09051e20e80a30baa1392002c16f038a022c6ce825b1be2093c6fc85b9028e00146f9816b050e04f212dc16f038a022c6ce824f1bf2194c3f485b9028e326464b86e31bea17945dc825a838b194c0678d9d000a37cc14b8dc302de051c1278df90ca610740518c99192e063c0ae81c503064f1c3a087db0db614ac9fb84e9058a1004290907f1036289c6f781a90a1630420e2cd9d1be200146f982971b86063c28f824f1bf23c9419f9467089604ac06b866703890a5e32980cf1b3a05bc0028df3049e37e414b8df11e4a112ca9c81c4852f1b1c0b7c24f1bf205bc6f886030ca637840678d9d02d202b43a08fd9000a37ccad78dc282df194c6f080cf1b3a05a40a380051be6093c6fc8c99192e128c28f813d297205bc35987471bee4e7486287e927ce557c6e184bd097e518c12e4147849e18c46fc4005849e37e432980051bc2051c6f88631099222f4afe86db079e2b4a0a3c653028e37dc0678d9d049e37e420e94b90e921d0431886f30a521e243e485ad052e145493a85130802087c23486ed0c2a37bc1348573049a00241e542978ca6093c6fc80cf1b3a080c6e194b90e821f2429486f30c62062406394671042185c00384690ae608448c383cb1bdd00161278df90c620c8c0a38df7049e37e4329841d052e370c361830d019e098c6ce86f302d24f1c1d0928f149e1d2400281870f12058c06190b8852f093c6fc82030ca5051e1278df90ca61074051862f0f36237c2dc87991b861be46f880cf1b3a0a5c89e818729721d047ec8de1071e058418681472b36293c06b90d5072e0bdc623825c852f194c1278df901461e646f88523049e37e432980a30f3237c40678d9d0f36370c2dc862f29721d1c8049077050f1acc9ce85e51bea095c12dc53f2116374a127c653052e0a1c6ad825b008a194c0678d9d05de37dca5c8749102e3fa43c488230e8205ac1ef86b30c4a16ac15f82af1bc209c47f6824f18020fbc008838b2b7a37cc2948ab917921c941ab86e718160ba430042ef857e0abc12d80450ca6033c6ce816b1bc252e43a487410f12483c7f68df51ba6004431382570542328c5e442bf84b6148c02242af84b6011429182710c6637dc32980cf1b3a096c02284391bea18840b59029086e0fbc2ce8c3704b6011432980cf1b3a05ac6fa86331bee16ac31093611ba619cc027833684b7194c12d8297819e367212dc29704b6370a14bc2af1bc20a5c6fb86252b3d0abe14b8df70b56096c6e193c70e820abc0078df2855f0a5c6fb825b1b8605741ef86b307250a5e329841d0146326464b82971bc2096c6e1815d241e10546e9429784e2096c6e1952f050f189c6fa425b8ca6107402b8c9904b61d2405680ab272e05a401a8dd3216a3784a8582bb032e425c49e85170a664a4a12dc25b1bee18943ca95930d8e378212dc653083a326464b80be840f2f3c11d4047808a081c0678d9702c2) (ReplayFast.packedGroup 6 0x1746d2866b1b3e4b7c002801700e201fc20c82590f86402498e8d97074e0e8a12cc1e3000601740268da50cd6367c96f800508a65b941d6420b843e09c40f1800300ba52e43a487891fda07341058253a9aa0012105c003240e4b7c2b180530416305c4388ac521fe145c8378b93139a123c5c5421f83c6000c02e804d1b5205aca5c87472012148ca6a8005240e158c915844b09aa10dca8d404783c6000c02e804d008e36a4109ce110946097a023c1e3000601740268047000a481c96f844b0426368c7068dfd0826189c206852c84273c94102c04d1b4a08146cf404784e2084c0f1800300ba01341cd821f0a3e0a8420887410f1a52e400b8c7f18f636943138633086a564c0238bf51b3635bc0639626843f078c001805d009a53546d1421383c6000c02e804d2456001410f82130d66094c2d78da284a716cc0f1800300ba0e6c28f8453157d087e915800503c6017402694d51b51084e31981e3000601749158005009a17b429f80d5042654746d142138b660e6c02684a308222f843d38da51046013c136954b1b3d078e00180310c6614ac36b95b503c600140ef8213240e158c7af8ab6842701f46ef866b1ba9052613885770291078e018804d02e63664026852b0c6605cc63d86d72b6a2ee40f141738c6605ca0f1c6d70a56139422584e902b618ccada804d20ea005c4a180a083230a740024031800618cc0c886d9006250ec294821f007a078c0ee805d26f21d143e082131c2a47c4002824307ba08bc84585230a7e2dbc2f2858d0b76160c5b64213843e078c6af805c8323087c0f181912a86000c9078dec806318cc0c881dd009a000c0188de91bda189c12e821280631b6410f81e30006017401e816b015e1d243bb87410c6607749078e111c2a00c4792908b1582112c29f8005077217941ee85a92076380a11ed03b1bc5087e0268003247a36a20f1c19103ba078c001821f1c2a37b4018804d000636a401e8cbd083a18cc29586c7179e41a408b80af161e1d243a080050eee1f6c1ee93671c0614fc83f968b133a384210fc04d247a078c295841d0dae087c20084e902b6483a10fc05720d2483a109c1dd04863dc459d41e383c6000c41a41e3a31a17620efc41707ba10ea0c8c0b103c60644002816900061074051803d064607740268243071e02bc3a487470f2a1ddc862821303be08f465e8cbf1c22385401882990c42087c2dd825d0b0616c49b3423d83c605a4907421f843e017429592110e16131210fc1690a3e04f4aaf86b31926045a109c1e302d2483c0f1803d032200140b480af0e921ddc3ca838f03ba090c001841d01460c8c0268cbd197e00c414c86210a52097459a86cb26ce148c203853f00ba250cb4541e3800601346d48da506460774121898d0c4e18cc12e8b3a83230644026823c8323000c0b48b0f241e38520bcc15b02f201740b5807e82f321ec2ed923a80ff013403f801682df41b4002413782d604dc26840418d924012001c04d00061e6c02090690f36106c2dc862f0a520844379890701aa084c06380a30fd221ec36c85131552061c10f90bf28321c3c0e0404180061e6c08b841b0c5e16e49ee804d02ce31ec20387991b42148c0b085290de6241c888821309b2178c36c81912852366a001c0b102f202c40b780050fd2106c31785b927ba013463d8da30a42000c29595fd2dd622d457c862d07ca01948ab8117131a063c570850b25824fbc5b389c322de123c3378b70800714840268c7b0942106c31785b927ba368422980031b2e12fc25e81e31b3605b4994887f0082367c6cc884328c6347a0f1c04d0266095c129417982de00143f481c509424c5c7028e070a4205e20e2c62f02e505e62dc862f249e53540b98dd727f641b402787490e8a1d1c22587b50f82431482e853f0bca248435986c52a8637944c2838f067a44dc0e541738a561b5c12c40b1809a0352050c0a3083a101a03fc04d02b605848598d96809b033c0588755009a1ebc0b08523005620f403f800508a64c743f787c1263e1cac56687d50ea501fe06780b10eaa148c14b841b005620f4050807f159a213c42b875280ff033c0588755009a1ebc0b08523005620f439585d904461d4c0bf81e2809b033c0588755005620f414b85450ea205ccb7b872b00fe071402685d910ea18a41178fe7101e20643ed8797053209dc0d88763176e562c321404d82e605e4067802b01621d5441e96f70e5601fc0e294fb009a16b429183410bb2090c314832d04d20ca20b9c0cf01621d54015883d052e1d4c1c786b9009205cc21280df0c86413486387b68163033c14b854501420f6421a8437005a0fb436084c90fb216fc19f8125034a0e14058918707010fb606786430a42033c14b83d9005a00ac41e83ed0c5217621f6c643034e301458e43d9819e57f414b435784e20d5a1e9c8710a2d0f2e11b83c5ab4a4d2a1d3c0a321ba448c46d43a3add210d41fc43a184760e4c015801717de17dcb7890990abe14fc84543938056535400b43818de618c437688210c2e10142df81210cb90dfe8588749102e3fa429f83dd245d0dd6b7280ae86d310341f943578cea226a1a1c03f006e071219fc4af083242ac8a8843f0bc10caeb0a90a4864f243c85343258d161ca218fc0890e510bd621f80a3024241bc16a806d14890bbe1bb83430635))))) (q (q (q (ReplayFast.packedGroup 6 0xc7078f251c1101fe02686310022368c07a8da10a3a000c6d38da50c5201fc6cf8913033d01fe02680031b4e3694314863100fe00140088da318f631fc00b816700e20f7407c941b063247fc21f812518da09a430780a10b5a0ca46cc80531aae454c01984bf03e20f546cb40f583c601fe02680031b4e061402680031b4e01fc6d08c071b4901860308179237101fe02683a90022368c0018da7002e059c29595fd0c6214846d283e500ca152462f856b205a013c9f783192bc1004602684190222059c00b8c7f18f600446d084af00fe07fc5ed818b0292013408880111b424ab4359915102b601fc00b887b0b52173440a88190f661e5c07a8d9b071e23dc898833b2bce365a07ac04d022200448388da080ff01340888da904e2052403f8625002e00446d0887b0b5231ec63f9531009e365cacf8d9b03060c5c15d923b0a6614ec10686b304521a742e640e58c76597204ec19d01c901fe02681111b5248f46cc40118292013408880170a46050c35c8d9b28da365c25480112a8a1fcc3f587ef102e1e543e0807f0316369432f800500a203d421b809c81eb1acc294804d022231ec63f801702ce052420c8bcf07ba367c2078f29270236a42df95e880ff148c008818b1075004603f812b0a46013408881490896114c24a8489000a01445d88da5077618a421b8011090219cc479407f8292050c35c86b50d6e1acc2948523022201fc0268c7918fa07442258453089a00140288bb1220636941dd8d9f0c5210dc4fa8313207a40ac07a904916de302c6308235251615d49f641d18222148c03f818b13ea20ec29480f7039f2ae421b8a9c828714a4291811100fe013400181cf0286098c52b41cf8a46044403f8149009a005ca368d97095213443f98817050a062e088804d029206163148da48287148c261804d0222005c0a481870406050c3128da8828701340888017029251b49c98d9b0616073a08ac3eb217d0446294811104220454a5c94d5000a044405885230e8e4314804843707ba05ac20c86f30406045c83b86b30e4a1c7c1c58303038e1a540c4863d03ea145208ac0b1022a04440a484191c0e32846528629105200142948211086e1bcc1019069015a16b43a49361102e1e546eb82851fce014c359853f10961ce208ac1110a4a013431895fd0fb20354063918704260f92088c149030a044441a8e150c5220a4002946d20d2045c05687490e8e205c804880d00ba148c3cf937482230524088811520d2045c8829029000a14fc8cc910300ba112c61e4115830a0134a3680d4822306142ec811110321d2c9e3946d1b9504466588cad029218942d584ef0b9a172c331820f20d2045c05687490e821d1c41187891fb230041ab920f274e3fb4188830f0722002400681d303a208e40a1877b100e1ccc3d1857b095a11c40c581110229083e2ec946d030b14a40c24205a2a600120c2c1490006081402e954329721d243a088170f9206141ef8fe9295245ec29f85490ea6468c002915307ba378c1b4925104b611a49b2418580ba52e43a487b5102e550c0a48003009a38540c28ded0c5200141118833071e1ae419e95c91bbe08a4156853f00a64572102c149040a4ab48a886b302b60f7c05688351c2a1d2443d8629102e55c2102c44b20da078e2308004829710dc52941498006052c3188e171c2610dc310804d1b4e32e465a883d09de09c40a480712dd215cc1d38dcd20d24054149822b028620743a1878306e9050e600838d072209c42d993b50c020fa405687490e821e247ec916d1fda533400688550286062c3ac41498b66000c0a48e128297000c0f18e17009a369c2948e130c4e081470494d50a46001461a83dd0295081600181e31c2e384c313883d10f649dc2d48205000a0f740a4c1491c0108160018529009a369c41e95311b9a41a4a0e90750e92112c3c493f72baa168a0a5c14b1c01078e0f18005000620f4102820f0427028c26487d9117a04840618878841f14a40f18005000601346d3883d1c12148c37982031b9a12a409b8a050d66112c392871f041e440a102c003107a028c0f18005119e32ec65b83dd28ba024a0f1c003107a028c0268da7197632dc20c83a929aa38242579277119e0f945ed836b260a1b4c956417980020232023c7af0c86013400b90690f763bcc3b140318d5a0c82008c39f12dd000e026800302f20352001c1e3008e00c4001805d04ae081410994b90e921e243ca87411fda00441508e0d025a082e3139592840b078c02380310006017412b804d1b52368c6cd85b309461044102816d0bfa4b7c002417983c6011c018800300ba095c0268179041636a46d286270a4618cc2948ab902aa061a105c1e3008e00c4001805d009a095c2948155022e12a4a1d820b07ca28bc9034155833a31341c18154841700c400181e300ba4b7c129403183c600c40268d991bae000c6ef94b90cea01f43a48741103a1e241368fed1baa00441508dd929aa50ec1ee8004808f011c018872b0006377c0f18dd7009a366405194b904e219d403e87490f1e189c3c48633052a0d5cac98fed274e2e441c58f71039a0c2c06286d907cd011e0f1800300ba082c0268047043e3694291807f002e10643358d9f25be001422982590f0a1e1c3e0900907564c7426a853f1b2e1acc2f6843907f1096602681e30006) (ReplayFast.packedGroup 6 0xc0b38017001a1fd420b80050cfe0e3c1918181005617c409789790ade10c43dc80b702be0c344cc910d2b35003601585f1000a19fc01d838f03020f0c7f8856f08621ee40af852b025e472409a86af031210648a884af0a2254441ae400583023d4c77984610f721fd48a888010d5d000e05380d4800302c40008149006a05ac05687472012017404a800d0b5a000c0278149006a05ac0568749102e011c96594f7000a14fc88d4003800200340a4803502d602b43a3900900ba0044a288dd1007a0f3404a4001806a0524000816b015a011ca9c8011027a0034026800304c205d428f8a57087229742e386290e9201f401e954c802300440308dd8801b052401a800102d6011c0088003009a383c28f800d2a7205d41308eae801b052400080110006383c28f803502d602b43a390c50e921e243ca80df0146013413185a3071e43bc0c4806d04d203148708291011a00cc0e6800d1fda385a006c003029200d40b58047001a2ec400294c71c25023600185a3029200d40088e0f009e01440c88ddc801b013400182630b4601b40628001029200d40b580ad0e8e43140088e0f0a3e072c09587490f6a037c02e8047020e042c1568339061641e425e800d27a204a2006c27b04fa00340a4803502d602b43a390c50022000c707851f039601341318cb7257e576c24182fd05b501b6000800d029200d40b580ad0e8e431400880031c1e147c0e5812b09461d243da874b0e82037c20e804721c6032c700801500de01b481d87df021616a470b82ad0c620ce440d82492bb62e12006c035029200440018cbb1a8632ac2d68c9d20761d04a5c4001806a05244a8805d083a000c026800d04c600046e685a3061a0acc70b86310d86061c5274001801a05240088d1d006a254402385ad01b6440c5d8853f01fe000404686b90b9e203c40a8fd9202240240fe83fd0a3a3722046c149002204b40468de281ff16b401a814912a2004405780ff0e8208f409640db801a00d40a48951000600141a180af0e921d0440b87891fb2036c9658de881ff00d40a48951015e1d047ec87490f12036e0fe8116801b00d40a48951008e00440018117001a383c2d694b90e92205c06d80050222440a06dc149072a00d2030c0110006383c01a803d00c1003608b83230292004468e803512a2028c001804d0a3e063c0b7826129723c9409b87490e821d1ca3386b30cca1e247ec90c501ae003415180db028a071c185831107160d7c1b182b501fe085c0c292fd049a32e435e85b524c906161c58269051a0a2469b8439167505be08b80350292011c02782bb0a3e52e43a087471fb24314820414980ba000c7048149000a05bc3a48817033105e68b882e30efe01b4134957b12f905be01a814927f600120a4c00300ba38242d680350022381402391031762381c29f94f7101e20643e4874b1112093a088c3c71c19018600883cd1c190176023807f083a028c0239273016e01340018263006a01740089069022e02b43a487410f121ed47ec852b0b5a03d40968f411bc62ec40308de881eb0c3447b88d92c861acc8c1953480bb107402e86c704a1017600180111c1e00d46e680f50b46017400293fb18c61d0207ac04700fd01860018005068615e201ac04d000600446d1841d0146011c01a80611b4203d46cb811104c6366c18680b70a5614845d04111809a011c030807f1b4103d61a4825080c301340018da70b5a00446d18c7918fa011c07a8d9f00c240ec002880f220614fca7b8da481eb01340018da7008e2ec413a8da4806b01340018da7006a013c0288d992a9e001204ad5430022000c703917b29be383203fc52b27ed017600880031c1e011c5d88e011002168a023c05d03c6538c023807f0009011e02680031b4e011c6d485ab089636942a483ab0f8a205c809407f88c20176023844b0022013402e807f000a02540b38da31b52128c28f80f50fc61fac8e98da5031a367c23688d72cf103d604a804d00fe00140238da90022368c0b387c91b4a063492e8d9e812b011c02e816b012a03d4023805d0022112c79281ef002201fc002804713ce044207ac44b01e90446706881f1bf90256023805d089600447928e1080ff011c02e844b0022013403f8e111e4a36a203fc04700ba000c026807f1b4e05ac008800300fe383c023805d009a369c01f844b193d01fe04a85ab0022013403f8da30822011c02e8011009a368c1cd844b25c501fe04a862508960bac023805d002200fc03f945f015e37640968749009e0bca04ac04700ba0044026809502d6368a04ac411008e017425185ab08960bac1cd804d02d605b46cc8d9b009e0aec172407f882216ac01f91f503cd011e0a4846100fe0524023844b002203d41578629012a3c9408887ad089601fc023814900220abc07a8629012a3c946528ca1015602b49cb80352cae550c6eb950b129e15740bc41118a423294650807f0896004415780f5029214fc2a58dd700a604441ee8dfb081611b4962811702de02b4aa1950b129e05e681e81d7028105be3a087450f921f842fa409581ea00446548cab1c0a148c50290a307e2128468e95fb26c202843048dd8808f01fc225816f0836112c03f80110c863c943aa85450ea20254023414980fe112c0b74143a06245843944125a6b20f448b941118a7e152410240f58022)) (q (ReplayFast.packedGroup 6 0x189425a805c801f017c01f839b0c4214ac1cc84450bba4fec2d584110e82429400787a50d661df425091328293012409d81490a4a12bc02f803f07321774312805c82931494257805f005a1df49fd87490f6a57e483686b3089623dc838869e8007012409d800300bf005c069805f0096004202fc017005a017c0698001073211143be89790a4201f4566875b0d3d04ee02480250d9d045e20c8167002e2b3427c813b02e102b601688ec810f012c02f80d30009012601280870c52045c00b88290aa6012431a8521015a1a6c0a4815d0d8e1f320a4c1830a56073a056c52102d20e3c0568747218a411c0e395bb0f9901260128117002e021c41485530c5201240008043095e14941df869b02d220cc1c780ad045208bc3a4874f102e1ed47f3853f22ba0ab4b0f8668822f01240ab408780920004021880301a600944178017249e00fc2b480ab20da1d143a3844b0f82431482e853f010e08a4846801701561d1c86287490f6a009441785a322ba05a41c782ad29460cf418586b3246a4ab437b90470c0d021e2258025105e14ac03f91e90b461bdc41990472aca189c30381890fb217c2024c02500f204bc11b91170e6e1d0c0248803010e02669fd8016810f214c012882f009617c401688090dee181c0d3852b0a42063c4d883d315c1012688b87370f7e1d0c03c86292162403c00b85530fee045c002802d101218d454181a70a422c742958b12804b052400b802500920264000808702de18a429191170e6e430440891b30d362b344308fe682df021c012809928b20002043c0250092026400083cb100501260a4801701a600040978523004a011c0248629046e27d481e902b0c62021c5ad4063a3a22ec2024c0250292005c02485230132000411b812f222a1cdc39d8773218a1f9ca4e85a3159a15a4121803926ce14fc031911b086a10dc22582f916dd009601283988133052404c4153845a0f12012c02502a6052400b85d312f2055e0698000804b054c0a48017004a17740a4801702ae1df40b0852309d60774069800104863dec0b7842112ca4cc426384450a5228f20b7c2b10181055e3b884eb03ba052400b80d30002055c41580c1176219ec21e868082af10840ab93310889054e0a48017004a059c26185dd00fa148c20d8acd0d3e1f543be886f02a50526a6a8149100616b4a5c8747201243143a08fd90e92205c291816b0ba618a4a7b85cd229e21842a086b50d36013c15d82c30cfe18c40b7844b1e4a551431a8bf70f9905be33f86310576013c28087f90a4654e43e693752082115431a88550a521bcc3748c648293148c02881490a7e05bc1cc908b0ad218e42ae817f178a51040009449100905fe428885329721d1c80487490f2a112c22e93811e4a551430386f71eaa1a042d1820b0be105be29f94b90e92205c7f4800307c62f142258f25140a0fc4a7b85dd042211120a4c05129721d1c80490c50a46426488183bd0002011c22583dd2892527479295450d4a1d7c3238bb70f39051625084a30952101c0528774827b07040da8935037a06fc4d441358c5227ca094d1d30fd61f6c208851d09460e7423681f30be613ec2d485fb18ba315c4b1842e822f00ac0128802801700ac355800b105d044642085090cad01a603486ce820f28342c98a1081ff14ac319836f087501a69278556803f0254034822117da026400f80e1044a01e4a6a806d10521604417890701b50386053877d0d9e0b041ca401f8442007c0348bed012a02645e280e10efa0574934853f01fe05cc43040ff812a0264034822117da1df4a0e8747218a1d243da815d0086007c10e82d705be129c106869f055a0e3c823833d2ca61112070c2d70442087400f806917da010c04a809905be20a492780e10ad21bdc0ae941d24d21d243a3853f0f6a4314253820d0b460ab41c79047067a594c30340e1812a05cc04c40db90261d84b38861e8163111421096710ef902660698016812b01a41108bed003e2f143e6804301a6005c0ae8095013201a41108bed178a1f342e9821d178a19fc313815d00860b5c16f8b9d2a5e1a6c25393c30a7e095c8148802813308942c085f707021eec31a409582ba08943a7967b0e821f6c907867f0b0217dc1c0907f0c6902463368694803f007c1f183e1086a10b421b809101320b2ca8a822100d20b5c16982df05ba2fb40d2809503f603bc05882c50c9614dc2bf840709ba12bc7e140b185ae0b740d2809503f603841659515044a408499d84670b0619dc1c0871f130a183204ac21d044a0b5c1658027080621641cb8bc306aa0d4c1a684e924aa340a00fc095043a01a4069801704422fb4021809f01ee1c1c058908f0896007c0ae906d0f9902c6110881302ba007a04ac21d00d2034c00b8221008605ac04f80f7003e1c1a046c28916b501b602286aa80c3005c292803707ba108441687370e8620345988bd5015101762d5832a809b05ac1ad404781aa0044000802b004a0af41cc40358662168a008c003002e00ac00286ab0002148c0978035002204bc2f887dd071e00342ee4035805617c40ad886b02fe12a43ee86b9071e457a008c003002e00042ee802b0be2526c2b780390799003611b915b22024112002c003002e00ac2f88001270600143ee82550ade25e433f8f531de620343dc85dd0fea11dc35740058002) (q (ReplayFast.packedGroup 6 0xf0c001802b002e18d423692a70a424b1400087cd003e42d405f92cd185a10aca3f4025a196009201ec00b007a000c023852b0199011e23090cb00a20b5416381392ae900f600185b9001600141e1803d0a42090431a403d8006002c36b841b0006002c2dc80570f9a00f431a969b0f32149491d869b01b21b0ca678332807b0014001802b2782005a005c0030056002c01e803f8f36089a01ec005007a002c01f85530a46000c01580170b72106c31a8145008a1fac023939d02661acc7fe869a808f001401e800b0836000c2dc803f0aa6148c31a8145008a1fac205846d0056005c1e180470f9e1ff459184fb03121b9c1b38c730bca1acc30e84d120ee056c42f87cc808f001420d80030b72148c31a8145008a1d040159215002d0116205846d0f921f6c4718a40807f00940018757083616e49ee8005078600ac00b909907c62f1463a85590896117403386ef04fe04447928504801700f400580030056005c01f8045008e004403c83e3178a01b493a844b0a46012479286ae809300142bb8c3280230014001802b0022005a023c0050786000c015801728ea4264008404580a200141e1804528ea06b2022c00500a20f0c02383e3178a0114277846d12262d8c61785950b262d4c9d28c30808b011c02285290d5d01161f180050aee189c61f403f807a002c023801f007e154c29180050cfe15dc3138c60807f001433f85770c4e10d461f403d8c66000a00fc005078602542c4401180021de4008400b800618cc001802b002e1b3c2e984eb0ee200141e1800b0bba011c84c83e3178a5bc4a3a827f089601f400f83f7083211144898b2502521a7c0b28f550ef9007e001802b002e174cb78807d007a13ac3b883e304fe16f45e2844b213225b421d877d0a362c02005c0030056005c367800500160f8ca2480008017000c2dc805109d61dc400283c3077a09fc3778c74800b000c0158017000a007c20d862f001613ac01f85d300a23bcc1ee81df25be2ec41de86cf0a3601f42258279007a2c043be403f800a000c00f803f0d9e00ac0e28016807f000c015801702d60014001801f08a601143be879b088a00ac00b803f193d0116001802b2302005a00fc00508420114002804728f2012c00f80490ba5012e001802b002e23b407040498fae4262022c00b000600ac295863300e5002e2108005800a002c02280490cfe3bcc3fa4049808a002c001802b2bfa03541f090cb0bed0116005800f800600ac0b9801680170014001802b002e002c00786ab0cfe0e8401f86af02d64cd2007c00b001e01142fb80490002000c015801726264dea024c41b000618bc2dc93dd07c253b4a3c88d50afa146c02485290006235428d94ed00861fdc0158017028a04dc35985e50bd2158410082570792061c4a94049800600ac00b816b0c5e16e420d874f007a4e5c3a3900904220514a1f84cf0d66112c2f2856d0c7e19f4a34847c804f000c0158027002d0116007802d8726000a013d1970f8e1d2c001802b0131003e00587610aa60094001802b002e00fc31785b907c253b403588d500d2003c18c80ab0e8a1f0482e853f1ff61794388894d03ee4f62007c0030c5e14a446a400b8006002c007823a804b08ec001400f91c2000c31790990ab22f1422e96f10b721d5c0428c750dde218a005c00500061aac00887f507420d42002c0030056005c2f7800b001e001402383a1178a0d442258f250c8d00162f780050089003e0058025001e0112012c025082e002c2f78003008e0e8402181d929da01aca3c83e111da009c00f8043000600ac2c2865126763f1423e809f0cce55da012c00b000600ac00b87610bee05ac1d08453007e4bd4323400f800600ac40580168017000c015800b04d63bcc2618001015a0f841a385ef0506000c0158017001e1f345ce815d2b3e483c5c3869b04ae1d3a007c003005603fc00b400b800600ac00b800b0002432c0b985f6801717bc002c079008d000e001800b21963bcc000800521621d1482a800f222e1082007c0050006002c865800121621d043e4908f014e3f8489580610889002e01286cf004a002c30f802d0ec211b4001800f00022f14489806d07c620bc31483d6805b00940078001000601b484c8bc507c6002c30f94ed00d6043c3fd90390daa02940fc8813031e2272007c025001e00b43b08005105e1aac1bf8002805b0094002800b254e187a007c41b004a002c30f80050a0a150c00192a70a4204bc3b083dd176211742328f4721ea15f41e4881302ba063c283400b804a0014001800b000200dc00783dd251a1d82007c00b0422011a005c025000601e41f1821100d9001600b8157004a001441780170006002c00786cf0c52045c2ab822f10e601440f2809b0f220f7414982690701003e00b8025000a002c282800301a6187c000812f001e1b3c8ad87350f923f843b083150181003e0128017000a000c00580d3000204bc30f8521105e14140b380511026069c0c784ab23d61d8406083dd0d9e2a2409a823720562b7a002c01702ce000c0288ef321964664847846103024e0c8138001010e012c21a8437085a30e49c384ed22ae0014a1c88390171000e02485d30006012409d805f0292003c01695fd07c202c2007c14900060124007813a80bb039c38384e6801f003c29588d500be00fc1cc85dd0162) (ReplayFast.packedGroup 6 0x1c1a06cc0050d99034600286c8819f4e3400140cd800a41aa065cc6d0005031e0658002818b10a400140c3800a101a019c005006503060ce8002817f068c00140b9832e000a058c1a100050296061800280e3031c001406f884e000a035c4230005012620e8002808f01c4001402796d619bc80f804700d602fc5b04023800a000c06780232132000420e919900a2440c23283bd08960f7421a8437004e08a40978049131a2a9405882371cea036c7418ce50a46103c05282f503ae57849b2820d00de031416080fd020616244f28ab88093000c84c8001019e46648818051077a0f7421a8027086e119420e8237025e08a47bd80491f42148c0b59067051e282407b8ab8809300140018037289220b495386971f661cdc207874305ea4d94160919a804f01441de843707ba440c01190990002009c1238871060e314405c812f009102e684c8027000204bc04187370e8642c40019099000204bc028887118a20ef41ee8023048e10d48cc80cf1cea3a0c29189f50f522792013c00300a20ef421b843507ba440c2259199019e008c84c8001018240f4a60951101ee16245b980b91cea036c2918027058228f205cc00300a20ef484c8001018204ac04187370e8610dc88194c107ba008c81e858916e6033c8cc9511006e4de405c8fb31f42009c02d82c105e103060018051077a10dc21a83dd2332033c01190990002030409789c3138a27244e585230916166473a8fa1064e3eea060c051077a10dc881802321320004a8a82cb05920c0c140812f1392121c4dd40bf89122d9a022ca91008902b67f0829f1cfd02960018005083a103c9c04047808e270a035c493091a2d7a023c047137d008e00880ad014a426431893d507ba030401180cd017e03448818001233201aa06ac9c11396122c4e1406b889601ac13080d3966e2cf42cc8b3a81a3001400180bf018202b49ea83dd0c62004405290990002014c5ae919908962a940358b730d1a24b40fd85870b7e2a62035c0db01a2016c7d3806b1f4102fe01180c1015a4f541ee80a52132090c4388ac51746145c0298b5d017e23fc06980b10b824e02058c2d30161034e001824311fe4f54318841d0142186430a844104f612dc0588324817f000c9ea8631083a416c05f864b0b7e1ca405084dd024a542c0a140cd815a4f541ee8011014a426400080cd2332016c06982371f423e9c881844b00d5034e11b8e6c819b000c1148023018202b49ea83dd0c620044052909900021074069898d00a62d741c3844b23322a9406a80d92b6a400406680db9cea39ec7368523025e177a06cc0050d921b941aa952081ab0014114898d070e2d7402987292c0e1c9c36486f508ba000c0028677154a231432b40d381a20002066cb730a722b4406640d1806e451485840cd800a000c0fd9201125902e68e48fa08047004405c80050006107407886c90d6618c42dc881b0fd24f7c36c88b5018202b49ea83dd0022029484c800100a62d747af844b088204941d283f5130a0a1c0eb95a303f6015406280c3004605041b38151045212dc373815b05e2033473988e70259033600187e90942148407494970c5639a2060c003015a4f541ee80110ce6030407886d10dfa280c2e480b90a725b62060c003014a02b49ea83dd08f619cc344863100224264000841d233201448818465060e5304a8a82c705960b24181884b0142049406f9533097e041410d814d02ea053c1338c3b173604b47b8813f166613cc56b408586f20df40428d8c817f087425b40b984e6000a024c0491426285c2c78a0e8093012408340b1858e0914abc40a5814a02b602881ac814b440c91783dd076a028e0018005083a18c43798381018a031c28a8513080204844bb409f9f723a047928fbe8137001420a40879cd638cc0c780868133000c9118ce119aa56fc66f40959c9e04b472995bf1ca1021e7198e69262a3972042c5bf057d01ce16692a280db001437d86a7123901ae01b887c80d3000c16682d9032e1dfa033c00322e21dfa030cf6f02d239d202fc04b142e27242cb8a128097012c4e385931395012e2ca859f142901262c685991429011e24289c0808b272c24889c2807b0a3ca04919a804f1c14001401d803a00f4013403f825e000201ec005000612ec01e96e9086a1844626403d800601c41d340278006007413e84bb033a109c013812102b251b418d4027800a000c00e84bb033a109c3088518803b000c0ce842701960084b4380cf1a9a009c3cd82ef005a0554131843508720072016d46d000500ae4ed89a70372274a013c005000612ec413819d084e149485c86c126ca1a4c30885bf1a9a05f419f4025948e40b4956401f800a19341f5400f801e000a00bc003014e04b4131912702c500460678002801f0344000400b81a2000a002c0a30007000c00f80050c5e004400180050c5e003c03c806d005a002a002c03d003e001400580030056005c927800f0786009422584530aae187c06d8521004e0294a9c841b0b72101c43484a1276201143a0403d8016000c015802508a600fc013c01f001e0014001802b002e1aac3bc806c804b009c005401f801e002c001802b002e5354367400f801e002e0018633001600f401287f7109219fc2e98003003e1064b4d80bf0d360d643e6401f801600f401285d3000a19fc2bb87f71092)))) (q (q (ReplayFast.packedGroup 6 0x1bc855408f808e4fba040c0fd1ae101ae023806b07b5018e00e814c80bb002c000815326961f1c39f911700f9014e71881610891014629985668083007401880111cba39b42a6822f001600048ad80398e6e1dcc5ec4031abe6003a013c03106c1008e2998a46803b002c000804100ba004400e8f7b007e020c39a87c90e6e1dcc01380230a7e3f8401c8e468083002c02e80110082000400e8f7b007e020c39b8773004614fc721803980724d9a01fc00b007d01060058001025e0f7407f80270016000400e8f7b048626f481c8bb0804f002c000801d1ef6090c011804900a2009c07e83dd01fe11cc04796bb2885009e02880bb0016000400e8f7b048604bc01389bd1a5a5aec13f4027886e10d401183b3076e0144020800b000200747bd82430092009c347812100a64c8404781370272038ca3a806316fe4eac3944063821619cc02f405385aa3a8a028c05300a2002c000801d04863dec21a812f00460ecc1db843d004e0484a0c810b137e19cc02240518016000400e8f7b0486008c29480510776474429a944302362dfc07080a50781014e00e802307ba045c29880628083004400e805d004601246718ce5008239b41ee811701fe14c40298473011e40d4049405381fe045c023831925aa014401940418016000400e807d007220b439b87731ef659f4011401d8022008c29f80410016000411b812f22b61cf4397801d0b4215cc07c87350f921cdc408856300a63f9c005800100ba39bc02d91a71fc23a140518e7c803b02040058001025e01048ad873b218a0074a4e80230ac6014c02e86270c52168c5668e3b1d0a339c67492d11cfa05c4051408180160004097804122b61cec862801d293a148c01185630aba014c040809f13ea256c06686291746361a040c00b00020104097915b0e76431400e949d0e6e204401185630aba159429f80491a5a5aec4a795330b46030c3148194803b002c000812f0082456c39a87c9004615742b2805d00920204008801d207a5aec04e83dd022e0c542c2409dad7634b4a9980c3129e037c000809d2c5e06342e09235020e02b4734409da82e5064b3a831b013900760058081013e03345d1805312b600040208011025e008c2b1855d00ba012400e851b086a27d41dd81350c4e39dc09f8e84803b008c04f80cd206e002c4388001025e01048ad873d0e5e08dc029853f003a16842d389f50ae6124407c8d67077610dc4ff401d8046027c06681ed206e0104008856300a6017431086270c52049474283dd076600740ac8684819b01040058001025e08dc4db409f801600040208237002204bc011856300a601748ab81f1137a10dc21a83dd0766272401386270c52056400e8e848103002c000812f0082456c39b88110046158c2ae856500ba14fc0248081002238d471d8cc9199618a415e916f0ba238f4359852b01990206008800b000204bc020915b0e6a1f2439e872f0f2a08dc011856300a6017429f80811cee18a415e85a1052639e42b9826901f20e047348fe11ce50206040800b000204bc020915b0e6e2044011853f111a008c2b1805d0092168c6738ce902dd02060058001025e01048ad873b218a1cf43ca87370f6208dc011856300ba0e3c822904710ce23dc14c851b0d6618840928011076639dc9568e7c8083004402080230ac61574029800b0002017429f8ce31d02339473a8523013e395c4a782c11c7216b408a8fe91d0605045d881710896020473d414180ba002c0008e6d01460dc473d41158952148c02e800b0002203c40a90c52012444c2678e7b08962ec473680a31e523a0a04fc52302da1ae4a4e91b10ed1010601185630aba1594029800b0002017402480111de611846718ce51cda05bc8b78e57071e027c73d8525255a0614051804103020454916409f825e3f8429088010f9e38e486295a12169017600580010046012401b805d046e3dec2b2855d0ac604bc04f8ef3251a11840288d6b1ada3eb40b7916f01563d9c06187490e8e0e3c0b485a9102e43140bd81ca813f027c011805d001600047bd8563046e00dc053853f1af23ee46be80ab04621d143a38fbb20aa43144168fa102e20c547d982c122263c4a04fc02300ba002c0008f7b0ac615742b2823700a200dc29f816b26f25124833835b0e920a3c0c4881702f20f7408b8111176203c4225860b203a448c0a0809e82f33f9c7d6409f8986029c04f91ef1409028e29480a280bb002c000930d21610016002805c800705e4001419183aa000a0c6c0050d5900c60028030814302840014115800a045205ac0b50005027604e800282ab0554001418b90f6000a020c005008102ee00280bb0005051e0a38002830b0014207418189a6000a0bfc00509b5058e0b18002816f001405b417da446000a0b8c005223d05be002893882cf24040014165800a2a220acc005154d055e7eb800282a3066c001414f800a0b120a6cd510005052653e8002828b554c00141438c5a000a0a0c00510b904fe002845e8277137c00140c98192000a09cc005107d04de0028ad4826700145ed4129800a20da07cc0f90005023e002808e8237001408d4125979e000a08bd6e900050446a528002821f00143cc4107a726000a082c0052bc103fea0d800281fb350c001406580ca000a078d0e3000503a6002861081cf001442640e1800a) (q (ReplayFast.packedGroup 6 0x10d421b807726822d0a03bcc512a16010a037c01d1cc6398407f815708d247fc23e8411093a54e431f86511cce1a44021856d0c624f62028c051004a003c097801d0006398c11b915b0e7a1cec3ca90c503920624078805984d20a42028c02b004a003c097801d013200bc1cd803b08a601749a59025009e1ef43e187c70d0e431439f81c9039654649fe91150312044c0ad805500b2021c7358cd719b208cc06f919d0946064c23584f7020a54cc3d287ab0cb216da017c025001e04bc00e8e61006a397402985df08960142015c01d1cbe000e007803b004a04bc0018e731cea472411b812722b639a473b87370e76011c3b990c5005e38d40159113031e056c0e4838b0db22df45608e44805f003c73a915b0e76431439b87bf0ee6049c73b8049005e394c1c781c9039606240ad80c715624672017c00f1cea08dc01d802f07622f6422595391c8900be0ba853f02462e04a85809711a1000e007803b004a04bc00e80990092114c198805d2696409402787c50f861f1c23487890fce402439f849f279254648ad86911c72015467180db1cae39ec06f810500ee01ac0ba84a301ce10d42c287f102a209bc3598e81005e000a01ac025001e04bc00e8e5f1cc200d42258e63046e456c974873b031e4314718949d1c9e05d4a9c8043147a10d451c40519cc2397c72e8fe126621f3c72090c52a72527404a4035803a398472f800f025e474c3f78033a0aa456c73140258a461484739401f8036041c00d801f0a52055200fc01b01820e0c85c401b801e007400f87a1003604bc012802b006a04d47338e4f1c62219c3b490c1125e0994051402b825e38d472988670ed6415488b8e74804b007c00d81870f4201bc28d85231ca60e3c0128377072e0bfc17b8023060604fa012cfcd152610dc0c690df0e4a1c9c8f686d11406290a00dc01f030e1e8400d8025025e2662012c01f030e1e8400d8023150a009499c80b1143e06e42948a8a804b061c3d08309060a0bec5478a3514f608dc1c7884480471c3c090401f803612bc00785250316024c00f812f004603dcad980251286098c4e8402599a21a0c1c789e88047003c097818b0a4a006c03792ad01a200ac01285db0045009600d800f025e1494012402b863a3f3485c402580de098c05b802393a22e845cf811d267212441848ba4803f003c09791510316006c00f80232a2203ac07d80470066044429d80e28047062cad9801b019a14944f58999037e27a200fd15108b6149460c84af0126062c067809d0dae494c8ef86ff0e0600ac05285e10a76098c07089d0803704dc25785250126006c00f82cd05aa0b6416e813b01f203a4978401b826e12bc29280930316007405e80cf013a1a9c00d8023255a48ec338810301de040422d802506162d041318b9b19a2168c32b9551014a041471f4025928633441868cc8804712bc29286fd0139006e09b85250036003c05e80250dae008a015c2a519a233246738ceb02be189419740258a4a1a14011818b095e1494049831f1285008e131812f0431007e00d8137095e14940c5801d001e02f4185801f004a00ac956923b0cd241bc023810108c603640118263173604bc02885a322fa2772015c137001e006c29280bd0056138c36b8263025e02464ed89d3037e2652015c525031643b42ed89d6804b0244a8a92ac803f006c09b8525001e02f400f8263025e00ac4ea89d300e210dc4e6828d13bd007e1638137095e1494049818b003a003c4a18023028e44e4005401b826e12bc29280930316003c05e80e5015a047499c8c51058e0b2c17d830900365064328801f014a1f644a285c2803f149408e906f22a203cc956818b095e01bc002817f004a007c318957c804b04e42ed8208803712bc29280930316033c05280050a76076c4a2818b0a4a12bc002853b0036009208ec0b1023a033a072c137001e149425784792672314416582fb0a4a12bc02380050552008c0c5853b0036076c012c02522b9008e25785250126062c00e8943028e4ab41b580230bb65aa200fc18b0a760aa42578525012601bc072801f0b8604a435080f7255902f600781370d0605340a080bd05fe0e5c980837d2171050629384af0cd20bdc3818140829b0c0c3848141a60242e205ec1370e1e0484066818b003a149c2fc8945028208dc02280bd137e2d8424b8b64817b040423180511682098c8ae80bd166d050609b870f024203340c58141009e457429980248283149c13389d709c604bc4f089cf217a278a066c18b003a149c257950522a2306422d84630e2a1c0c38992772172033404e837b079e0e5c02882ff05ee2a345b9826717aa579452c413f825e268c4c989970cc208b411b81ab07f504de0078137003a1e8409a8b40826f38d41868e5282430c0499c40358f42061c090801d0a46003c0978035026a393c1c78529133e50ec2c58a94826b0cc499584a91c5d00d601a8e6482431e8400e81211c9e38bc2548133a656003a090c52307120dcc25484531c6101e603c8244823f01e411f404380f2090a000c0430001045626595f4818b031409940f980de21da071c525067d021616b8084804b007401240cd809211fa05dcbd122f1025e04b81908017002c10340ad80de0612051c0c50d85008e2eb802280d30b54034409f89ba047a014c01100510276037850e8127) (ReplayFast.packedGroup 6 0x1ec82e853f0031008600084af0a4a024c18b401b803a006c01180210066003c8cd8747218a1d1482a911700823c0488983bf1f250106007919b0e8a415401b806b1ef64452019c05f0022003c0208a53086a295c290803300890106008801d00be3994731862902962972010c0230036004400e806d0042294c21a8a570a4201041df8e6080830044032800f008625e41df8e468043008c007801100da04bc4ca801b003a012472e804105760084017804a80db003c011801b003a00dc8cd87450e8e4154862882d00da3bec88983bf1f0501b6836844b00fd019602f83bf1cf901060208e428087003c097803b14f24ff2011c00f00ca008c01d801b00220074021806b025e29e48ad93fd1cd901ae45d93fa80cb008c008801d00860124023802f00360aec025c6db06c9010e007805f0ad63dec0218b3701760574615403381fa0004024800f00be062c2929071029e112c299853b05ce41b47bd8c2b00862cda011c01b077e004400e800f004638c4858874520aa445c780402380220074024800f02ba39840c784ab0a4247ac72e804700460e2c01786db06c5008e0978011003a0724019876a8037006c025800f00ca14ac039806b00460e5c05f806c80cb003c0dd81bf036214ac4ed806515dd01ce007852b00d6008c387889300d901ae5d681b3037a2ba403289d28097003c00d812f132a294c0118065086a294450d81b914ad006e02480b70022000400e82cf05960b2402584af2476006c8a880d108960314140906d2d4e293c525827111f1012e16582cf059a0124000801d001e01cc035804b05ee14ac20f8109018e47fc0a795c1011e44e4afe406d80da269c0d989da80db06bc0de8aee809701ac16482cb059e0b34007806d23960adc15c804b046e28c44db81bb158d012e0358073002204f421a804a80db01ac03982c905960b3c0248001083e0424063846308b60a0487a80c309ae04f2035c07305920b2c1668049016e017c008801d001e04ac62890d505f60c2452685a3025a01dc042806b050201b407896750a562bd2042c085045a0a3c5cb886d175d021659e8845165101de11b812701662b5a035c06b17aa43a2035c63114ba06c457940278002012423190f50186015c26e802680bf18cc02f406582324ce202fc06500fe017a032c06500be022c007852b003a01ac73191170e6e1dcc37195b50002012404d89431c821434908406b8a56017c032800f0dc656d4000803b00d6251c5dc80290a7e139488b844b299501ae007812f1ef6020c39b87bf001e00ec295805f0dc656d400093f70896250c53483b080cb01ac0328173001e00dc02f86c7000200743718f9b1e0206dc0a1815d0a7e01f422880ae80cb14ac02f86e32b6a000404280770a7e0192042c00f046e14ac0b9805f0dc656d43638001003a0124042809b1e7502160b9800f006e000400e810f02863b8479a815d015e0bc43a080071fb2577203bc00f046e3032035c5ef00020074024805f0dc6003c29581252b6a0efc9fb81831286116c0a792110c9614c47e1806b2a29017e36b800100ee004400080490dae14ac02f871f200201b49f9814304b9017e36b8011003a017c043406b859a11f4035913880bf14acada800102862ee405080850b7a017a043cb7704ba19bc1a74085ab6a2ee4a8a84e480f7046c62840778a4a062c25792ad0126250a032c5e51286329a02fc2c90606482a025cbd514a5011673d94591cf90056016801e8003011400084af058e022416a8015001e4ce40928011003a04bc044864105a60b1c32a82d500f21a54032913901b2012c6ac823700be53a406a404b8096013c7bd404b85a60b1c03c812f011203544e49115079e012c39b95ff19c5011616386410d2a022400080150022003c16382d52672193c16882a7054a0aac024804507160e5c36d8aad1f8606a40c1841f188e0a6c063826104d222d429f8077045a07943c8829080ef0004008801d199a05cc69340458112005400782c705aa4ce416886550e52481439393e1058e000416a800f26720b4415382a5003a0124271809f246a107c07481a9018d00562958001803a5bcc007801500020b1c16a9339025e27ba000c015058e003c16a9339002200040ad801d2de610d403d812f13f90056163800f05aa4ce400e96f30c820b4c15282ab0216013c08f80150d2a3dec0224015803a00440078077058e0b4c16a933905565bcc152810b002a0b4432a8049086a03fc08b8e49188a140c06380a10c1e0a0203bc2c705aa4ce415596f3054a042c027807708a6334ca248d4e80f701ec83a85231aa501ee2918cdc80ef337419a8d2a80030074b7982c705aa0a941558109021a4ce4000406f84e21894149878f0f221e0c82a916910c901a6042837b028901462548161026500d65aa8c1b05fe01e2017c18d01690086095803b0042005402a9125275208a429f810d00f6112c1768736804b1b84012808d18390096145828d169d000e0128003005d009600e8003006a014c0288003006a06c41c7801d1c9e00ac012800f025e02647318069046e01c403782cd05ba01e456f843515c101be012801d001e0264097802b00a2000c1c78e4f00d201c403b8051004a003c00e803502b606c42ff80ff1cc610d411b8ae080d3003c00e8e6322b61cec3f387350fb608dc024806900de))) (q (ReplayFast.packedGroup 6 0x9e8338f48804b0014053839705960bfc18182f701a6259c13040238006002c11b801b20ea0ba403a84930069007e00280030016419c7de401b800a0074001800b20ce3e3a005c0110042001400e80111cca39dc00a80511c75000e012800f0016006c1c580270046011c00f93fb0e8a04bc82a80832a32002488b87490f12000c144802d800a4bf47dc40238036002c0018027001e00940118005007604bc9fd87490e8a1e2482a882d2a32020c7d1800905124bf2005c00500060094013800f003604bc008838b005614a40168e6927fa1cdc3df8005003a078489c8633001500b6002801d008e007c00c8e7480070014007801b025e0044a6a934b00a2000c3e380150e7e456c71c402780360174002800f003600440138e45045a44540918038804f003c00d8f7b0262445200dc005003a006c0088e5f001e42c43a29055222e3e3200fc2bb0db22df40ba801e8037001400d801d0022000c00a8e310952014c291800f0716398c88b873721825b0400e836d057a399a00dc025001e007401b944926f601340b587490e8a06243c49055222e3e14078826900363e4c64f818f08963c040ba953910be01f4185824a8037003c00e937b0e8a415488b8747201205ac2918025025e0e2c0168f0120ee1acc1b68f9b004e18cc00d8432804f003c9bd874520aa445c00e838b0a461d1c8048025005a3c0483b86b306da3e6c9ba852928923e1486287490f1205ac09781150ce62f8c00e836d1f3600b4023801b1f32007e024801e804b0014008800f003a001c012838f1eb24dec3a29055222e3d72012c005001e004400394d5071e3dbc098911680471b641c5825716fa5324319943480430014001401f805e5b5a00dc06f1ef6013c15d83368033001472f81271ced001e00f8006802f0164065400d85ae0b2403c4007800a00440014005800a060c007800502b6003400b803f024e00649d880330e8e4314003838f025a05dc8898ef4800f0034007800502b600649d8874520aa546400491150e8e43143a487890f2a005c003803f02ce0a2c97e4019801e00140ad800d002e00fc0938011003e395c73d838f02ee43640118e38802f003c01f8011001a00140ad805f0042168c1c78017003e3a0400c915b0eda436200bc05f0042168c0038047001e003401f803b000a056c02493b105d21d243a087891fb205dc0b18f1e800f00140c18007001e0044006803b000a056c02f8017105a472439b87432762007c73e4017800e017c2d1800f001a004401d800502b6012473793b10e921d043a287891fb241540bb95191e1a01540b140078042017c00d802500660034007800502b64ec43a290550e8e43143a08fd90e921e24934853f12f200ec0248177004e00c400b800680670034007800502b64ec43a390c520ea112c01f80110a5600ec02f818b095e4ab42d486b3213600f40e581c3092206240f582630dfa1c0c5d74031801e0014010801b001a05dc01f81271e15009e88990d9071e3bba012c0210036003c002815b001a004400f81771cd638cc88980238ed21dac3ae905523424a8200dc00f000a056c00680110a5600ec024805f105a472439b87430eba1e0c3d887bf27620eb400f844b025a05dc71b8263016e03d2006c0050306003c097801b003a017c01180111c9e0e3c0068e62804700740088e648037003c002815b003a017c00d919b0e8a415488b8f988043060c002401b800a060c00790b10e8e43143a29055006e00140ad801d004600841c7812f105a436401881cb03863e0c798851b03121f647c480830c4a08a40078037014e062c25785a90035008e0028177001e42c43a390c50e8a41543a4879502b6007409791171eba3c041c7904702ce070c7c986250312245a010c82d1ead006e027800f21621d2440b805f0b96429429f86b30cd24572003c03b2a3220b40038f3f286e3b8a00cc00f00be39f40938e7a800b0064007812f019248d400d95f706960d1404891e9216a02940248057096a00040078043000a14ec0a7401ba16a02e403880c90022003c097805f087210d400d8121110e009200dd50b04c2275200cc011001e017c00d826104c60064011803b004e0044007864502fa00848e48ce0804f008c0088019001e04bc02f801b04c2013c13182bb000200740248027024e0af4742852b00fe0efc9ea814f12a6023c89c4027801e004400c8023007604bc02f801b04c6098474085ad004e1f143e387890e7e5464041800904520934145917f0a7e012c51d4027801e00ec02782bb075a0ebc225853f2aae583403d8a3a8047004400c800f025e017c00d826304c22aac15d801d1cca3354731823722b618a4037873d1cce1e5414c838b0a561b6c03f93d5004e0d840a491388033003c858805f0022006c13082630046003c01b874520aa006441680628033004402f801b04c2098c15d800f006e1d1482a80330082311c06b87411fb2008c00e804500ca08a411b80190a663c040c5815d25423e4a032c74520aa445400740458092000402240418022017c00d8261009e003c0208043009607a403d404b8022017c00d8261009e098c15d8001009208340eb80458a56053a021c2e1059e4ce2020c12b0022017c00d8261001e07c487880e08067017c008801b00fe098a011c04f057641b49fd844b0e8a555cb06810d0f82) (q (ReplayFast.packedGroup 4 0x445c114800700ba00a44684005802e148c097801f222e1cec8628027000a00540104019803a0062001c00304290016002801d00a500d600280608067000c0b34031800645da017c005003a397a015c005003a3e32013c0030395009600e8e30804700147d0401f803a398a00dc0051ce9005e002801704d20044015890704e239e200bc017000a08dc0088e74802f000c88a873d0f2a0a42009c01d000a004472f400d800a007400080372d2e002c009800d1f19004e0028003002600dc053812f066a53bc39b87690f1e546488a9117001208a47bd8d7b1f4202ac836924b0e92115c227853f0f121554468824d00c20a2c0b3400da62602aa005c00320cd0006005803700360004098882c80030014001800b0002419c7d14001800a000c005800120ce3ee2000c0030102002c000801f0c4e4532000c0050006002c00d924f0002592cb1a80272d4641b2000c003001608dc023803701521d243a38795218a005c0c480010a36071a000c003001600dc00d80a90e921e5411b92690a7e0ba4017829104d2011c00b9075089604ac0118003000a013c3188237008e029c8c3802502ca00040068151146e504c0768666800300140008049009e0374333810b056e019a012c049000a029c03480dd004a542c333402f800a000c005801b249e) (ReplayFast.packedGroup 3 0x780010ed21d0c858876b20aa1efc00880032696445c00f4001800a0044001803102c20002002c00b000500060008021025e005471c81270049000e00880010b8a000c00d812f0031000e00280010006008c00380010e5a0034008803b0b8a000c85887490e8a1d1c836916b025e1e543c49055218a112c29f8083228608a4004801300660a2c016401382b628ec01a400d8002000c03e40078022000401780030055001600280112d2e00ba002c00500b6004400d96932161001600080030026016c48f8001800200340088017000a4d2c3e3873f222a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37478 : (runProg 6 (evenMask 217) (s37478,get4 s37478 0) p37478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h24 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3757,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,Z5026,Z927,Z927⟩,⟨(R u101 Z1901 101),(R Z5588 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2828,Z6853,Z2828,Z2828⟩⟩,⟨⟨(R Z165 u36 36),(R Z4152 u36 36),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5123,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2221 u108 108),Z5958,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7031 u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z503 74),Z4398,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u91 Z1426 91),Z5231,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,Z6132,Z2406,Z2406⟩,⟨(R u128 Z3293 128),(R Z7358 u116 116),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u74 Z715 74),Z4690,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1591 91),Z5413,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,Z6666,Z2639,Z2639⟩,⟨Z3517,Z7735,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z5062,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1996 101),Z5721,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2859,Z6892,Z2859,Z2859⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4210,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5152 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2276,Z6006,Z2276,Z2276⟩,⟨(R u121 Z3136 121),Z7090,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4496,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1499 u85 85),Z5305,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6274,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨(R u128 Z3312 128),(R Z7393 u116 116),(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩,⟨⟨Z768,Z4917,Z768,Z768⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5447 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2670 u36 36),Z6725,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3570,(R Z7783 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5083,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u121 Z2096 121),(R Z5780 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2934 121),Z6949,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4284,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u74 Z1353 74),Z5180,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2325,Z6029,Z2325,Z2325⟩,⟨(R Z3182 u64 64),Z7135,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4562 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1528,(R Z5330 u36 36),Z1528,Z1528⟩,⟨Z2542,Z6496,Z2542,Z2542⟩,⟨Z3372,(R Z7535 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z796 16),Z4944,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1763 u102 102),(R Z5480 u22 22),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 Z2740 101),Z6768,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3635,Z7846,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4080,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5100 u22 22),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u74 Z2161 74),Z5843,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2950 57),Z6996,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4330 u22 22) u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1392 91),Z5201,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2371,Z6084,Z2371,Z2371⟩,⟨Z3203,Z7310,Z3203,Z3203⟩⟩,⟨⟨(R u16 Z675 16),Z4624,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1549,Z5383,Z1549,Z1549⟩,⟨Z2585,Z6562,Z2585,Z2585⟩,⟨Z3447,Z7695,Z3447,Z3447⟩⟩,⟨⟨(R Z904 u22 22),(R Z4963 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u104 Z1851 104),Z5525,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2794,Z6829,Z2794,Z2794⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z931,Z5038,Z931,Z931⟩,⟨Z1958,Z5628,Z1958,Z1958⟩,⟨Z2837,Z6871,Z2837,Z2837⟩⟩,⟨⟨(R u72 Z173 72),Z4162,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1206 24),Z5129,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2227 44),Z5967,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7057,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4420,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1430 91),Z5251,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2420,Z6148,Z2420,Z2420⟩,⟨(R u128 Z3297 128),Z7365,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z724,Z4708,Z724,Z724⟩,⟨(R u91 Z1598 91),(R Z5422 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2645 u116 116),Z6682,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3524,Z7739,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z5067,Z989,Z989⟩,⟨(R u101 Z2000 101),(R Z5757 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u24 Z2872 24),Z6898,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4226,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5159,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2285 37),Z6010,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3143 121),Z7118,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z560,Z4506,Z560,Z560⟩,⟨Z1504,(R Z5314 u22 22),Z1504,Z1504⟩,⟨(R u128 (R u104 Z2469 104) 128),Z6377,(R u128 (R u104 Z2469 104) 128),(R u128 (R u104 Z2469 104) 128)⟩,⟨(R u128 Z3316 128),Z7517,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4926,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,(R (R Z5454 u22 22) u36 36),Z1712,Z1712⟩,⟨Z2700,Z6729,Z2700,Z2700⟩,⟨Z3577,Z7788,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3875,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 Z1057 21),Z5087,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2112,Z5793,Z2112,Z2112⟩,⟨(R u121 Z2938 121),(R Z6955 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u72 Z335 72),Z4292,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1379 91),Z5184,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z6038,Z2345,Z2345⟩,⟨(R u128 Z3188 128),Z7142,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4574 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1533,Z5336,Z1533,Z1533⟩,⟨Z2553,Z6522,Z2553,Z2553⟩,⟨Z3378,Z7554,Z3378,Z3378⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4948,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1788 u36 36),(R Z5490 u22 22),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2774 u38 38),Z6774,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4094,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,Z5106,Z1148,Z1148⟩,⟨Z2170,Z5854,Z2170,Z2170⟩,⟨(R u57 Z2954 57),Z7003,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4344 u22 22),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1396 27),(R Z5211 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2379 u102 102),Z6092,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3232 u64 64),Z7317,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z685 16),Z4640,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1553,Z5393,Z1553,Z1553⟩,⟨(R Z2589 u116 116),Z6580,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3470,Z7702,Z3470,Z3470⟩⟩,⟨⟨Z910,Z4991,Z910,Z910⟩,⟨(R u37 Z1879 37),Z5536,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2803 u102 102),(R Z6835 u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3811,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z5044,Z935,Z935⟩,⟨(R u37 Z1972 37),(R Z5670 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2847,Z6876,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z180 72),Z4176,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5136,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u44 Z2235 44),Z5976,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3052,Z7063,Z3052,Z3052⟩⟩,⟨⟨(R u27 Z518 27),(R Z4432 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1467 21),(R Z5269 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2430,(R Z6154 u116 116),Z2430,Z2430⟩,⟨(R u128 Z3302 128),Z7383,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u16 Z733 16),Z4904,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5427 u22 22),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2651,Z6702,Z2651,Z2651⟩,⟨Z3547,Z7757,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1005,(R Z5073 u22 22),Z1005,Z1005⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z5765 u36 36),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R u128 (R u104 Z2893 104) 128),Z6922,(R u128 (R u104 Z2893 104) 128),(R u128 (R u104 Z2893 104) 128)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4254 u22 22),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1330 u10 10),Z5164,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2307 101),(R Z6015 u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3155,(R Z7124 u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4526,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1512,(R Z5318 u22 22),Z1512,Z1512⟩,⟨(R u121 Z2516 121),Z6381,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3339,Z7522,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z780 16),Z4930,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1737 u38 38),(R Z5462 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2714 37),Z6738,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3599,Z7794,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3881,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5091 u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z2122,Z5811,Z2122,Z2122⟩,⟨(R u121 Z2942 121),Z6983,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4308,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u91 Z1383 91),Z5190,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2353 u38 38),Z6058,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u128 Z3195 128),Z7160,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z665,(R Z4584 u36 36),Z665,Z665⟩,⟨Z1539,Z5364,Z1539,Z1539⟩,⟨Z2560,Z6536,Z2560,Z2560⟩,⟨Z3385,Z7559,Z3385,Z3385⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4954 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1801,(R Z5494 u22 22),Z1801,Z1801⟩,⟨(R (R Z2779 u22 22) u38 38),Z6795,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5110,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2185,Z5866,Z2185,Z2185⟩,⟨(R u121 Z2975 121),Z7007,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4356 u22 22),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1401 27),(R Z5216 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,Z6113,Z2388,Z2388⟩,⟨(R u128 Z3240 128),Z7347,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩,⟨⟨(R Z696 u10 10),Z4662,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u27 Z1566 27),Z5400,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2593 u116 116),Z6592,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3488,Z7720,Z3488,Z3488⟩⟩,⟨⟨Z916,(R Z5013 u36 36),Z916,Z916⟩,⟨(R u37 Z1885 37),Z5552,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2807,Z6842,Z2807,Z2807⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),Z5057,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5703,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2855,Z6885,Z2855,Z2855⟩⟩,⟨⟨(R u72 Z185 72),Z4190,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),Z5146,(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5992,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z3106 57),Z7084,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4470,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1494 u85 85),Z5281,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2434,Z6162,Z2434,Z2434⟩,⟨(R u128 Z3308 128),(R Z7388 u116 116),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z763,Z4909,Z763,Z763⟩,⟨Z1659,(R Z5439 u22 22),Z1659,Z1659⟩,⟨Z2658,Z6717,Z2658,Z2658⟩,⟨Z3563,(R Z7763 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1013,(R Z5078 u36 36),Z1013,Z1013⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z5774 u36 36),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R u121 Z2930 121),(R Z6928 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4266,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u74 Z1349 74),Z5174,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u101 Z2316 101),Z6019,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3178,Z7131,Z3178,Z3178⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4540,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1521 u22 22),(R Z5322 u22 22),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u121 Z2529 121),(R Z6388 u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3353,Z7528,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z787 16),Z4938,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1759 u102 102),(R Z5474 u22 22),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u101 Z2729 101),(R Z6744 u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3613,(R Z7837 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4054,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,(R Z5096 u22 22),Z1140,Z1140⟩,⟨Z2148,Z5819,Z2148,Z2148⟩,⟨Z2946,Z6989,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z417 1),(R Z4323 u22 22),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1388 91),Z5194,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2358,Z6066,Z2358,Z2358⟩,⟨(R u128 Z3199 128),Z7165,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z670,Z4598,Z670,Z670⟩,⟨Z1544,(R Z5377 u36 36),Z1544,Z1544⟩,⟨Z2573,(R Z6554 u116 116),Z2573,Z2573⟩,⟨Z3427,Z7691,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z872 65),(R Z4958 u22 22),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1814,(R Z5508 u22 22),Z1814,Z1814⟩,⟨Z2786,Z6801,Z2786,Z2786⟩,Z3665⟩⟩,⟨⟨⟨Z141,(R Z4130 u22 22),Z141,Z141⟩,⟨(R u21 Z1164 21),Z5114,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2214,Z5953,Z2214,Z2214⟩,⟨(R u121 Z2979 121),Z7025,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4368 u22 22),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1422 91),Z5224,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z6126,Z2401,Z2401⟩,⟨Z3257,Z7351,Z3257,Z3257⟩⟩,⟨⟨Z705,Z4678,Z705,Z705⟩,⟨(R u91 Z1584 91),Z5408,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,(R Z6658 u116 116),Z2616,Z2616⟩,⟨Z3496,Z7725,Z3496,Z3496⟩⟩,⟨⟨Z922,(R Z5019 u36 36),Z922,Z922⟩,⟨(R u101 Z1896 101),Z5577,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2815,Z6846,Z2815,Z2815⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z928,Z5029,Z928,Z928⟩,⟨(R u101 Z1902 101),Z5591,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2829,Z6854,Z2829,Z2829⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z4154,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5125,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2222,Z5960,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7032 u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4404,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1427 91),Z5233,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,Z6134,Z2409,Z2409⟩,⟨(R u128 Z3294 128),Z7359,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u74 Z716 74),Z4696,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1592 91),(R Z5419 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2641 u116 116),Z6668,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3519,Z7736,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z979 91),(R Z5063 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1997 101),Z5728,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2860,Z6895,Z2860,Z2860⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4212,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5154 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2278 37),Z6007,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3137 121),(R Z7091 u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4498,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,Z5308,Z1500,Z1500⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6281,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨(R u128 Z3313 128),Z7395,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z770,Z4918,Z770,Z770⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5450 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2671 u36 36),Z6726,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3572,Z7784,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3868,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5084,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u121 Z2102 121),(R Z5783 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),Z6950,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u72 Z331 72),Z4286,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1355,Z5181,Z1355,Z1355⟩,⟨Z2329,Z6030,Z2329,Z2329⟩,⟨(R Z3184 u64 64),Z7139,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4564 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1529,Z5333,Z1529,Z1529⟩,⟨Z2547,Z6509,Z2547,Z2547⟩,⟨Z3373,Z7536,Z3373,Z3373⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4945,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1765,(R Z5481 u22 22),Z1765,Z1765⟩,⟨(R Z2748 u85 85),Z6769,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4084 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5101 u22 22),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u74 Z2162 74),Z5847,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2951 57),(R Z6997 u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4332 u22 22) u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1393 91),Z5202,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,(R Z6086 u116 116),Z2374,Z2374⟩,⟨Z3204,Z7311,Z3204,Z3204⟩⟩,⟨⟨Z679,Z4630,Z679,Z679⟩,⟨Z1550,Z5386,Z1550,Z1550⟩,⟨Z2586,Z6564,Z2586,Z2586⟩,⟨Z3449,Z7699,Z3449,Z3449⟩⟩,⟨⟨(R Z905 u22 22),(R Z4964 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u104 Z1857 104),(R Z5532 u36 36),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2797,Z6830,Z2797,Z2797⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z932,Z5039,Z932,Z932⟩,⟨(R u37 Z1969 37),Z5634,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2839,Z6872,Z2839,Z2839⟩⟩,⟨⟨(R u72 Z174 72),Z4164,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1208 24),Z5131,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u44 Z2229 44),Z5968,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7058,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4422,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1447,(R Z5258 u36 36),Z1447,Z1447⟩,⟨Z2421,Z6150,Z2421,Z2421⟩,⟨(R u128 Z3299 128),(R Z7366 u116 116),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u16 Z725 16),Z4712,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1606,(R Z5423 u22 22),Z1606,Z1606⟩,⟨Z2646,Z6684,Z2646,Z2646⟩,⟨Z3525,Z7754,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z996 24),Z5069,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u104 Z2042 104),(R Z5761 u36 36),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R (R Z2880 u40 40) u64 64),Z6899,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4228,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5161,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),Z6012,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),Z7119,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z565,(R Z4516 u36 36),Z565,Z565⟩,⟨Z1506,(R Z5315 u22 22),Z1506,Z1506⟩,⟨(R u128 (R u104 Z2475 104) 128),Z6378,(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩,⟨Z3317,(R Z7518 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z774 u80 80),(R Z4927 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5456 u22 22),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 Z2703 37),Z6732,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3579,Z7789,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5088 u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2117,Z5798,Z2117,Z2117⟩,⟨(R u121 Z2939 121),Z6956,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z352,Z4296,Z352,Z352⟩,⟨(R u91 Z1380 91),Z5187,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z6040,Z2348,Z2348⟩,⟨Z3192,Z7143,Z3192,Z3192⟩⟩,⟨⟨Z647,(R Z4576 u36 36),Z647,Z647⟩,⟨Z1535,Z5338,Z1535,Z1535⟩,⟨Z2554,Z6524,Z2554,Z2554⟩,⟨Z3380,Z7555,Z3380,Z3380⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4949,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1789 u36 36),(R Z5491 u22 22),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6775 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z5107,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u44 Z2171 44),Z5857,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z2955 57),Z7004,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4346 u22 22),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1397 27),(R (R Z5212 u22 22) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2380 u102 102),Z6094,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3233 u64 64),Z7318,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z686 16),Z4650,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1554 27),Z5394,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2590 u116 116),(R Z6586 u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3471,Z7703,Z3471,Z3471⟩⟩,⟨⟨Z911,Z4995,Z911,Z911⟩,⟨(R u37 Z1880 37),Z5540,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2804 u102 102),Z6836,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3813,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z945 27),Z5047,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1973 37),Z5676,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2852,(R Z6878 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z181,Z4178,Z181,Z181⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),(R Z5138 u36 36),(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R u44 Z2236 44),Z5985,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z3074 u64 64),(R Z7064 u116 116),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u27 Z531 27),Z4446,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1470,(R Z5270 u36 36),Z1470,Z1470⟩,⟨Z2431,(R Z6156 u116 116),Z2431,Z2431⟩,⟨(R u128 Z3303 128),(R Z7384 u116 116),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R u16 Z734 16),Z4905,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u128 Z1636 128),(R Z5428 u22 22),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2652,Z6704,Z2652,Z2652⟩,⟨Z3548,(R Z7759 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1006 24),Z5074,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 (R u72 Z2047 72) 104),(R Z5769 u36 36),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨(R u128 (R u104 Z2899 104) 128),Z6923,(R u128 (R u104 Z2899 104) 128),(R u128 (R u104 Z2899 104) 128)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4256 u22 22),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1331 u10 10),Z5165,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2310 101),(R Z6016 u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3158,Z7125,Z3158,Z3158⟩⟩,⟨⟨(R u44 Z585 44),Z4528,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1513,(R Z5319 u22 22),Z1513,Z1513⟩,⟨(R u121 Z2519 121),(R Z6385 u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3341,Z7525,Z3341,Z3341⟩⟩,⟨⟨(R u16 Z781 16),Z4933,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1752,(R (R Z5467 u22 22) u36 36),Z1752,Z1752⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6739,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3602,(R Z7833 u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z5092 u22 22) u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2128 44),Z5812,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2943 121),Z6986,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4312,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u91 Z1384 91),Z5191,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2354 u38 38),Z6062,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u128 Z3196 128),Z7161,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z666,(R Z4588 u36 36),Z666,Z666⟩,⟨Z1540,(R Z5374 u36 36),Z1540,Z1540⟩,⟨Z2562,Z6546,Z2562,Z2562⟩,⟨Z3386,(R Z7561 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4955 u22 22),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1811,(R Z5495 u22 22),Z1811,Z1811⟩,⟨Z2780,Z6796,Z2780,Z2780⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1155 24),Z5111,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2207,Z5869,Z2207,Z2207⟩,⟨(R u121 Z2976 121),Z7022,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4358 u22 22),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1403 27),(R Z5218 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,Z6114,Z2389,Z2389⟩,⟨(R u128 Z3245 128),Z7348,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u74 Z702 74),Z4664,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1571 27),Z5403,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z6594,Z2594,Z2594⟩,⟨Z3489,Z7721,Z3489,Z3489⟩⟩,⟨⟨Z918,(R Z5014 u36 36),Z918,Z918⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5555,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2808,Z6843,Z2808,Z2808⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),(R Z5058 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5710 u36 36),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2856,Z6887,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z186 72),Z4192,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1254,(R Z5149 u36 36),Z1254,Z1254⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5994,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z3112 57),Z7085,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4472,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1495 u85 85),Z5285,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2435,Z6164,Z2435,Z2435⟩,⟨(R u128 Z3309 128),Z7389,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z764,Z4910,Z764,Z764⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5441 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2660,Z6720,Z2660,Z2660⟩,⟨Z3564,(R Z7764 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,Z5079,Z1018,Z1018⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z5775 u36 36),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u121 Z2931 121),Z6929,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4268,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u74 Z1350 74),Z5175,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u101 Z2317 101),Z6020,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3179 u64 64),Z7132,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z618,Z4552,Z618,Z618⟩,⟨(R Z1524 u22 22),(R Z5323 u22 22),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u121 Z2532 121),Z6393,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3355,Z7529,Z3355,Z3355⟩⟩,⟨⟨(R u16 Z789 16),Z4941,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1760 u102 102),(R Z5475 u22 22),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u101 Z2732 101),Z6745,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3620,(R Z7838 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4056,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1141,(R Z5097 u22 22),Z1141,Z1141⟩,⟨(R u74 Z2150 74),Z5820,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2947 57),Z6990,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4324 u22 22),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1389 91),Z5195,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2359,Z6068,Z2359,Z2359⟩,⟨(R u128 Z3200 128),(R Z7167 u116 116),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z671,Z4612,Z671,Z671⟩,⟨Z1545,(R Z5378 u36 36),Z1545,Z1545⟩,⟨Z2574,(R Z6556 u116 116),Z2574,Z2574⟩,⟨Z3441,Z7692,Z3441,Z3441⟩⟩,⟨⟨(R Z878 u85 85),(R Z4959 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1817,Z5510,Z1817,Z1817⟩,⟨Z2788,(R Z6802 u116 116),Z2788,Z2788⟩,Z3666⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4132 u22 22),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1193,Z5115,Z1193,Z1193⟩,⟨(R Z2217 u108 108),Z5954,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2980 121),(R Z7027 u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4380,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1423 91),(R Z5225 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,Z6129,Z2403,Z2403⟩,⟨Z3263,Z7353,Z3263,Z3263⟩⟩,⟨⟨Z706,Z4680,Z706,Z706⟩,⟨(R u91 Z1585 91),Z5409,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2618,(R Z6659 u116 116),Z2618,Z2618⟩,⟨Z3508,(R Z7727 u116 116),Z3508,Z3508⟩⟩,⟨⟨Z924,Z5021,Z924,Z924⟩,⟨(R u101 Z1897 101),Z5579,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2817,Z6850,Z2817,Z2817⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z929,Z5033,Z929,Z929⟩,⟨(R u101 Z1903 101),Z5601,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2830,Z6869,Z2830,Z2830⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z4156,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5127,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2224 44),Z5965,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7034,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4406,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1428 91),Z5240,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,Z6136,Z2415,Z2415⟩,⟨(R u128 Z3295 128),Z7360,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z717,Z4700,Z717,Z717⟩,⟨(R u91 Z1596 91),(R Z5420 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2642 u116 116),(R Z6674 u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3521,(R Z7737 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z5065,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1998 101),Z5736,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u24 Z2863 24),Z6896,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4214 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5155 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2281 37),Z6008,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3138 121),Z7092,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4500,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,Z5312,Z1501,Z1501⟩,⟨(R u104 Z2463 104),Z6283,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R u128 Z3314 128),Z7513,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4921,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5451 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2672 u36 36),(R Z6727 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3574,Z7785,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5085,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u121 Z2106 121),(R Z5784 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),Z6953,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u72 Z332 72),Z4288,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1377 27),Z5182,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z6031,Z2341,Z2341⟩,⟨(R u128 Z3186 128),Z7140,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4568 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1530,Z5334,Z1530,Z1530⟩,⟨Z2551,Z6510,Z2551,Z2551⟩,⟨Z3375,Z7552,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4946,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1786 u36 36),(R Z5487 u22 22),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,Z6770,Z2753,Z2753⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1146 u85 85),Z5103,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u74 Z2163 74),Z5849,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2952 57),Z6998,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4334 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5204,Z1394,Z1394⟩,⟨(R Z2376 u102 102),(R Z6088 u116 116),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3209,Z7314,Z3209,Z3209⟩⟩,⟨⟨Z680,Z4632,Z680,Z680⟩,⟨Z1551,Z5387,Z1551,Z1551⟩,⟨Z2587,Z6577,Z2587,Z2587⟩,⟨Z3454,Z7700,Z3454,Z3454⟩⟩,⟨⟨(R Z906 u22 22),Z4972,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5533,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2800 u102 102),Z6833,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z5042,Z933,Z933⟩,⟨(R u37 Z1970 37),Z5636,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2843,(R Z6874 u116 116),Z2843,Z2843⟩⟩,⟨⟨Z175,Z4166,Z175,Z175⟩,⟨(R u24 Z1210 24),Z5134,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u44 Z2230 44),Z5973,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7059,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4424,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u21 Z1455 21),Z5261,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2427,Z6152,Z2427,Z2427⟩,⟨(R u128 Z3300 128),Z7367,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u16 Z726 16),Z4716,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5424 u22 22),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2648,(R Z6690 u116 116),Z2648,Z2648⟩,⟨Z3545,(R Z7755 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1001 24),Z5070,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 (R u72 Z2044 72) 104),(R Z5763 u36 36),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u128 Z2887 128),Z6918,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4230,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1307,Z5162,Z1307,Z1307⟩,⟨(R u37 Z2294 37),(R Z6013 u116 116),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3149 121),Z7122,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4520,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1507,(R Z5316 u22 22),Z1507,Z1507⟩,⟨(R u57 Z2490 57),Z6379,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3322,Z7519,Z3322,Z3322⟩⟩,⟨⟨(R Z775 u80 80),Z4928,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5457 u22 22),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6734,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3589,(R Z7791 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5089 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u44 Z2118 44),Z5799,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2940 121),Z6957,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u72 Z380 72),Z4300,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1381 91),Z5188,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),Z6046,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3193,Z7158,Z3193,Z3193⟩⟩,⟨⟨Z648,(R Z4578 u36 36),Z648,Z648⟩,⟨Z1537,Z5341,Z1537,Z1537⟩,⟨Z2557,Z6525,Z2557,Z2557⟩,⟨Z3382,(R Z7557 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z830,(R Z4952 u22 22),Z830,Z830⟩,⟨Z1797,(R Z5492 u22 22),Z1797,Z1797⟩,⟨(R (R Z2777 u22 22) u38 38),Z6776,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4098,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z5108,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u44 Z2175 44),Z5863,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2973 121),(R Z7005 u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4348 u22 22),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1398 27),(R Z5214 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2381 u102 102),Z6096,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3234 u64 64),Z7343,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z687 16),Z4656,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1560 27),Z5398,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2591 u116 116),(R Z6588 u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3472,Z7718,Z3472,Z3472⟩⟩,⟨⟨Z913,Z5005,Z913,Z913⟩,⟨(R u37 Z1882 37),(R Z5544 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2805 u102 102),Z6837,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z5048,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1974 37),Z5683,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2853,(R Z6879 u116 116),Z2853,Z2853⟩⟩,⟨⟨Z182,Z4180,Z182,Z182⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),Z5141,(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨(R u44 Z2239 44),Z5986,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7065,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z534,Z4452,Z534,Z534⟩,⟨Z1476,(R Z5273 u36 36),Z1476,Z1476⟩,⟨Z2432,Z6158,Z2432,Z2432⟩,⟨(R u128 Z3305 128),Z7385,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z739,(R Z4906 u22 22),Z739,Z739⟩,⟨(R u128 Z1645 128),(R Z5431 u22 22),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2654,Z6713,Z2654,Z2654⟩,⟨Z3550,Z7760,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R u24 Z1007 24),Z5076,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z5770 u36 36),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R u57 Z2915 57),Z6926,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4260,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u74 Z1345 74),Z5171,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2311 101),Z6017,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3166,Z7126,Z3166,Z3166⟩⟩,⟨⟨(R u74 Z593 74),Z4530,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1516,(R Z5320 u22 22),Z1516,Z1516⟩,⟨(R u121 Z2523 121),(R Z6386 u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3351,Z7526,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z783 16),Z4934,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1753,(R (R Z5469 u22 22) u36 36),Z1753,Z1753⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6742,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3603,Z7834,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1138,(R Z5093 u22 22),Z1138,Z1138⟩,⟨(R u44 Z2129 44),Z5813,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2944 121),Z6987,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4314 u22 22),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u91 Z1385 91),Z5192,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2355 u38 38),Z6064,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u128 Z3197 128),(R Z7163 u116 116),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z668,Z4592,Z668,Z668⟩,⟨Z1541,(R Z5375 u36 36),Z1541,Z1541⟩,⟨Z2563,Z6550,Z2563,Z2563⟩,⟨Z3388,(R Z7562 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4956 u22 22) u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1812,(R Z5496 u22 22),Z1812,Z1812⟩,⟨Z2781,Z6797,Z2781,Z2781⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1157 24),Z5112,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2209,Z5871,Z2209,Z2209⟩,⟨(R u121 Z2977 121),(R Z7023 u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4360 u22 22),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1404 27),(R Z5221 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,Z6116,Z2392,Z2392⟩,⟨(R u128 Z3246 128),(R Z7349 u116 116),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u74 Z703 74),Z4668,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1572 27),Z5404,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2597,Z6596,Z2597,Z2597⟩,⟨Z3491,(R Z7723 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z920,(R Z5017 u36 36),Z920,Z920⟩,⟨(R u101 Z1894 101),Z5568,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2811,(R Z6844 u116 116),Z2811,Z2811⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),Z5059,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5713 u36 36),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2857,Z6890,Z2857,Z2857⟩⟩,⟨⟨Z187,(R Z4194 u22 22),Z187,Z187⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5150 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5996,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z3118 57),Z7086,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4476 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1496,Z5294,Z1496,Z1496⟩,⟨(R u44 Z2436 44),Z6237,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u128 Z3310 128),Z7390,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z765,(R Z4911 u36 36),Z765,Z765⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5443 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2662,Z6721,Z2662,Z2662⟩,⟨Z3566,Z7766,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1029,Z5081,Z1029,Z1029⟩,⟨Z2086,(R Z5776 u36 36),Z2086,Z2086⟩,⟨(R u121 Z2932 121),Z6930,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4272,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1351,Z5176,Z1351,Z1351⟩,⟨(R u101 Z2320 101),Z6022,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3180 u64 64),(R Z7133 u116 116),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z621,(R Z4556 u36 36),Z621,Z621⟩,⟨(R Z1526 u22 22),(R Z5324 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2537,Z6394,Z2537,Z2537⟩,⟨Z3357,Z7533,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z790 16),(R Z4942 u36 36),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1761 u102 102),(R Z5478 u22 22),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u101 Z2734 101),Z6746,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3632,Z7840,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4064 u22 22),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5098 u22 22),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u74 Z2152 74),Z5828,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2948 57),Z6992,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4326 u22 22),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1390 91),Z5197,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2361,Z6078,Z2361,Z2361⟩,⟨Z3201,(R Z7168 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z673 16),Z4616,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1546,(R Z5379 u36 36),Z1546,Z1546⟩,⟨Z2577,Z6558,Z2577,Z2577⟩,⟨Z3443,(R Z7693 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z883,(R Z4960 u22 22),Z883,Z883⟩,⟨(R u104 Z1845 104),Z5514,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2790,Z6803,Z2790,Z2790⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4148,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1194,Z5116,Z1194,Z1194⟩,⟨(R Z2219 u108 108),Z5955,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2981 121),Z7028,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4382 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1424 91),Z5228,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,Z6130,Z2404,Z2404⟩,⟨(R u128 Z3291 128),Z7356,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z707,Z4684,Z707,Z707⟩,⟨(R u91 Z1586 91),Z5410,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,(R Z6660 u116 116),Z2632,Z2632⟩,⟨Z3509,(R Z7728 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z925,Z5022,Z925,Z925⟩,⟨(R u101 Z1898 101),Z5581,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,Z6851,Z2824,Z2824⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,Z5037,Z930,Z930⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5615 u36 36),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2833,(R Z6870 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u72 Z172 72),Z4160,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1199 u88 88),(R Z5128 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2226 44),Z5966,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7054,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4408,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1429 91),Z5247,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2417,Z6146,Z2417,Z2417⟩,⟨(R u128 Z3296 128),Z7364,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4704,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1597 91),(R (R Z5421 u22 22) u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2644 u116 116),(R Z6676 u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3522,Z7738,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z982 91),Z5066,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1999 101),(R Z5754 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u24 Z2866 24),(R Z6897 u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z247,(R Z4216 u36 36),Z247,Z247⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5158,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2284 37),Z6009,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3142 121),Z7093,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4502,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1503,(R Z5313 u22 22),Z1503,Z1503⟩,⟨(R u128 Z2464 128),Z6362,(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨(R u128 Z3315 128),Z7516,(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4922 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5452 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2673 u36 36),Z6728,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3575,(R Z7787 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5086,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u121 Z2109 121),Z5789,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2937 121),Z6954,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4290,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1378 91),Z5183,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,Z6032,Z2342,Z2342⟩,⟨(R u128 Z3187 128),(R Z7141 u116 116),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4572 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1531,Z5335,Z1531,Z1531⟩,⟨Z2552,(R Z6518 u116 116),Z2552,Z2552⟩,⟨Z3376,(R Z7553 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4947,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1787 u36 36),(R Z5488 u22 22),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2764,Z6773,Z2764,Z2764⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4092,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),Z5104,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2164 u108 108),Z5853,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2953 57),Z6999,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4342 u22 22),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1395 27),(R Z5208 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2377 u102 102),Z6090,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3211,(R Z7316 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z681,Z4636,Z681,Z681⟩,⟨Z1552,Z5390,Z1552,Z1552⟩,⟨(R Z2588 u116 116),Z6579,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3469,(R Z7701 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z909 u22 22),Z4975,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1878 37),Z5535,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2802 u102 102),Z6834,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3810,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z934,Z5043,Z934,Z934⟩,⟨(R u37 Z1971 37),Z5656,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2845,Z6875,Z2845,Z2845⟩⟩,⟨⟨Z176,Z4168,Z176,Z176⟩,⟨(R u24 Z1219 24),Z5135,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u44 Z2233 44),Z5974,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7062,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4428,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u21 Z1461 21),Z5264,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2429,(R Z6153 u116 116),Z2429,Z2429⟩,⟨(R u128 Z3301 128),Z7368,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R u16 Z728 16),Z4720,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5426 u22 22),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2649,(R Z6694 u116 116),Z2649,Z2649⟩,⟨Z3546,Z7756,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1002 24),Z5072,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 Z2045 104),(R Z5764 u36 36),(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u104 Z2888 104),Z6921,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4238,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1329,Z5163,Z1329,Z1329⟩,⟨(R u101 Z2304 101),(R Z6014 u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3150 121),Z7123,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4524,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1510,(R (R Z5317 u22 22) u36 36),Z1510,Z1510⟩,⟨(R u57 Z2499 57),Z6380,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3326,Z7520,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z778 16),Z4929,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5461 u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 Z2712 37),Z6737,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3591,(R Z7792 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3880,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5090 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u44 Z2119 44),Z5807,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2941 121),Z6982,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4304,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u91 Z1382 91),Z5189,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2351 u38 38),Z6048,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,(R Z7159 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z654,(R Z4580 u36 36),Z654,Z654⟩,⟨Z1538,(R Z5363 u36 36),Z1538,Z1538⟩,⟨Z2558,Z6534,Z2558,Z2558⟩,⟨Z3384,Z7558,Z3384,Z3384⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4953 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1799,(R Z5493 u22 22),Z1799,Z1799⟩,⟨(R (R Z2778 u22 22) u38 38),Z6777,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4108,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5109,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u44 Z2179 44),Z5864,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2974 121),Z7006,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4354 u22 22),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1399 27),(R Z5215 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z6106,Z2382,Z2382⟩,⟨(R u128 Z3239 128),Z7344,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z691,Z4660,Z691,Z691⟩,⟨(R u27 Z1565 27),Z5399,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2592,Z6590,Z2592,Z2592⟩,⟨Z3475,(R Z7719 u116 116),Z3475,Z3475⟩⟩,⟨⟨Z914,(R Z5012 u36 36),Z914,Z914⟩,⟨(R u37 Z1883 37),(R Z5547 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2806,Z6839,Z2806,Z2806⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z964 91),Z5051,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5691,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2854,Z6881,Z2854,Z2854⟩⟩,⟨⟨(R u72 Z184 72),Z4184,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5144,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u44 Z2242 44),Z5990,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3105,Z7066,Z3105,Z3105⟩⟩,⟨⟨(R u91 Z541 91),Z4456,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1483,(R Z5274 u36 36),Z1483,Z1483⟩,⟨Z2433,Z6160,Z2433,Z2433⟩,⟨(R u128 Z3306 128),Z7386,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z761,Z4908,Z761,Z761⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5432 u22 22),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2656,Z6715,Z2656,Z2656⟩,⟨Z3551,Z7761,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1008 24),Z5077,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 (R u72 Z2056 72) 104),(R Z5771 u36 36),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨(R u57 Z2929 57),Z6927,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z300,Z4264,Z300,Z300⟩,⟨(R u74 Z1347 74),Z5172,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2313 101),Z6018,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3175,Z7128,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z605 74),Z4536,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1519,(R Z5321 u22 22),Z1519,Z1519⟩,⟨(R u121 Z2525 121),(R Z6387 u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3352,(R Z7527 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z784 16),(R Z4937 u22 22),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1754,(R (R Z5471 u22 22) u36 36),Z1754,Z1754⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6743,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3604,Z7835,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,(R Z5095 u22 22),Z1139,Z1139⟩,⟨(R u44 Z2131 44),Z5818,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2945 121),(R Z6988 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z406,(R Z4320 u22 22),Z406,Z406⟩,⟨(R u91 Z1387 91),(R Z5193 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,Z6065,Z2356,Z2356⟩,⟨(R u128 Z3198 128),Z7164,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z669,Z4596,Z669,Z669⟩,⟨Z1543,(R Z5376 u36 36),Z1543,Z1543⟩,⟨Z2565,Z6552,Z2565,Z2565⟩,⟨Z3390,Z7688,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z866 65),(R Z4957 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1813,(R Z5504 u22 22),Z1813,Z1813⟩,⟨Z2784,Z6800,Z2784,Z2784⟩,Z3663⟩⟩,⟨⟨⟨Z139,Z4128,Z139,Z139⟩,⟨(R u24 Z1158 24),Z5113,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2211,Z5910,Z2211,Z2211⟩,⟨(R u121 Z2978 121),Z7024,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4364 u22 22),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1421 91),Z5223,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2400,Z6125,Z2400,Z2400⟩,⟨Z3251,Z7350,Z3251,Z3251⟩⟩,⟨⟨(R u74 Z704 74),Z4676,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1580 91),Z5405,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2600,Z6654,Z2600,Z2600⟩,⟨Z3495,Z7724,Z3495,Z3495⟩⟩,⟨⟨Z921,(R Z5018 u36 36),Z921,Z921⟩,⟨(R u101 Z1895 101),Z5570,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2813,Z6845,Z2813,Z2813⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3821,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z973 91),Z5061,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1995 101),Z5718,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2858,Z6891,Z2858,Z2858⟩⟩,⟨⟨Z191,Z4198,Z191,Z191⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5151 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6005,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3132 121),Z7089,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4490,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1498 u85 85),Z5296,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u16 Z2439 16),Z6249,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R u128 Z3311 128),(R Z7392 u116 116),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨Z766,Z4914,Z766,Z766⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5445 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2665,Z6722,Z2665,Z2665⟩,⟨Z3568,Z7782,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),Z5082,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u121 Z2093 121),(R Z5779 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),Z6948,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4276 u36 36),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u74 Z1352 74),Z5177,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2322 101),Z6024,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3181 u64 64),Z7134,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z634,(R Z4560 u36 36),Z634,Z634⟩,⟨Z1527,Z5329,Z1527,Z1527⟩,⟨Z2541,Z6494,Z2541,Z2541⟩,⟨Z3359,Z7534,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z793 16),Z4943,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1762,(R Z5479 u22 22),Z1762,Z1762⟩,⟨(R u101 Z2738 101),Z6765,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3633,(R Z7843 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4078,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5099 u22 22),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2160,Z5839,Z2160,Z2160⟩,⟨(R u57 Z2949 57),Z6995,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4328 u22 22),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1391 91),(R Z5198 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,Z6080,Z2367,Z2367⟩,⟨Z3202,Z7170,Z3202,Z3202⟩⟩,⟨⟨(R u16 Z674 16),Z4622,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1548,Z5382,Z1548,Z1548⟩,⟨Z2584,Z6560,Z2584,Z2584⟩,⟨Z3446,Z7694,Z3446,Z3446⟩⟩,⟨⟨Z898,(R Z4962 u22 22),Z898,Z898⟩,⟨Z1848,Z5521,Z1848,Z1848⟩,⟨Z2792,Z6804,Z2792,Z2792⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4150 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5117 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),Z5956,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2982 121),Z7029,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z502 74),(R Z4384 u36 36),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u91 Z1425 91),Z5229,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2405,Z6131,Z2405,Z2405⟩,⟨(R u128 Z3292 128),Z7357,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u74 Z714 74),Z4686,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1590 91),Z5412,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2633,Z6664,Z2633,Z2633⟩,⟨Z3512,Z7730,Z3512,Z3512⟩⟩,⟨⟨Z926,Z5025,Z926,Z926⟩,⟨(R u101 Z1899 101),Z5584,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2827,(R Z6852 u116 116),Z2827,Z2827⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37478 ok37478)
