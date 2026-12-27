import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s42166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 7305757411287486660628) (lf 57349)) (node (lf 99517413499013) (lf 10470162504) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358554259650) (lf 864786790799114286) (lf 125358554259650) (lf 125358554259650)) (node (lf 8255299691) (lf 1112519962998456388) (lf 8255299691) (lf 8255299691))) (node (node (lf 9740061028098481635332) (lf 3309933) (lf 8707709969688055742500) (lf 9740061028098481635332)) (node (lf 15906349229) (lf 1080949682677350424) (lf 15906349229) (lf 15906349229)) (node (lf 14295916693) (lf 9372026976508780085344) (lf 14295916693) (lf 14295916693)) (node (lf 8657969261) (lf 8781289765007005958152) (lf 8657969261) (lf 8657969261))) (node (node (lf 117108525703317) (lf 107213659275304) (lf 999907977518104646) (lf 117108525703317)) (node (lf 1466535) (lf 1116991674104348724) (lf 1466535) (lf 1466535)) (node (lf 68725718605909) (lf 98416625664012) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 999877188910170124) (lf 16980598971) (lf 16980598971))) (node (node (lf 120958896808090) (lf 1026927930309902400) (lf 120958896808090) (lf 120958896808090)) (node (lf 106115557138589) (lf 7084360464600666636328) (lf 106115557138589) (lf 106115557138589)) (node (lf 1876069) (lf 1112518860265586708) (lf 1876069) (lf 1876069)) (node (lf 70926620958785) (lf 8191020979543525720078) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1335429) (lf 3195197) (lf 891794098670321684) (lf 1335429)) (node (lf 11745435815) (lf 954855489643642920) (lf 11745435815) (lf 11745435815)) (node (lf 40136939708425) (lf 1116998268757803072) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314358828) (lf 1112519963132674118) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 106507) (lf 3375481) (lf 990882086565675044) (lf 106507)) (node (lf 131404458745999) (lf 8265006119719660945432) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104422856248573974) (lf 135798813253640) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023635) (lf 8117261021547782684680) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 774711499381112872) (lf 14429659287) (lf 14429659287)) (node (lf 3825541145) (lf 125354795368520) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520916) (lf 135805658841100) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68726792364093) (lf 891797393312530444) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606218076303) (lf 139651063988296) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592287) (lf 1116985074618269736) (lf 4362592287) (lf 4362592287)) (node (lf 134705543946405) (lf 1112510064575086618) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260681) (lf 8191093037137563779086) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3490121) (lf 8781388854094412939290) (lf 4630618117)) (node (lf 2751766537) (lf 1144008873016803372) (lf 2751766537) (lf 2751766537)) (node (lf 5302181903) (lf 9298239982621621616704) (lf 5302181903) (lf 5302181903)) (node (lf 62129856929839) (lf 1062971569863491678) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 783713206245908614) (lf 3277185) (lf 8781541995173441486908) (lf 783713206245908614)) (node (lf 434227) (lf 963857192145567774) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 1112473779482869768) (lf 15101239449) (lf 15101239449)) (node (lf 16980582645) (lf 8191201120230085984264) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893333) (lf 878307491996762156) (lf 10268893333) (lf 10268893333)) (node (lf 12819341499) (lf 1117024659453182064) (lf 12819341499) (lf 12819341499)) (node (lf 123710025195679) (lf 846754803257671694) (lf 123710025195679) (lf 123710025195679)) (node (lf 1139548160517701820) (lf 990895278289027084) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 158336117375006) (lf 1035951072684589152) (lf 158336117375006) (lf 158336117375006)) (node (lf 17114325151) (lf 8855473075661373751336) (lf 17114325151) (lf 17114325151)) (node (lf 1108012517094375590) (lf 999889283538378788) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3227925) (lf 882783600880680974) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1543626759) (lf 3244381) (lf 8781541976481743814682) (lf 1543626759)) (node (lf 128655344124076) (lf 1135030261064368224) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698602707) (lf 1117018059967332424) (lf 14698602707) (lf 14698602707)) (node (lf 132507192058031) (lf 882780298318807048) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 126456924602470) (lf 8191345268403510935620) (lf 14161207443)) (node (lf 101716973625493) (lf 1134999475544096808) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087579) (lf 999897532694511624) (lf 6376087579) (lf 6376087579)) (node (lf 2089207) (lf 8707854069482969071624) (lf 2089207) (lf 2089207))) (node (node (lf 120407060603027) (lf 1008913530995081268) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723839311917) (lf 8855301933377975222302) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838175) (lf 1112519959374577678) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841377) (lf 999920069864292364) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 55528894341157) (lf 1144046255204073483) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 8855301941074556616748) (lf 1597507) (lf 1597507)) (node (lf 8121000009) (lf 1062952878165819452) (lf 8121000009) (lf 8121000009)) (node (lf 3277089) (lf 6051225691885624573972) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548869) (lf 3473717) (lf 8781496937186935144468) (lf 548869)) (node (lf 8412526040113757855906) (lf 126454307356774) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026937276495052932) (lf 8265096203806836424750) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941739) (lf 135802840416324) (lf 1941739) (lf 1941739))) (node (node (lf 9740205152083657170950) (lf 3244399) (lf 8191237164420267802660) (lf 9740205152083657170950)) (node (lf 3154436111) (lf 6862945483724127797272) (lf 3154436111) (lf 3154436111)) (node (lf 16443482325) (lf 8855473108646722584676) (lf 16443482325) (lf 16443482325)) (node (lf 16175194349) (lf 6936642379230459625480) (lf 16175194349) (lf 16175194349))) (node (node (lf 6641530511650192507012) (lf 13087506504) (lf 8707863122861712195676) (lf 6641530511650192507012)) (node (lf 2023615) (lf 105563585839168) (lf 2023615) (lf 2023615)) (node (lf 1567320846489067610) (lf 135802839924748) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250171) (lf 693635708220506124) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080595983) (lf 1135014321366990912) (lf 2080595983) (lf 2080595983)) (node (lf 139101174472861) (lf 8265006128515753967656) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 1112519959777230868) (lf 7315693637) (lf 7315693637)) (node (lf 116061638510494949099438144) (lf 6051225688587089690638) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 1597575) (lf 3350935) (lf 990873290472652820) (lf 1597575)) (node (lf 15503515811) (lf 1080956279210246184) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 8855392024062220468288) (lf 745551) (lf 745551)) (node (lf 139104127639781) (lf 135802974634054) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1206988890263601156) (lf 3219847) (lf 8781713118765142343716) (lf 1206988890263601156)) (node (lf 4362461225) (lf 1143997876692123672) (lf 4362461225) (lf 4362461225)) (node (lf 14967038103) (lf 135805658841139) (lf 14967038103) (lf 14967038103)) (node (lf 2056371) (lf 693629117995892744) (lf 2056371) (lf 2056371))) (node (node (lf 14429708439) (lf 107213658587176) (lf 14429708439) (lf 14429708439)) (node (lf 12416622745) (lf 138548935098440) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232471708) (lf 16576937996) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852565098911132447113276) (lf 1071941381091704844) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 855771350710796430) (lf 1035944475614822484) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341883) (lf 8855392010868080934952) (lf 8523341883) (lf 8523341883)) (node (lf 1099004218327990436) (lf 1071955127940530202) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195149) (lf 7231970431693979353102) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 8707709964190497603610) (lf 10000343173)) (node (lf 101716168319113) (lf 1008911879311720512) (lf 101716168319113) (lf 101716168319113)) (node (lf 16175079569) (lf 9372081002112122585152) (lf 16175079569) (lf 16175079569)) (node (lf 69826438291503) (lf 1112519964743286878) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95668115988614) (lf 10470162499) (lf 990895280705208380) (lf 95668115988614)) (node (lf 1482931) (lf 1144001177240715294) (lf 1482931) (lf 1482931)) (node (lf 123159665344664) (lf 846751500763291656) (lf 123159665344664) (lf 123159665344664)) (node (lf 16980549861) (lf 7305793433487435923464) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393365) (lf 1080971124496269356) (lf 12416393365) (lf 12416393365)) (node (lf 138001394393243) (lf 1144050655263965304) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612375) (lf 1112497969141694478) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023726687) (lf 103362683437068) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2617548835) (lf 1144037463741677664) (lf 2617548835) (lf 2617548835)) (node (lf 4362575929) (lf 9150666016837537234984) (lf 4362575929) (lf 4362575929)) (node (lf 8121016421) (lf 1071946878650048548) (lf 8121016421) (lf 8121016421)) (node (lf 3424537) (lf 8781541969884674048014) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3162463) (lf 8781641055673546145818) (lf 9597689991)) (node (lf 4094009381) (lf 1135039057157390448) (lf 4094009381) (lf 4094009381)) (node (lf 1744981) (lf 1144040757645852744) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374758) (lf 1062924286097981448) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46732801155093) (lf 139651064135806) (lf 8707863109667572662340) (lf 46732801155093)) (node (lf 134702322458773) (lf 864785696924631084) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853203) (lf 1062924286836965384) (lf 14832853203) (lf 14832853203)) (node (lf 13872528070710259515448) (lf 8781650052977196253192) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120409073868947) (lf 1135014320561684532) (lf 120409073868947) (lf 120409073868947)) (node (lf 11658900736126696718380) (lf 1144001175227007006) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 15101321437) (lf 738671706172063764) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808577) (lf 1062971565098647564) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88255274414891845003001860) (lf 1144052856904466556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 811075) (lf 1026915279751938092) (lf 811075) (lf 811075)) (node (lf 8121098281) (lf 135802303545404) (lf 8121098281) (lf 8121098281)) (node (lf 3195173) (lf 8191048004439824875540) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 8191237155624174780436) (lf 155659)) (node (lf 8412526040113757855876) (lf 756691608480841758) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 9371954891426951331886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925347) (lf 1112510067527876678) (lf 1925347) (lf 1925347))) (node (node (lf 92918464454789) (lf 3342703) (lf 8117459195324550135844) (lf 92918464454789)) (node (lf 7449468943) (lf 8855193843688383250456) (lf 7449468943) (lf 7449468943)) (node (lf 16443416725) (lf 9298276031209849946212) (lf 16443416725) (lf 16443416725)) (node (lf 111830139851395718072385586) (lf 8191020976244990836744) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957683957892) (lf 126456924700774) (lf 1062970466929311836) (lf 7822230220957683957892)) (node (lf 9076653869361316282518) (lf 1026926278626541632) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218715) (lf 120958292295692) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889607261) (lf 891794094777597964) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 4228112399) (lf 123158389325896) (lf 4228112399) (lf 4228112399)) (node (lf 139100905906333) (lf 9150449844055423057960) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328745918533) (lf 135799619190804) (lf 64328745918533) (lf 64328745918533)) (node (lf 3252619) (lf 8191048001141289992206) (lf 3252619) (lf 3252619)))) (node (node (node (lf 873787397950718084) (lf 3227973) (lf 8781713109969049321492) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 837764098355052588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 8486511185782886891584) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 1112518865097424988) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961448981879698046982) (lf 3539325) (lf 8117450201319434911804) (lf 9961448981879698046982)) (node (lf 7583834157) (lf 9150611964845915668504) (lf 7583834157) (lf 7583834157)) (node (lf 9076798001593970114710) (lf 135798812934152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 8117306057544056471560) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13745439023113) (lf 1035920280117379083) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 1144031963566293078) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 1112470481350590478) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067049149) (lf 891802890870751244) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 999903581552427150) (lf 1144030866671910996) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575599) (lf 9150593959243499175976) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 846766893926080548) (lf 7449927751) (lf 7449927751)) (node (lf 3326221) (lf 8707709957593427836942) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 8117450182627737239578) (lf 13221666949)) (node (lf 101166412513416) (lf 1116998270368809024) (lf 101166412513416) (lf 101166412513416)) (node (lf 16107962512) (lf 1144031961552699464) (lf 16107962512) (lf 16107962512)) (node (lf 110621361578709332567834670) (lf 129754385612908) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1543675923) (lf 94567664214060) (lf 8781713131959281877052) (lf 1543675923)) (node (lf 1482805) (lf 837761900137103400) (lf 1482805) (lf 1482805)) (node (lf 136354475966616) (lf 891787497708085256) (lf 136354475966616) (lf 136354475966616)) (node (lf 16443547829) (lf 8781532959386884407304) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404224882845061103626) (lf 1008913530592428078) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1548349) (lf 8412490003615593103390) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479638) (lf 1112510063769780238) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 140203773386943) (lf 1062957271447273484) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1351843) (lf 1135032463510175844) (lf 1351843) (lf 1351843)) (node (lf 532537) (lf 9372062974519473537064) (lf 532537) (lf 532537)) (node (lf 7584145481) (lf 882808893070671932) (lf 7584145481) (lf 7584145481)) (node (lf 3244315) (lf 8781641049076476379150) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10134610055) (lf 3342687) (lf 999883788262293530) (lf 10134610055)) (node (lf 7315365933) (lf 1144052853481914492) (lf 7315365933) (lf 7315365933)) (node (lf 51132995510293) (lf 1135043453861691464) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144045712696983726) (lf 5682236760618164142088) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182981059645083369476) (lf 954870333587488792) (lf 1062957272789778500) (lf 10182981059645083369476)) (node (lf 9002857884217955877012) (lf 864786796436258862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846151899) (lf 1112519958971924488) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 1071931486695702536) (lf 8523849851) (lf 8523849851))) (node (node (lf 981886983818403986) (lf 954870335869190202) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139101174472891) (lf 9371972897029367824414) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 891794094777851924) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590897) (lf 129750962896908) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 99517145063587) (lf 864774701003046936) (lf 99517145063587) (lf 99517145063587)) (node (lf 1859779) (lf 8412724198492798189612) (lf 1859779) (lf 1859779)) (node (lf 13282160192310947151912) (lf 999906875724562483) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3309863) (lf 7231862348601457147924) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 8117459186528457113620) (lf 548899)) (node (lf 3154436131) (lf 1026907586123563038) (lf 3154436131) (lf 3154436131)) (node (lf 117661100425350) (lf 9150593965840568942644) (lf 117661100425350) (lf 117661100425350)) (node (lf 68726792429613) (lf 1112511167039520838) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 756683911430455428) (lf 3424627) (lf 891802894763343908) (lf 756683911430455428)) (node (lf 12819226767) (lf 9297942723055982067736) (lf 12819226767) (lf 12819226767)) (node (lf 9003002017000365523092) (lf 9298276037806919712880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007251) (lf 6051225685288554807304) (lf 2007251) (lf 2007251))) (node (node (lf 5838725143) (lf 139651064234110) (lf 1071978765695696990) (lf 5838725143)) (node (lf 3825639449) (lf 1135012669683630144) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 129754385448972) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492541) (lf 1071938082556772364) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 86441664369572064459407374) (lf 136352529055816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9298010295745849426076) (lf 1008898681950765096) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 125909316706469) (lf 891797393312735258) (lf 125909316706469) (lf 125909316706469)) (node (lf 3383707) (lf 6936714440123032567822) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 7305649328194964455450) (lf 2483101701)) (node (lf 335911) (lf 1026915282704957484) (lf 335911) (lf 335911)) (node (lf 1925339) (lf 9371954901322555981888) (lf 1925339) (lf 1925339)) (node (lf 1135039063399415980) (lf 120954869743667) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 87420906365063) (lf 3441023) (lf 882808889648119868) (lf 87420906365063)) (node (lf 1369155863667130412) (lf 9372080980121890029592) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 16711950551) (lf 1112470480947937288) (lf 16711950551) (lf 16711950551)) (node (lf 8389566549) (lf 738665114269679624) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759285257) (lf 1135014319756378152) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 1135030261869674592) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664186910) (lf 806234502782550030) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 139104127525053) (lf 1071946878649925644) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6510092313) (lf 1080981571400237142) (lf 6510092313) (lf 6510092313)) (node (lf 12819325087) (lf 8855464068462118993960) (lf 12819325087) (lf 12819325087)) (node (lf 127008828350631) (lf 1112497970618089508) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260687) (lf 8117450176030667472910) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 882790197950447642) (lf 1006706695)) (node (lf 15772115117) (lf 136349106503752) (lf 15772115117) (lf 15772115117)) (node (lf 102157552558725185994768402) (lf 1135030259721961544) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192090855) (lf 666607512983797768) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10134659219) (lf 116561319952468) (lf 8191246189211708604484) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1026913084487008296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8255152219) (lf 990890333439754248) (lf 8255152219) (lf 8255152219)) (node (lf 1040503) (lf 8707754990291166740488) (lf 1040503) (lf 1040503))) (node (node (lf 85232590957989897410068490) (lf 878304193998700596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 33539064504365) (lf 864777994706092062) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144036915530088606) (lf 1062947927880466446) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1148553160883421374) (lf 999907975236206604) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1351717) (lf 1135033563021803622) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 7822284272944942678060) (lf 106115624304824) (lf 106115624304824)) (node (lf 6912811049) (lf 999902477677985843) (lf 6912811049) (lf 6912811049)) (node (lf 3440927) (lf 999877191192526862) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 7231970443788607258660) (lf 13356032135)) (node (lf 59926403915789) (lf 864776900563173400) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308434414017740820) (lf 9150612004428334268512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584211053) (lf 7305550239107557474312) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108257235091) (lf 1080971123154092056) (lf 8781641079862801956934) (lf 117108257235091)) (node (lf 1515687) (lf 864790094971142196) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 135798813884424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266875) (lf 846754799297871884) (lf 8255266875) (lf 8255266875))) (node (node (lf 121508719730843) (lf 107215269199936) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399599773) (lf 8855211866882985787432) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 990890334245060628) (lf 15369789603) (lf 15369789603)) (node (lf 70926889525313) (lf 6936642382528994508814) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 95119098552453) (lf 94568470151212) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953868501719538221060) (lf 8855464070661142249516) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449976939) (lf 1062957276212330564) (lf 7449976939) (lf 7449976939)) (node (lf 3178801) (lf 8707601874500905631764) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 8117414150532183326740) (lf 90117)) (node (lf 125906229502117) (lf 116558702706772) (lf 125906229502117) (lf 125906229502117)) (node (lf 116561454579844) (lf 7822284274044454305838) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040960235) (lf 107760730013747) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205143286557491204) (lf 3342701) (lf 846766898489557028) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 1116978479696379928) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330785989) (lf 9298276029010826690656) (lf 121510330785989) (lf 121510330785989)) (node (lf 925805) (lf 639585922467348488) (lf 925805) (lf 925805))) (node (node (lf 99516071190661) (lf 107214464581684) (lf 8781713137456840015942) (lf 99516071190661)) (node (lf 1466519) (lf 1135006072613863476) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 135800021008396) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816747) (lf 1062927584632881164) (lf 17114816747) (lf 17114816747))) (node (node (lf 990895282651873428) (lf 1035935129564659776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139101174472885) (lf 8264952085320225423400) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693667) (lf 1071938082557026324) (lf 7315693667) (lf 7315693667)) (node (lf 70926084087873) (lf 8707529813608332689422) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1597573) (lf 3277117) (lf 8191345242015231868948) (lf 1597573)) (node (lf 11342766215) (lf 1008898685172187176) (lf 11342766215) (lf 11342766215)) (node (lf 4899528713) (lf 1135012667535720512) (lf 4899528713) (lf 4899528713)) (node (lf 132507057873125) (lf 108860241657907) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 122891) (lf 3449251) (lf 8707863092075386617892) (lf 122891)) (node (lf 1071961176664227982) (lf 8855301930079440338968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967038163) (lf 135800021213210) (lf 14967038163) (lf 14967038163)) (node (lf 2023603) (lf 8191047997842755108872) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 878296496611885096) (lf 10671546515) (lf 10671546515)) (node (lf 8120639513) (lf 126454307012680) (lf 8120639513) (lf 8120639513)) (node (lf 1008927827197329564) (lf 8590352396) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658419772) (lf 990876586591076364) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122608365592731) (lf 963886881576763476) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523358271) (lf 1134999473396187176) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260036) (lf 999883785980239898) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293449) (lf 8707601871202370748430) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 738675009874329626) (lf 2483200005)) (node (lf 466985) (lf 954858788178526254) (lf 466985) (lf 466985)) (node (lf 7449862223) (lf 9372026958916594040896) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 1112518865231642718) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 86871083442310) (lf 3309953) (lf 891816088902877244) (lf 86871083442310)) (node (lf 483379) (lf 1008893188419354654) (lf 483379) (lf 483379)) (node (lf 16711852185) (lf 738665109102297096) (lf 16711852185) (lf 16711852185)) (node (lf 16712114405) (lf 8707709954294892953608) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893321) (lf 107213927022636) (lf 10268893321) (lf 10268893321)) (node (lf 105016045559963) (lf 1135039057962696816) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 882783596854009870) (lf 140202833862871) (lf 140202833862871)) (node (lf 9335178535360133824700) (lf 999902477677985804) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1297089473536049176) (lf 1080987068958376032) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 9371810785588751483038) (lf 9150620980841263448104) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1108016365720617126) (lf 1062947929356861476) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277077) (lf 8117459183229922230286) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617368583) (lf 3277149) (lf 891797397205205018) (lf 2617368583)) (node (lf 128655344107682) (lf 1144037460319125600) (lf 128655344107682) (lf 128655344107682)) (node (lf 14430134419) (lf 1144039658134208584) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 891787497707765768) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 131954482741360) (lf 8707854102468317904964) (lf 14161240211)) (node (lf 103915996881045) (lf 1144006674798854184) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586587) (lf 1112511162878771208) (lf 6107586587) (lf 6107586587)) (node (lf 2023655) (lf 8781641045777941495816) (lf 2023655) (lf 2023655))) (node (node (lf 120409073885339) (lf 1026927929504596020) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570810925) (lf 9150449838557864919070) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838173) (lf 98415821193230) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841345) (lf 1062970465587003404) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88253503491431971867082756) (lf 1144046259834699888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 9150449846254446313516) (lf 565315) (lf 565315)) (node (lf 8120999977) (lf 1112518862949941308) (lf 8120999977) (lf 8120999977)) (node (lf 3326241) (lf 7231817312605183361044) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155655) (lf 3506485) (lf 846758102396534804) (lf 155655)) (node (lf 8412490009117514285188) (lf 136349912006776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 8855392014166615818286) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 990900775847247923) (lf 16040943843) (lf 16040943843))) (node (node (lf 9740205152083657170948) (lf 3260783) (lf 8707745998485074772004) (lf 9740205152083657170948)) (node (lf 7449468967) (lf 756688305114120216) (lf 7449468967) (lf 7449468967)) (node (lf 14832803989) (lf 9150621013826612281444) (lf 14832803989) (lf 14832803989)) (node (lf 16175186156) (lf 7231790284410349322248) (lf 16175186156) (lf 16175186156))) (node (node (lf 7822122132367603810436) (lf 116561320050772) (lf 8781650099156684619868) (lf 7822122132367603810436)) (node (lf 1368215) (lf 954868684588482624) (lf 1368215) (lf 1368215)) (node (lf 1567320846287716436) (lf 108863664209932) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16846119099) (lf 738671705165299724) (lf 16846119099) (lf 16846119099))) (node (node (lf 6375596059) (lf 1144021520621748288) (lf 6375596059) (lf 6375596059)) (node (lf 103915996946589) (lf 8412580081105698816040) (lf 103915996946589) (lf 103915996946589)) (node (lf 7315693605) (lf 81372450807828) (lf 7315693605) (lf 7315693605)) (node (lf 116061638501487749844697152) (lf 7231817309306648477710) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1335443) (lf 3547567) (lf 8707863083279293595668) (lf 1335443)) (node (lf 11745419399) (lf 1116985076229275688) (lf 11745419399) (lf 11745419399)) (node (lf 876623) (lf 9371900858127027437632) (lf 876623) (lf 876623)) (node (lf 139104127639725) (lf 999920075568562268) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 147337511018506) (lf 3375485) (lf 1062939680603734052) (lf 147337511018506)) (node (lf 7583686697) (lf 9150593950447406153752) (lf 7583686697) (lf 7583686697)) (node (lf 14430036119) (lf 74770213339144) (lf 14430036119) (lf 14430036119)) (node (lf 1859795) (lf 6936714436824497684488) (lf 1859795) (lf 1859795))) (node (node (lf 14429642887) (lf 954870334661230632) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 139648446742600) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 666610813599121422) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 84670985486348) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999886538786652302) (lf 1080980471888609364) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 8412724196293774934056) (lf 4228243487) (lf 4228243487)) (node (lf 9003074083391570215076) (lf 1112519960179884058) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244301) (lf 7305757407988951777294) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 8781496940485470027802) (lf 11074084997)) (node (lf 828755251310133384) (lf 1026926277821235264) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1966304) (lf 1035944469373550664) (lf 1966304) (lf 1966304)) (node (lf 61029808201775) (lf 122057804218462) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 9731956873) (lf 13087506576) (lf 8707863105269526151228) (lf 9731956873)) (node (lf 1532083) (lf 774711505353801768) (lf 1532083) (lf 1532083)) (node (lf 1117015867253227672) (lf 846775145363636232) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549845) (lf 8117450172732132589576) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393353) (lf 1116999921515298860) (lf 12416393353) (lf 12416393353)) (node (lf 12819325083) (lf 1144052854287220860) (lf 12819325083) (lf 12819325083)) (node (lf 122610245099679) (lf 990869989521514510) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457138711704186634747966) (lf 891820483057057804) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6644080675) (lf 1035953271707844708) (lf 6644080675) (lf 6644080675)) (node (lf 532541) (lf 9298239969427482083368) (lf 532541) (lf 532541)) (node (lf 6913040457) (lf 90168543830052) (lf 6913040457) (lf 6913040457)) (node (lf 3522841) (lf 891790800135438350) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3211615) (lf 990876589007536154) (lf 10134560903)) (node (lf 3020201997) (lf 1144046256412147824) (lf 3020201997) (lf 3020201997)) (node (lf 51132995625029) (lf 1117024657037197384) (lf 51132995625029) (lf 51132995625029)) (node (lf 1080995317913796782) (lf 1071931485486940168) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10182836929063844724740) (lf 107212853936152) (lf 8781650085962545086532) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 1008900885000749100) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846135515) (lf 1112518859460280328) (lf 16846135515) (lf 16846135515)) (node (lf 16712114361) (lf 999873892657643528) (lf 16712114361) (lf 16712114361))) (node (node (lf 837756402579759250) (lf 1144021519816441908) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557187765) (lf 8412670147600688250910) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843423) (lf 846758097833058324) (lf 1843423) (lf 1843423)) (node (lf 70927023743073) (lf 1071978764487606284) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 88255274414894044026257412) (lf 85772108693528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 1080958476085690412) (lf 1614019) (lf 1614019)) (node (lf 7583899689) (lf 891820490371940420) (lf 7583899689) (lf 7583899689)) (node (lf 3227941) (lf 8707556838504631844884) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 8707745989688981749780) (lf 286731)) (node (lf 1368103) (lf 864777999537930270) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8855301945472603127860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056427) (lf 999907975236206643) (lf 2056427) (lf 2056427))) (node (node (lf 92919001391241) (lf 3482023) (lf 8191246171619522560036) (lf 92919001391241)) (node (lf 11142328850567594819598) (lf 9150341748868272947224) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134705007206597) (lf 9372063007504822370404) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023669) (lf 8707529810309797806088) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957885309060) (lf 131954482839664) (lf 1071977666184069212) (lf 7822230220957885309060)) (node (lf 1515577) (lf 1035933477881299008) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 135804450734092) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732019293) (lf 990873288056143884) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6375596047) (lf 125357412614216) (lf 6375596047) (lf 6375596047)) (node (lf 9298023808194401697964) (lf 9298023796645367906344) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930162274341) (lf 738675004706947098) (lf 59930162274341) (lf 59930162274341)) (node (lf 3318163) (lf 8707556835206096961550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3260741) (lf 1062930884510711828) (lf 1089541)) (node (lf 1384489) (lf 864785696119324716) (lf 1384489) (lf 1384489)) (node (lf 12175328519692063621130) (lf 8855446067257749012544) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104127590573) (lf 1071977664975962163) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593097067773902854) (lf 3359103) (lf 8191237177614407335996) (lf 9961593097067773902854)) (node (lf 7583834153) (lf 9150666008041444212760) (lf 7583834153) (lf 7583834153)) (node (lf 15101255893) (lf 806222407751811080) (lf 15101255893) (lf 15101255893)) (node (lf 2007157) (lf 8191093033839028895752) (lf 2007157) (lf 2007157))) (node (node (lf 1677910025) (lf 1035935127954047016) (lf 1677910025) (lf 1677910025)) (node (lf 12416524441) (lf 1026943870812586080) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 693632411363393550) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527069) (lf 990882084149297164) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362330137) (lf 1008923977362178134) (lf 4362330137) (lf 4362330137)) (node (lf 12953575583) (lf 9298167911833444024360) (lf 12953575583) (lf 12953575583)) (node (lf 61029808136231) (lf 882803944261713956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162383) (lf 8781496933888400261134) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3490133) (lf 8191237158922709663770) (lf 13221798021)) (node (lf 101166412497032) (lf 1135012668878323776) (lf 101166412497032) (lf 101166412497032)) (node (lf 16107962512) (lf 1026943867054456904) (lf 16107962512) (lf 16107962512)) (node (lf 110620845065368920025317422) (lf 130853897240686) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 107213927612460) (lf 1062952874743267388) (lf 1812111379)) (node (lf 33538930286613) (lf 864783497901375528) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 891811141637423112) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 882780302345797640) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404368998033136959498) (lf 1026927929101942830) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738222026805) (lf 7084333437505344225310) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008928926708973726) (lf 999877188910473230) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 1148555360443678942) (lf 1071964470836232204) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15235063971) (lf 1144039662764933220) (lf 15235063971) (lf 15235063971)) (node (lf 1056833) (lf 9372080988917983051816) (lf 1056833) (lf 1056833)) (node (lf 7584145449) (lf 891816085010481203) (lf 7584145449) (lf 7584145449)) (node (lf 3277083) (lf 990869991937769486) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 8781713113267584204826) (lf 11208351879)) (node (lf 7315234829) (lf 711654513232298008) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 1144050653250650184) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 6051171642093026263048) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645284720644) (lf 1008913529116033048) (lf 1071964472044535876) (lf 10182981059645284720644)) (node (lf 93696104730989123072213014) (lf 1008901984512376878) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 74775381041160) (lf 14967070875) (lf 14967070875)) (node (lf 8389615723) (lf 666610811518697484) (lf 8389615723) (lf 8389615723))) (node (node (lf 981886983952621714) (lf 1008913531397734458) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916399665325) (lf 7084324435803647606824) (lf 103916399665325) (lf 103916399665325)) (node (lf 7181475939) (lf 891811142442729492) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590881) (lf 130850474541068) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125905424130211) (lf 1116976280136253464) (lf 125905424130211) (lf 125905424130211)) (node (lf 1613893) (lf 8486511174787770613804) (lf 1613893) (lf 1613893)) (node (lf 13282196226605658472488) (lf 999906881429028932) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3408175) (lf 7305649324896429572116) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 8191246162823429537812) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 774711504548495400) (lf 6912598055) (lf 6912598055)) (node (lf 126457193447558) (lf 1144016568389795898) (lf 126457193447558) (lf 126457193447558)) (node (lf 13429788193594314408036) (lf 1062958375723958342) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 756688309476966532) (lf 3506547) (lf 8191345250811324891172) (lf 756688309476966532)) (node (lf 16040583343) (lf 9371729699350954491928) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 9372063014101892137072) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 6936669400828223897608) (lf 2007219) (lf 2007219))) (node (node (lf 10268893331) (lf 107212987498526) (lf 1071986462277091436) (lf 10268893331)) (node (lf 4362543145) (lf 1144019868938387520) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 135805524606988) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889361469) (lf 81372450553868) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 87421577519247) (lf 138551552344136) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808193998979228) (lf 1026913080728682536) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081079493) (lf 891811142845382682) (lf 134706081079493) (lf 134706081079493)) (node (lf 3178761) (lf 7231862345302922264590) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 8117306067439661121562) (lf 4630585349)) (node (lf 3825541157) (lf 1035922481959714860) (lf 3825541157) (lf 3825541157)) (node (lf 15705260226) (lf 8855464081656258527296) (lf 15705260226) (lf 15705260226)) (node (lf 1135037413930598572) (lf 120958292590684) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96216999387271) (lf 3539327) (lf 8117459208518689669180) (lf 96216999387271)) (node (lf 1369155863667130408) (lf 756691609286148126) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 15101255833) (lf 693629112828510216) (lf 15101255833) (lf 15101255833)) (node (lf 8389566517) (lf 7231970428395444469768) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410057) (lf 1144021519011135528) (lf 3825410057) (lf 3825410057)) (node (lf 11585104751533025091634) (lf 1144037461124431968) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105785658228184424664121374) (lf 738668412200583182) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1139548161054703836) (lf 90168543707148) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 158333969612824) (lf 1135024766928781398) (lf 158333969612824) (lf 158333969612824)) (node (lf 17114325179) (lf 9150611973642008690728) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 990882084149420068) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293455) (lf 8191237152325639897102) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 8117459189826991996954) (lf 1543577607)) (node (lf 15772115119) (lf 138548129792072) (lf 15772115119) (lf 15772115119)) (node (lf 14430150867) (lf 1144037459110920264) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735787) (lf 693629111150673928) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094675) (lf 117660831580246) (lf 8707755023276515573828) (lf 10403094675)) (node (lf 93091568007182266614972436) (lf 1035920283741765672) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6241869851) (lf 990866692798906376) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 8781541966586139164680) (lf 974951) (lf 974951))) (node (node (lf 87421711769747) (lf 878307492533633076) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570860085) (lf 7822284265248361283614) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 1062927585371848718) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 1062958370958917644) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 29140078370853) (lf 1144040762276560998) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953567420) (lf 8265006130714777223212) (lf 12953567420) (lf 12953567420)) (node (lf 8121098341) (lf 999902483382517820) (lf 8121098341) (lf 8121098341)) (node (lf 3178785) (lf 8781713106670514438158) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122313) (lf 3195245) (lf 7305757420083579682852) (lf 1122313)) (node (lf 59927477723149) (lf 85772108103704) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308438262509764628) (lf 9371972933313251541088) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8657969263) (lf 8117206978352254140424) (lf 8657969263) (lf 8657969263))) (node (node (lf 99516339626131) (lf 1135014318682636312) (lf 990900778263347270) (lf 99516339626131)) (node (lf 1515671) (lf 98966516072500) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 98415820259340) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 882783596853706764) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719730837) (lf 954870336271843392) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021037) (lf 9371720700947792756776) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 999880487445356564) (lf 15772475619) (lf 15772475619)) (node (lf 70926889394241) (lf 7231790287708884205582) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125905692598437) (lf 98966516662324) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940559313576148996) (lf 9298239971626505338924) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742819) (lf 1112518863486812228) (lf 7315742819) (lf 7315742819)) (node (lf 3211569) (lf 8781388850795878055956) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 8191201126827155750932) (lf 155653)) (node (lf 125906229436549) (lf 123155772473440) (lf 125906229436549) (lf 125906229436549)) (node (lf 125357547602052) (lf 8265006131814288850990) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726115) (lf 107764153057348) (lf 15906726115) (lf 15906726115))) (node (node (lf 9740205152082650513412) (lf 3162479) (lf 7305793448880598712356) (lf 9740205152082650513412)) (node (lf 129754989961380) (lf 6420223625954293252120) (lf 129754989961380) (lf 129754989961380)) (node (lf 121510330785941) (lf 9372063005305799114848) (lf 121510330785941) (lf 121510330785941)) (node (lf 8657969261) (lf 5682263782215928414216) (lf 8657969261) (lf 8657969261))) (node (node (lf 117108257235077) (lf 107214867234874) (lf 1062958372301406278) (lf 117108257235077)) (node (lf 1564839) (lf 864793393506025530) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 98417296834572) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816731) (lf 1071934784021839884) (lf 17114816731) (lf 17114816731))) (node (node (lf 120958896808084) (lf 1080971125838446656) (lf 120958896808084) (lf 120958896808084)) (node (lf 106115557073053) (lf 864783492264230952) (lf 106115557073053) (lf 106115557073053)) (node (lf 6778806341) (lf 1071955127537877012) (lf 6778806341) (lf 6778806341)) (node (lf 116061638510497148659695680) (lf 8781316789903305113614) (lf 116061638510497148659695680) (lf 116061638510497148659695680)))) (node (node (node (lf 1204359) (lf 3309885) (lf 8707854076080038838292) (lf 1204359)) (node (lf 15503532199) (lf 1026913083681701928) (lf 15503532199) (lf 15503532199)) (node (lf 4899512329) (lf 1144019866924679232) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091627) (lf 108863664685126) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 221195) (lf 3539321) (lf 8781650068370359042084) (lf 221195)) (node (lf 3154485289) (lf 9298023787849274884120) (lf 3154485289) (lf 3154485289)) (node (lf 14430134471) (lf 135802302988339) (lf 14430134471) (lf 14430134471)) (node (lf 2056419) (lf 8707556831907562078216) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 878300894658461736) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 131951865233480) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520860) (lf 12013535244) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 999883785980035084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218043535) (lf 1008922877850550356) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 1144006672785145896) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260004) (lf 1062947928685772826) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326217) (lf 8781388847497343172622) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 7231970438291049119770) (lf 4630683653)) (node (lf 335881) (lf 105562780532800) (lf 335881) (lf 335881)) (node (lf 6375989263) (lf 9298276011418640646208) (lf 6375989263) (lf 6375989263)) (node (lf 69826438324327) (lf 1071978769118249054) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95667176464518) (lf 116561319460875) (lf 8191345264005464424508) (lf 95667176464518)) (node (lf 417827) (lf 1026907586928869406) (lf 417827) (lf 417827)) (node (lf 16711950489) (lf 806234502379896840) (lf 16711950489) (lf 16711950489)) (node (lf 16712114389) (lf 8781496930589865377800) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715094446217) (lf 1026927928967725100) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107355) (lf 1144046257217454192) (lf 12685107355) (lf 12685107355)) (node (lf 123710025162911) (lf 882803942785318926) (lf 123710025162911) (lf 123710025162911)) (node (lf 1139544861982818492) (lf 1062952873400696844) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 158336117375000) (lf 1117015865977405536) (lf 158336117375000) (lf 158336117375000)) (node (lf 1581121) (lf 9298194933431208296488) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 1062939679999754276) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375385) (lf 8191246159524894654478) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764852231) (lf 3293533) (lf 8191345245313766752282) (lf 4764852231)) (node (lf 128655344124066) (lf 1144040758854008934) (lf 128655344124066) (lf 128655344124066)) (node (lf 14698569875) (lf 1080990361923141704) (lf 14698569875) (lf 14698569875)) (node (lf 131407411994799) (lf 990866690986311688) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 136352529252472) (lf 8781641078763290329156) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 810742501396086828) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255135771) (lf 1062924286098300936) (lf 8255135771) (lf 8255135771)) (node (lf 2023639) (lf 990866693402886152) (lf 2023639) (lf 2023639))) (node (node (lf 120407194820755) (lf 1035935128759353396) (lf 120407194820755) (lf 120407194820755)) (node (lf 11658630518499585720364) (lf 1008893184392626206) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1585337444088922204) (lf 135799216537614) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023808625) (lf 1071977664975962124) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 88255274414894044227608610) (lf 1135043458626453624) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 9298023798844391161900) (lf 581699) (lf 581699)) (node (lf 6778593321) (lf 1071960077420576828) (lf 6778593321) (lf 6778593321)) (node (lf 3391779) (lf 7305604288900155785236) (lf 3391779) (lf 3391779))))) (node (node (node (node (lf 286727) (lf 3522869) (lf 7305793440084505690132) (lf 286727)) (node (lf 8412526037914533249156) (lf 138548935262332) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 9150593962542034059310) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846282987) (lf 990900781685899334) (lf 16846282987) (lf 16846282987))) (node (node (lf 92918464454791) (lf 3285391) (lf 8781532974780047196196) (lf 92918464454791)) (node (lf 4228243471) (lf 8264898033328603856920) (lf 4228243471) (lf 4228243471)) (node (lf 16443416773) (lf 9150666049822886068324) (lf 16443416773) (lf 16443416773)) (node (lf 1007733) (lf 7305577260705321746440) (lf 1007733) (lf 1007733))) (node (node (lf 7822230220957885309074) (lf 123158389817440) (lf 999920072146010204) (lf 7822230220957885309074)) (node (lf 2023591) (lf 963875883843240000) (lf 2023591) (lf 2023591)) (node (lf 1567320846489067604) (lf 135802974158860) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 9372081034554964132026) (lf 846758097832804364) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080563215) (lf 116561319460936) (lf 2080563215) (lf 2080563215)) (node (lf 139100905971885) (lf 8486367057400671240232) (lf 139100905971885) (lf 139100905971885)) (node (lf 7852564549) (lf 98416223846420) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 7305604285601620901902) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3178821) (lf 8781650059574266019860) (lf 1597587)) (node (lf 15503581351) (lf 1134999474738790440) (lf 15503581351) (lf 15503581351)) (node (lf 647179) (lf 8855401031261475225664) (lf 647179) (lf 647179)) (node (lf 139104396091621) (lf 1112511168515915868) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1206988890263601156) (lf 3391869) (lf 1071946879858491428) (lf 1206988890263601156)) (node (lf 7583834159) (lf 9298167903037351002136) (lf 7583834159) (lf 7583834159)) (node (lf 122609976631495) (lf 98415417589768) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 7231862342004387381256) (lf 1859763) (lf 1859763))) (node (node (lf 7895918115861830975622) (lf 1008913530189774888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 1008922875233304660) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 806225706689396750) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180253) (lf 846766893925957644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 999903581552459926) (lf 1117009268907638868) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 8486511172588747358248) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820014244) (lf 98416626499610) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260685) (lf 8117414147233648443406) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 846761400931418138) (lf 13221568645)) (node (lf 101166412513444) (lf 1035933477075992640) (lf 101166412513444) (lf 101166412513444)) (node (lf 1835152) (lf 1080980466318344264) (lf 1835152) (lf 1835152)) (node (lf 69826438094895) (lf 135804585246814) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9731948680) (lf 107212988088350) (lf 8781650081564498575420) (lf 9731948680)) (node (lf 1466531) (lf 783718704608559144) (lf 1466531) (lf 1466531)) (node (lf 136353804877976) (lf 882803942382665736) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980549813) (lf 8191237149027105013768) (lf 16980549813) (lf 16980549813))) (node (node (lf 828746454143238280) (lf 878307492130979886) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16845856923) (lf 756691603649003550) (lf 16845856923) (lf 16845856923)) (node (lf 140202699612319) (lf 990890333842407438) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634616894) (lf 990899676335603724) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10699552943005363372067) (lf 1080989267981631588) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8657575997) (lf 9372026945722454507560) (lf 8657575997) (lf 8657575997)) (node (lf 6913040425) (lf 98417297588260) (lf 6913040425) (lf 6913040425)) (node (lf 3162395) (lf 8191345238716696985614) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11208302727) (lf 3277151) (lf 8707863086577828479002) (lf 11208302727)) (node (lf 7315234853) (lf 1135043455203901560) (lf 7315234853) (lf 7315234853)) (node (lf 46734814781461) (lf 1135039055815114824) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144046262788374702) (lf 74775380721672) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10182981044251920580612) (lf 878307490654584856) (lf 999906878006476868) (lf 10182981044251920580612)) (node (lf 9002857885867424759956) (lf 1026915283510263852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853147) (lf 1071931485487259656) (lf 14832853147) (lf 14832853147)) (node (lf 136905708437688) (lf 8781713103371979554824) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 981871590655615122) (lf 878307492936286266) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557187757) (lf 8412724190796216795166) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843421) (lf 882803943187972116) (lf 1843421) (lf 1843421)) (node (lf 70927023743041) (lf 122054381387788) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 88255274414894044227608580) (lf 756688309945958424) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630403) (lf 1116987273641525292) (lf 1630403) (lf 1630403)) (node (lf 8120770601) (lf 1112497972765573188) (lf 8120770601) (lf 8120770601)) (node (lf 3309861) (lf 8781343814799604269076) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3506487) (lf 8781532965983954173972) (lf 286739)) (node (lf 3154452519) (lf 86871082860574) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768159698950) (lf 1144013269854912564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 999907980940656710) (lf 1941613) (lf 1941613))) (node (node (lf 6198790635083801870468) (lf 3359091) (lf 8707755005684329529380) (lf 6198790635083801870468)) (node (lf 11745419407) (lf 9297915701458217795608) (lf 11745419407) (lf 11745419407)) (node (lf 121510330671253) (lf 9150666050922397696102) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056437) (lf 8781316786604770230280) (lf 2056437) (lf 2056437))) (node (node (lf 2080579607) (lf 136352529350776) (lf 8781713150650979549278) (lf 2080579607)) (node (lf 4362543157) (lf 1080969474155085888) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 122057803939852) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889558109) (lf 999880487445102604) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6375858207) (lf 126456924258376) (lf 6375858207) (lf 6375858207)) (node (lf 9298023808194401697948) (lf 9371810772940340330536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681093) (lf 846761396367941658) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326211) (lf 8781343811501069385742) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3293509) (lf 1071938083765469204) (lf 872488965)) (node (lf 22542605918217) (lf 94567664255020) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794243) (lf 9150593972437638709312) (lf 1794243) (lf 1794243)) (node (lf 1135039063399416036) (lf 1071977669606621276) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9961593105863866925062) (lf 3383707) (lf 8707746011679214305340) (lf 9961593105863866925062)) (node (lf 1369129474180087848) (lf 9298239960631389061144) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16711868629) (lf 1112467182413004808) (lf 16711868629) (lf 16711868629)) (node (lf 8389599349) (lf 8707601867903835865096) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677893641) (lf 1080971124227833896) (lf 1677893641) (lf 1677893641)) (node (lf 16711622825) (lf 1080987066341130336) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 693632415926796302) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664527037) (lf 999889283538255884) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6509813785) (lf 1026938375871692886) (lf 6509813785) (lf 6509813785)) (node (lf 17114341567) (lf 9371954888128416448552) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 1112496871106445348) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211535) (lf 846754803861651470) (lf 3211535) (lf 3211535)))) (node (node (node (lf 882795696851320965) (lf 3359063) (lf 8707745992987516633114) (lf 882795696851320965)) (node (lf 12550791341) (lf 1144019868133081152) (lf 12550791341) (lf 12550791341)) (node (lf 5839167571) (lf 1080987063388209224) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567638062) (lf 135805658988654) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812127763) (lf 107215269789760) (lf 1071960073998024764) (lf 1812127763)) (node (lf 33538661720085) (lf 92369446305832) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376104027) (lf 1112497968739041288) (lf 6376104027) (lf 6376104027)) (node (lf 9298276040562678857908) (lf 8117459179931387346952) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10404369013426501148682) (lf 1080971124630487086) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 35738222026797) (lf 9371729702649489375262) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144037465621479582) (lf 999897533097164814) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 1148555360443678910) (lf 107760730013708) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1368227) (lf 1080990367493259366) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 8264925065921484406828) (lf 106115624304824) (lf 106115624304824)) (node (lf 8121016393) (lf 891816092325429308) (lf 8121016393) (lf 8121016393)) (node (lf 3293467) (lf 8707863079980758712334) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 1062934183045595162) (lf 13355835527)) (node (lf 33538124849165) (lf 756690509506084888) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308438262509879364) (lf 1144052852273938504) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584211053) (lf 6936615357632695353352) (lf 7584211053) (lf 7584211053))) (node (node (lf 86321931657363) (lf 1026927927625547800) (lf 8191345269503022563398) (lf 86321931657363)) (node (lf 1515699) (lf 1080959578550435886) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 98415418540040) (lf 14698569883) (lf 14698569883)) (node (lf 8389615675) (lf 693632409685573644) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 1026927929907249210) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399665309) (lf 774711499716657192) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504023779) (lf 1112497969544347668) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590849) (lf 5682263785514463297550) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 99517413499043) (lf 86871888756766) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 8855446056262632734764) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196226605524254760) (lf 999906877402497092) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3440943) (lf 8117306064141126238228) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 8707754996888236507156) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 864783497096069160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 1008911876090298432) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429734148749317144620) (lf 1071965570347876403) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 756688309946753158) (lf 3539315) (lf 8707854084876131860516) (lf 756688309946753158)) (node (lf 16040452239) (lf 8412526029114077249560) (lf 16040452239) (lf 16040452239)) (node (lf 12618104422856248672278) (lf 9372081028500401651824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 7231817306008113594376) (lf 2056439) (lf 2056439))) (node (node (lf 10671562903) (lf 954870333990141982) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 116558702215240) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 130849266098188) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366109) (lf 738675003700232204) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606218076311) (lf 139646433034251) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592315) (lf 1035920280117641256) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 1112497969947000858) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211529) (lf 7305649321597894688782) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 8191093043734633545754) (lf 1409392645)) (node (lf 2751766537) (lf 1116987275252531244) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 8855473088855513284672) (lf 6375989319) (lf 6375989319)) (node (lf 1135039063399366828) (lf 120954869964892) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 96217938927759) (lf 3178881) (lf 8191246184813662093372) (lf 96217938927759)) (node (lf 1369155863667114024) (lf 864778000343236638) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 16711868569) (lf 806229004821676040) (lf 16711868569) (lf 16711868569)) (node (lf 7852564533) (lf 7305757404690416893960) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330428896601853558792) (lf 878300894926897196) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 1117018062383415396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195735) (lf 846754799298174990) (lf 123710025195735) (lf 123710025195735)) (node (lf 1139548161054703804) (lf 882808885621522444) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 158336117096472) (lf 1144031966183538774) (lf 158336117096472) (lf 158336117096472)) (node (lf 12819226783) (lf 9298185926231953539112) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846534) (lf 990882085961695268) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3326223) (lf 8707745986390446866446) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617319431) (lf 3178845) (lf 8191246166121964421146) (lf 2617319431)) (node (lf 102266259734690) (lf 139647641436232) (lf 102266259734690) (lf 102266259734690)) (node (lf 14698586323) (lf 1035953265466703944) (lf 14698586323) (lf 14698586323)) (node (lf 132507192090799) (lf 738665108095467528) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 123158389719136) (lf 8781541999571487998020) (lf 14161191059)) (node (lf 103916265447589) (lf 1080956280015552552) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087635) (lf 1112510063367127048) (lf 6376087635) (lf 6376087635)) (node (lf 974935) (lf 891787501600555016) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 107214463893556) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977645) (lf 8265006123018195828766) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329693) (lf 1112518859862933518) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841401) (lf 1071965570347876364) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 55528357437477) (lf 1117024662070427760) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953567416) (lf 8412580083304722071596) (lf 12953567416) (lf 12953567416)) (node (lf 7584129097) (lf 999902479355985980) (lf 7584129097) (lf 7584129097)) (node (lf 3211553) (lf 1062927585975828494) (lf 3211553) (lf 3211553)))) (node (node (node (lf 40133852209159) (lf 3244397) (lf 8117414159328276348964) (lf 40133852209159)) (node (lf 12684992677) (lf 1008892088639291416) (lf 12684992677) (lf 12684992677)) (node (lf 14832804051) (lf 9150666047623862812768) (lf 14832804051) (lf 14832804051)) (node (lf 925807) (lf 8190993954647226564616) (lf 925807) (lf 925807))) (node (node (lf 117110136283283) (lf 1144021517937393688) (lf 8707863110767084290118) (lf 117110136283283)) (node (lf 2023609) (lf 1026919681556774964) (lf 2023609) (lf 2023609)) (node (lf 53332555817045) (lf 135799215603724) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 891790796242665484) (lf 16980599019) (lf 16980599019))) (node (node (lf 103364630364308) (lf 963877535526600768) (lf 103364630364308) (lf 103364630364308)) (node (lf 139100906021021) (lf 7084333443002902364200) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 999897533499818004) (lf 15504007331) (lf 15504007331)) (node (lf 70926621089889) (lf 7305577264003856629774) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 125906229469349) (lf 102265051545658) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565910645915652) (lf 9372026947921477763116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 1071964470836232243) (lf 8255283307) (lf 8255283307)) (node (lf 3244337) (lf 738671711339446292) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 8707709960891962720276) (lf 286725)) (node (lf 6641602578041397330052) (lf 125354795728996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276495052932) (lf 1144009971320029230) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 107760730431556) (lf 16846266603) (lf 16846266603))) (node (node (lf 79791760605869319544422404) (lf 3211631) (lf 8117450188125295378468) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 6641584554839210524696) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 9372081019704308629600) (lf 14832804037) (lf 14832804037)) (node (lf 1056881) (lf 6051198663690790535176) (lf 1056881) (lf 1056881))) (node (node (lf 117110136316053) (lf 107215269888064) (lf 1071965571556163654) (lf 117110136316053)) (node (lf 1564823) (lf 1135009371148746810) (lf 1564823) (lf 1564823)) (node (lf 1567305453124927572) (lf 107764152565772) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 17114816699) (lf 78073915621388) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 1116999922857476160) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 7822284270745919422504) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520133) (lf 1071938083161489428) (lf 59930162520133) (lf 59930162520133)) (node (lf 116061638510497148122693696) (lf 666610818766503950) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1335431) (lf 3326269) (lf 8781641052375011262484) (lf 1335431)) (node (lf 11745419427) (lf 1035920282936459304) (lf 11745419427) (lf 11745419427)) (node (lf 1477220814650114056) (lf 8265096213702441074752) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507057873069) (lf 108860242059334) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 147335430619140) (lf 3187075) (lf 999889285820432420) (lf 147335430619140)) (node (lf 4362461229) (lf 9371810764144247308312) (lf 4362461229) (lf 4362461229)) (node (lf 14967038151) (lf 135804450734131) (lf 14967038151) (lf 14967038151)) (node (lf 2056403) (lf 8781343808202534502408) (lf 2056403) (lf 2056403))) (node (node (lf 10671546503) (lf 878307491728326696) (lf 10671546503) (lf 10671546503)) (node (lf 12416622761) (lf 136349911810120) (lf 12416622761) (lf 12416622761)) (node (lf 1135028616763703452) (lf 8590909452) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672121417788) (lf 1062934181702746124) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122608365592719) (lf 1026937276360065108) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 8486457129393218813992) (lf 4228341791) (lf 4228341791)) (node (lf 1062975421309026468) (lf 1071941381091909658) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178765) (lf 738668412804562958) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 8191201130125690634266) (lf 4630814725)) (node (lf 92919941079177) (lf 954868683783176256) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731087) (lf 9372062987713613070400) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324271) (lf 1071978765091717214) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95668115996815) (lf 107212585435160) (lf 8707854098070271393852) (lf 95668115996815)) (node (lf 417811) (lf 1116979579476443166) (lf 417811) (lf 417811)) (node (lf 136354475983060) (lf 1112479277041090568) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712114357) (lf 846751505326768136) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268876937) (lf 1035935128222482476) (lf 10268876937) (lf 10268876937)) (node (lf 16845873339) (lf 1135043456009207928) (lf 16845873339) (lf 16845873339)) (node (lf 140202833862815) (lf 1112496869630050318) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089087) (lf 1071960072789655564) (lf 2089087) (lf 2089087))) (node (node (lf 1335331) (lf 1135030264486920288) (lf 1335331) (lf 1335331)) (node (lf 532543) (lf 9371981909726180720680) (lf 532543) (lf 532543)) (node (lf 7584145509) (lf 1112518861339328548) (lf 7584145509) (lf 7584145509)) (node (lf 3408153) (lf 8707754993589701623822) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764917767) (lf 3342685) (lf 8707854079378573721626) (lf 4764917767)) (node (lf 1417261) (lf 1117024658647875696) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 1117019159478976584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773485231) (lf 999873890375270408) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 138551552508028) (lf 990899678751719492) (lf 1220629)) (node (lf 134702859460757) (lf 837764099160358956) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967087323) (lf 1062947927477813256) (lf 14967087323) (lf 14967087323)) (node (lf 2039929) (lf 8707863076682223829000) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 1080971125033140276) (lf 120409073901723) (lf 120409073901723)) (node (lf 11658900736126696767532) (lf 1080950779504295966) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15101321437) (lf 693635709898276884) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808609) (lf 120954869743628) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88255274378863047984037892) (lf 1144050657881211000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 9371810775139363586092) (lf 680003) (lf 680003)) (node (lf 8121098313) (lf 103366106546236) (lf 8121098313) (lf 8121098313)) (node (lf 3178789) (lf 8117261028144852451348) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 8117450179329202356244) (lf 548871)) (node (lf 8412526040113556504708) (lf 139648446890110) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848834) (lf 9298167915131978907694) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1958123) (lf 990900777659367494) (lf 1958123) (lf 1958123))) (node (node (lf 84122371432581) (lf 3309935) (lf 882795695508586532) (lf 84122371432581)) (node (lf 7449600047) (lf 8412471985918548705304) (lf 7449600047) (lf 7449600047)) (node (lf 14295802005) (lf 9372026978707803340900) (lf 14295802005) (lf 14295802005)) (node (lf 1007699) (lf 8117233999950018412552) (lf 1007699) (lf 1007699))) (node (node (lf 7822230218758660702340) (lf 125357413072996) (lf 8781713149551467921500) (lf 7822230218758660702340)) (node (lf 2023575) (lf 1008911880117026880) (lf 2023575) (lf 2023575)) (node (lf 123709890978005) (lf 120952453488652) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072701) (lf 882786895388639244) (lf 2072701) (lf 2072701))) (node (node (lf 6375596055) (lf 117660831105096) (lf 6375596055) (lf 6375596055)) (node (lf 139100905971869) (lf 8855301938875533361192) (lf 139100905971869) (lf 139100905971869)) (node (lf 6778560549) (lf 81372451364884) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 8117261024846317568014) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3195205) (lf 999880489727410196) (lf 1597603)) (node (lf 15503515783) (lf 1144006673993547816) (lf 15503515783) (lf 15503515783)) (node (lf 876611) (lf 8412724209487914467392) (lf 876611) (lf 876611)) (node (lf 132507057823917) (lf 1062970470351863900) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 3416479) (lf 7305793462074738245692) (lf 1171471)) (node (lf 4362444841) (lf 9371954879332323426328) (lf 4362444841) (lf 4362444841)) (node (lf 122609976533143) (lf 74774776741896) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 7305649318299359805448) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 1026927928699289640) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 1008923974744932438) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 666610818162524174) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180221) (lf 882795691481792524) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 999903581552459918) (lf 1135023667417153620) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575611) (lf 8855446054063609479208) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 135800021843994) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8191201123528620867598) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3342675) (lf 7305793443383040573466) (lf 11074183301)) (node (lf 92919873962120) (lf 1080969473349779520) (lf 92919873962120) (lf 92919873962120)) (node (lf 1966224) (lf 1144030862041055304) (lf 1966224) (lf 1966224)) (node (lf 110621361578709332567834702) (lf 1071986465699643500) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1204243) (lf 107213659177000) (lf 999902479959965756) (lf 1204243)) (node (lf 1466515) (lf 810740302372831272) (lf 1466515) (lf 1466515)) (node (lf 136354475983000) (lf 1112496869227397128) (lf 136354475983000) (lf 136354475983000)) (node (lf 16443547861) (lf 8707745983091911983112) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 107214061240366) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9371702681051725103134) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579551) (lf 990869991333789710) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 999906875724562444) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11208532131) (lf 1117018065000661092) (lf 11208532131) (lf 11208532131)) (node (lf 8657575997) (lf 9298275998224501112872) (lf 8657575997) (lf 8657575997)) (node (lf 8121098343) (lf 90168544387108) (lf 8121098343) (lf 8121098343)) (node (lf 3195163) (lf 8707854072781503954958) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 8781650062872800903194) (lf 13355786375)) (node (lf 4094009357) (lf 1144050654458658936) (lf 4094009357) (lf 4094009357)) (node (lf 64327672045637) (lf 1144046255204073544) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144046262788341934) (lf 5460875831733246869512) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10182981059645284720658) (lf 107212584845336) (lf 8781713136357328388164) (lf 10182981059645284720658)) (node (lf 9002839869819446395028) (lf 1080958479038808108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070931) (lf 1071955126732570632) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 1062924287440945160) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952629915) (lf 107214866546746) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557187741) (lf 8855464062964560855070) (lf 106115557187741) (lf 106115557187741)) (node (lf 1859683) (lf 1112496870032703508) (lf 1859683) (lf 1859683)) (node (lf 70927023611969) (lf 1071986461069115404) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 95119098552483) (lf 774702708455473176) (lf 95119098552483) (lf 95119098552483)) (node (lf 1728707) (lf 1144008871808401452) (lf 1728707) (lf 1728707)) (node (lf 13282196226605658701864) (lf 990899682174271556) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3326245) (lf 6936714443421567451156) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 882786899415564308) (lf 548883)) (node (lf 6912548903) (lf 1008893187614048286) (lf 6912548903) (lf 6912548903)) (node (lf 126458200121538) (lf 8412724202890844700724) (lf 126458200121538) (lf 126458200121538)) (node (lf 68726792478821) (lf 999907976914124870) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 684626317392527492) (lf 3391859) (lf 8781541981979301953572) (lf 684626317392527492)) (node (lf 16040452263) (lf 9150368770466037219352) (lf 16040452263) (lf 16040452263)) (node (lf 134705007206549) (lf 9372026979807314968678) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007267) (lf 666607520231620616) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 138551552606332) (lf 1062971566440939614) (lf 5838675991)) (node (lf 3825639465) (lf 1116998271174115392) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 135804584968204) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492573) (lf 1062930883167813644) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52228882915343) (lf 131954482479176) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401632412) (lf 954855485617012776) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681061) (lf 882803943590625306) (lf 130307497681061) (lf 130307497681061)) (node (lf 3547567) (lf 693632416530776078) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 7231862351899992031258) (lf 1409359877)) (node (lf 2751782921) (lf 1008900884195442732) (lf 2751782921) (lf 2751782921)) (node (lf 1925315) (lf 9298167925027583557696) (lf 1925315) (lf 1925315)) (node (lf 1080994218402152620) (lf 1112519964609069148) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9961593105864873598986) (lf 3408255) (lf 8781532987974186729532) (lf 9961593105864873598986)) (node (lf 1369155862459154472) (lf 9372026936926361485336) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14430150809) (lf 666607515064238088) (lf 14430150809) (lf 14430150809)) (node (lf 8389566565) (lf 8781388844198808289288) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 1116999921246863400) (lf 3825410069) (lf 3825410069)) (node (lf 16711622809) (lf 1117015863360159840) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 738668407637180430) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664395965) (lf 1062939679260966924) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6510092319) (lf 1035945575126450262) (lf 6510092319) (lf 6510092319)) (node (lf 12819325103) (lf 8486529186987256873000) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526567) (lf 891802890870874148) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244303) (lf 7305793436785970806798) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3408215) (lf 8781532969282489057306) (lf 1105927)) (node (lf 15772016813) (lf 126453501706312) (lf 15772016813) (lf 15772016813)) (node (lf 5704933395) (lf 1117015860944044104) (lf 5704933395) (lf 5704933395)) (node (lf 110621361578709332299202606) (lf 639585914816921608) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5570256915) (lf 13087408200) (lf 8117459212916736180292) (lf 5570256915)) (node (lf 93091568025198314593337380) (lf 1008898685977493544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869907) (lf 990866690986631176) (lf 6241869907) (lf 6241869907)) (node (lf 991351) (lf 8191246156226359771144) (lf 991351) (lf 991351))) (node (node (lf 10404369013426299748362) (lf 1116999921649516590) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 68723839311931) (lf 8412526032412612132894) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144037465621446814) (lf 1062927584633184270) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1148555360443547838) (lf 990900775847247884) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1859747) (lf 1117019164512288870) (lf 1859747) (lf 1859747)) (node (lf 106115624304824) (lf 8264979109117012951084) (lf 106115624304824) (lf 106115624304824)) (node (lf 8121016361) (lf 990895278289027123) (lf 8121016361) (lf 8121016361)) (node (lf 3326235) (lf 8781650056275731136526) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 1071941382300352538) (lf 13355901063)) (node (lf 59927477723173) (lf 774704908015599640) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308438262509879316) (lf 9150666041026793046100) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926084202605) (lf 7231763262812585050120) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 99516071190675) (lf 1035935126880305176) (lf 8707854103567829532742) (lf 99516071190675)) (node (lf 1564857) (lf 837768497206870068) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 74775381598216) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 738668406630367244) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572230805) (lf 1080971125435793466) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021045) (lf 8264916056523206393896) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772459235) (lf 990873288056397844) (lf 15772459235) (lf 15772459235)) (node (lf 70926889525345) (lf 6051198666989325418510) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 99517413531813) (lf 92369446895656) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940565910847266882) (lf 9371954890327439704108) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925227) (lf 1112511166905303108) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 8191093040436098662420) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 8781541973183208931348) (lf 1204357)) (node (lf 11342766243) (lf 92368640999464) (lf 11342766243) (lf 11342766243)) (node (lf 4899528773) (lf 1080969471201968192) (lf 4899528773) (lf 4899528773)) (node (lf 13429788193594314407980) (lf 1071965574978715718) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 756688309946753156) (lf 3252619) (lf 8781641061171104284708) (lf 756688309946753156)) (node (lf 131403384938639) (lf 9150395792063801491480) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419007622332438) (lf 9372081032898448162936) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 7305604282303086018568) (lf 2023651) (lf 2023651))) (node (node (lf 10268893319) (lf 1026927928028200990) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 123155772080200) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 130853897093132) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329366077) (lf 882790193923571724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 105014032031887) (lf 139646433034307) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592303) (lf 1080956277062434856) (lf 4362592303) (lf 4362592303)) (node (lf 130307497435301) (lf 990876586591281178) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227913) (lf 8117306060842591354894) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 8707601877799440515098) (lf 2483134469)) (node (lf 335909) (lf 1135001673762045996) (lf 335909) (lf 335909)) (node (lf 7449731143) (lf 9150666030031676768320) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 135804451029084) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 3211649) (lf 8707755018878469062716) (lf 96217938911367)) (node (lf 1466419) (lf 86871888166942) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 693629117391912968) (lf 16711950549) (lf 16711950549)) (node (lf 7852433461) (lf 8117414143935113560072) (lf 7852433461) (lf 7852433461))) (node (node (lf 84122774184073) (lf 878304193461829676) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751532957909018) (lf 1117019161895043174) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862875) (lf 846775145766289422) (lf 140202833862875) (lf 140202833862875)) (node (lf 1139548161054572732) (lf 891816085010481164) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1297089473536049176) (lf 1026943873429831776) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17114325167) (lf 9371972902526925963304) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846502) (lf 1112510065246175268) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178773) (lf 8781532962685419290638) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3195229) (lf 8707755000186771390490) (lf 4764803079)) (node (lf 128654538801314) (lf 1117015862554853472) (lf 128654538801314) (lf 128654538801314)) (node (lf 14295916691) (lf 1080989262411497544) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735783) (lf 846751500762972168) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 125357412974692) (lf 891820486949388356) (lf 10403111059)) (node (lf 103916265447573) (lf 1116985077034582056) (lf 103916265447573) (lf 103916265447573)) (node (lf 8255168603) (lf 999873890375589896) (lf 8255168603) (lf 8255168603)) (node (lf 2040055) (lf 8191345235418162102280) (lf 2040055) (lf 2040055))) (node (node (lf 120407194837147) (lf 954870335466537012) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311925) (lf 8412580075608140677150) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338141) (lf 1071955127135223822) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841393) (lf 108860241657868) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 55528894308389) (lf 1135039060579942512) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953551032) (lf 8486367059599694495788) (lf 12953551032) (lf 12953551032)) (node (lf 7584129065) (lf 1112511166368432188) (lf 7584129065) (lf 7584129065)) (node (lf 3244321) (lf 1071934785230585870) (lf 3244321) (lf 3244321)))) (node (node (node (lf 40134926082057) (lf 3260781) (lf 8191201135623248773156) (lf 40134926082057)) (node (lf 15906218149) (lf 1026906487148806168) (lf 15906218149) (lf 15906218149)) (node (lf 14295916741) (lf 9298240000213807661152) (lf 14295916741) (lf 14295916741)) (node (lf 8657969263) (lf 8707502788712033533960) (lf 8657969263) (lf 8657969263))) (node (node (lf 86321931657349) (lf 107212988186654) (lf 8781650087062056714310) (lf 86321931657349)) (node (lf 1564851) (lf 1035926880811532340) (lf 1564851) (lf 1564851)) (node (lf 68725987057755) (lf 98416222961676) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 990869989521211404) (lf 16980599003) (lf 16980599003))) (node (node (lf 120956816408724) (lf 1008913531800387648) (lf 120956816408724) (lf 120956816408724)) (node (lf 106115557138605) (lf 8264925063722461151272) (lf 106115557138605) (lf 106115557138605)) (node (lf 8634112179769926238370) (lf 1062947928283119636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926621089857) (lf 8117234003248553295886) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 125905424130181) (lf 105563586428992) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377182341) (lf 9372080991117006307372) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960547) (lf 1071964475467087940) (lf 7449960547) (lf 7449960547)) (node (lf 3260721) (lf 7231970434992514236436) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p42166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b0e22d86b0a583091404052bf848a455295ec60f246d225e44b8690a57700940b9529d804e082a94ac29d0c1e4a520dfc7cd253a06fa934c339256d21ee43d88a924d14ae695286b0a56f0a749304791808216243c852b58e9e1ac2959cc1f08922912928c0290875022e0d092508113022c0008088a563016492f52af8f5a4ab63f081c4a55703c43e0c89f0f814aa63e688a7105921664518858a54f074410652a587e2184421d48818c262202951c0690196030a440c6110d6110b621680ab0f5e21bc440842b22ed4a860dd929f8f9a4a7645387daa4c70a7493147e390521f8a94dc43b2533183430586b0a52f0f2c0e0529584ca009c064485180822144054529386720992948c3eb009a1012947c20d05c20c42946c2b903824a2e1438187019121463d7886f110245da3e3c7c710a1475627391d50aa94a26278860d087505be279816ea50f075c132528588764a0e1f886b0a50308fc15e527f89ce497293ec1d104b949ee0e88206904322a441052798aba142293bc32d07ad49d6170810ea40310b42149200a4e713cc0b9527188d2043a937c06901960312411c88d104549b6138826f1eb51ec641487b0a4d7009c06247e1911a1f82934c7fb0571499e307923984ca48e413052659152217a931c60f0cd949863078265005e10ea92fc24501094976307843aa4b70a7492cc60f233d495e06d8744a4ab0ce4929c60f04c9494606d84f302d9493e01a80a88ab31b943708558a49b1b943708550a497069c1df80c8a493074401852478b12163c854524586021ab42df52438076163c120887790ee0fea920c2d1041948fe01a8084a47b0d140b7523ba436034c8fe47d3911a1f4a91cc1d1050948de0e88264a46b08fc8c1523380a609f40e8820aa46309cc913d227015148be390827b0c3e44c4055522d8c3e48ae90b8864a4530b3c1668030a44f44c430f522584e6460601a82452301488e09781b9013608cc15e5221853a031290fc86f100147e602091f8a43b014424a8402a437028401e80a6a43300f405691310c39485e4378880a42b1c14370853f0ea5196e32d843aa36f1b841dd91b68eaf1b843ab5213809a101a3d9c7b3114e1e6a426c84d08651e7e44f879ea42311a4290520f8f6a4836454887aa41715d48c85209825206a2903c3b507b90cf6161833c916b0bec17b81a8916722d445946ed8dbe0cd4376520589c2065c0a95203860e0f72900c0d302a547fe8fb80a8905f22a441751fd82a647ee89a87a6a3f3029c1fc91f78f6220a441b51f5828e025a8f9c0e905b1206645a8818a3e308942e051ef8232115424f51ed872218da8f5c6df0dd946c636f91b0a3d3129c2a951e788fa1ac28f2c6c90c5a1cea8f1c3b307b9478636f83352361474e1df866a901b1b248e947978f2e203216cc2c105b1477e37086fb0ea547764578850a3771b8c8dd51db8c621d028ecc6cd021d475e364873e85e30b2417851d58df61cf28e9c62d0e7906be2458110835706ac18381aea3a306f48e7c7a9239b22a43ee51cb8d9218b42d191c98d4a1cea8e3c6cd0e7d47162b68522a38715b429051c18aea168a3e4c8a30f9146fe36f86c323760be437648958dbe1b1c19586ec8f8f22bc3e347998f32225434851bd90aa1f128ddc5750b8146e632f85c2900f22bc40351b78e0e1d5a407c799101e0bca8dac07f1d16107c74651b3845a19842e151b18d821bb28d7c6fb0d6146b636882eea3570b2c37087070d610bae16482ea85df0b2417751a9828e026a8d3c3a5234b1bd419dc2c30675215645a8854a3471bec3aa51a18c12467e0e8825ea33b03b48cdc8330f8722343e1474589da05b23a0c7450d2a1d028ccc6a50b4916b636587428b4f1b8c114857d0b7d0f7e2d386970b590f6e1ef82f707b5465e5ca8b890ece2e42640cc3919021dfc6425195987e32643b18c9aa327036c0b651918d9e168a8c7c3b50ead46361998250a317129c20c5189a2f2162443bc8350be21e4e3c98876a30f21f4418c89f1061224e18283d689431b74250441b87da106a3fbc8930fed094e11285c2849f093c17c8252a30b08b42ba85bea30700fc1359181815245fe15b917d8f5222a43fd51278186031404c809702520ef41999126a2ab108c8aa45458a8a06b28bdc68322ed45e61f1858900760fea3c8c0a90f561e4441883faa2ef162430e5175864a0f628b9c50922e31eb48b7c88d10c545b611482270cd545ae36486b0a2d3182421d51678c0610ea8b2c1d70d61458e41a87ed90de1fb28b0c4ef0d61457e34486030c6d457614880b4a2b7169434485bea2b313cc21d512f807e44bc054c0a10151455e023823d0842455602f8084816b028c05a5153808e08fc2c781e6a2a3026404b83330499453e19783dca29b12743488857229722bc44b4839914e20e28a4c6790c39451e1798805116a203a8a2c1350379450e01780210809450603280b4a27f1a24227513d87821bec895513b8f4e44e645387b2a26f1e6c89ac8a70f9944ce3e788a90f6944c6440886f0f5d44be0f387ab0fd7227c3f5512d88aa1272895c6e10a8e1d5a894c0f501fe00c2893c6e3044a0c42892c3bb0e0e0d3a0f9c1f303fe00c2891c22d0b8944868908c950bbe2f0a890c5c70b9a2f2288fc5c70b9631aa88ec2250b7d07e6258812109a107be0f781f90061) (q (ReplayFast.packedGroup 6 0x48fa9e7c03504824e14249923ea78f16742cb93c6a79b18a421d53cb89ea1ac2289c2670c76144c8b453c9853a4682981d31b26061ac29e3d31b0a4a148c39691e6a78b09ac9dfd3bf25ed4f0e98580a6a78309ac8ab93bfa616493a9dec47111454eee0cb80b2a753101498793a908754ee623880eca76f11a424d84c8a76b107c9d753b3a27645029d8c7a901514ebe2c783faa75b11c41fc53ab8f6a1ea405553a989e216549c853a7864e1b4c17653a58e1e18d29d1c7a701514e86029859f080d4e7e89d80a8a73b0eec383875aa3f310fc8fc539b8cfa46029ccc5750b7d4e5e14382b6a68f111c9a353958fa610ca9c9c245084a021424983f8a6134c24053539188fe1234358538f89b6055a9c6c4d50a0d4e2e41b93898f62029a9c3c7a7014d4e162c7842507f54e0e14391a0a7030edc96b537f82c613d427b916504c54df60269356a6f720ec9bcc7a9014d4dde31d93758d961cfa9b9c8390f354d7e9af9364a6e301142c4932aa6df1c2c1a7536d8622049e091812700614dae0069152a6d344e405953678fa61ee4059536581a6054a9b1c6cf09314d8638b86850c414d7e954932aa6bb009404b535b838e494a9acc6830c394d5e247930ea6ab160420253538d9e16929a8c06f00614d3e38b86850c3d4d362538416a69721742835349a65a02529a3c05922b94d1633885570b5e126c20a534389aa21329a0c075050e032299fc1cf00614cf626d81549177207c45d533b807a02a299cc4310a114cde2cc85a10d614cae23883fca4871b0c2ba85a4a477223c329521989b648160698156a3f316c420951ef806a029a24ac051092a101a8dcc4e10159462602c80b2a2b709cc927512d8846020a893c0750191447e14891409187065c44288c1801602ca457c075018522b603783ed249122a619c929490ef0f8c43b48a780d2449a451c0a123f1227e052923a913b1094921489b8142486244cc57522b507e637281f8815b00f4056479187c61e4244bc4252311223636e91ee910b029490248758dc246e21fcc3e307f10ff61f183fc87ef0f8c1fb43fb87c60fea19fc2c3067d127636e849c90871b7489646e98dae1ba224fc6dd093d1d3636c874c8e971b643a5441587ca10520acc0a502b10546052815082af02940ab4155814a0552207c3e5081d104e1f284129057172488f4153814a054a05bc0a3016d0b5e16082d685b70b0416d40b1814602c2059c0a3016510461f28410814f028405340ab814202aa40fc82b103d1f2e41587ca9053228c42147e591461f9200dc8290035209e41488268fdf20a43f747d790521f5a3dec8290f79204e45488128fd322a43f4485b90ea216a429c87510a5210643a884090df22bc44b41cd915e0732434c8af1159206e457881a843b21bc10e484f90de230a412c86f1049212e44688c08f1f227c3c7483d913e20f23f8c8a70fe11e36453878c9093229c4424847914e21a2348c89d0d21211644d8690908722643484459909e1162219c849086520564238432902721142194811909610ca3f8c84308650bce40a82f28fcb204c179479590220bca10ec7f1043907363f281cc80371e5400d478f8f1e006a3c6c78d003549161f184250b1200ec99551418882028c8a0521387d6484a8f8c6e323e1468e37091a2a3671b8c8d9518f8dc2463a8c2c6e32309094e3718252a2f310948bc441d87da107220bc3ed082d1d4e37087528eb71b843ad47558dc21d52233c3ef08cd1d66370875881cb0b3c07242ed85920bb22e0c6e30b81448e37191228b8b1b8c2e245bd8dc616f288ec6e3223916fe37185be8b871b8c2e1441987da10622bfc3f10afd10061f58400880f0fac203440587d61012258c6e5096110261f58408a43b1a8c92251fd87d648728d0c27f2341222e445886d911a21b2056c0a101a647f40564493905e1e72204c05309261684204531b89d64c6a99ac3ed243949260259248911f21bc44753338e921952201c04d07d6121c2015331809e082a997c70104c54cb6035806d06214cae1fd9329a30e18723d2c8290f494c9e01e803f1fdd027e143825e813b027400e809ea64b1b2439e532387d6121c0298402a6431c84284514b80be48fa108c2f30d22452c408420984220084104531f88ba13e298ec19b06214c6e27486b08f9b1f3445393198fb6070298bc86f067220941b35315850e0ad240bc2f31056205a3e7c8a90f9d4c4e015810ea50f184494351cd862201cc14a80c890bf473442f53118d821cf2987c3eb080548262aa92090aa14bd627981a125e94c361228088a6171e743d4c8a90f514c263d488a90f3a4bda983c1fb049d4c161e9871714a54c0e1f7843aa60315ac52452ff8ad6112a97ec46909a14bee1f5805308094be6858871721714bde01a92bea24b0b2c892486390c6223441952f582da4bce01280c2a5e31c143ab52ef8e42187a976c035048a4bae054917d05794ba65e78bb30ece2f4a12bc25708754b9e8be82b8a5cb0a6418852e380d2012404a52e187664b440d852df87b627fa400c86f050e200415c434f85960ee41a752dd853a032296dca5514921d9c52852d98ac6142296bc2cb069d4b5614e860f04bd4b4e2b18c36a5a30bec1ea52cf8e321c847e952cd87960ae2965c6130d614b261e68366a58f074413152c58c1e0982401c8291005) (ReplayFast.packedGroup 6 0x106aac4c04f0211561e15c94e7228144cea018885a266221270dcd592282386aa6bc04f021a042c16494d6ab0b5614ac385eb0bba2eeaac3d5851792179464655858bce17b42f08bb8ab07560cac28c5f0bc631aaac2c5df0bd23182ac1cb9f1742176c5cd558187da52ac8c5807501994da602c93690f4d55fe13986790c3d55f60c38552aaf701d48c555799182054aabbd21b2aeb45c42835573905e4eb2ab8c06f083155be25a8418aadb0194209556b85721fec3fc87a9227202a400080b0a8fb0a44a3e556984e602aaab3c43902ce0992ab2c34b069a1d52ab1c097013208840a15561a2de1432aafc7490a7522463d88890aabb0194208555b89b64d92aacc60904c5555e431850aaaab1f5c433555387f2218c28355518e922cea0a2c1452a9f0b7c084554d8f5e1eec05480010165552e0158262aa930104053554781b655161a28170aa87026c25e8418aa832254103553f8cc254f611685beaa7708841265539806248a41138310aa6f1bf437f843aa253088c10f9128875b0eb43a55535803a009c1075533856a02141438057019153be01f858b29dd54c637d873aaa5f0e041ec552d80ea0312a95c6f10e9554a635c831d06be47caa93c3bf0cc6468aa92c6cd0e024b5c17b83b723420baaa91c65b0ea90d3e0ae834eaa4354845d08b9d0b922e6aa90d5210bc6175c62e552198ce1734630551f8c0618e2a8ec6fb0ead49e626a9278a9b3028c0cb84e129b202caa8dc4e70875546601f951784f202a2a8ac001014d544e13c95118b1644ba40ac3e51029543e2d8950aaa1b16042f8550b8be21e4c41f55098e1e1482a83c5f70e1e18e2a82c5230a52134c38787f110f2187aa81c6030c69524ea499192aa0310e431b54ff8872148aa0bc037282d53f69b4879a8a0b45bc28253f18c7a18dc37e93f0a9f71e3c3d554f9850e031aa7bc035006e3c32a7ac18901651fbe3f78882902b47e42fc8814a9e7017ca22c035288953c6906861ca9df1874a76d131015153ae26d8812a9d30adc05b94e7a2721fe2a72c445032602da94dc3ed2535538e89c94baa9c3009404d54df89e606c2920c5812481537624086b0a9b7180c33654d98f7a21329efc60f27bd535e06c8310a9ab05240854811a4762042a69c1e7001a0212a68c12f021d533e13694cea943011ca5054cf8bf25304a3854cd8b4e098aa65c7a5010953260d280c2a98f20bc1fd54c580160202a3fc4f128fd530e27884ef2915530690b8810a97f1a0c15b54bd808e164c1fe54bb80ca11040594815907a2052a5cc4ab083152de2af81c0a96b0c2c0d854b390e21ef4a1654b18a6e52be24d8418a95b0a4405b48a780de106c4538418a95701bca54c3ed23154576223915ca94f11c49d688632719529614891410f6e20f48fc54a38e2e158c28654a1a76a458c8a9549f908e2172a4cc833106e1f0c3d2949901d9527629285230d96526e37e86b0a933002c041401b803620dc1fd52b7a24a4adaa4bc0d328910eee38383bb0ea9525602c8045282e124c9d65493877205c29d6c045275952463099390a91f01e42df8416a86f064c2af9436a91b13dc27a948b8b2a166c358548780be00dc2119486a91345bc2195487a82e52163cd9483907247e2a40d38d285a1ef4433547f8c2610eaa3ec189088e02dca3dc65328f3223c3dd5477806e0164a0b879d0f361f3c89c9200a8eb11040c49188a8e7071c8a954718b264522a37c5670a4151b613580a70f5e1fb48a9546b8622051497151498bf24522a2bc04d07d64a44987859527ca515c9c841438296050c18852858e5a4fcc94254698d921692a33c34b04c951962739168a8c7110c3f8519ba3360fe2a30c3f51301517e01580cf041a0b44075545d890a4fca9eac1d127a9516e27385670a454b9614a92e4a8b306940d38310a71b157c9c6545789ee10eaa2ac4d30875514e1548b76a8a305dc06d8170a89f1e743d491eea89b1eac4189178903f207c348544b85ee06b2a24c18b288f13840a95445a786505a93ac14924e94c760388073062113960cf931c89c7138c2728477108b214c42251dda7e610ea24ec455093a11dc8ee8856a88717dc21d536789b606249b38152a883009c106543fa5324562a1ec14902820c42a1dc04f05d550e61f69166a86f50b4a1ac1bd28671f843dc51a9809246a2a18c079062150b6222942ca403062490080b2a85f034c076542d832602caa15c0db2853012424581470215128e2518466a84f107ca0d542580ca1104a11c189284302cc89d80a6a83f180c8ac541d84824552a0dc0410b1250669fa80a6a82f04d404154158c1e4562a09c25f04c60884a08c3b70545503e8fb932aa81b1f0c3d6540b84d602a2a04c1d70afd501e0cb80aca73f4e7c8a05405865a0932a01c445032e02daa00c0db021207c401853ff82121b4c08553fd80d248829fdc32705d54fe606d88aca7ef0104135858f01524fd68fb83faa7e7181c9f8c6050d614fbe36882f0a7db034c44253eb83ae16a29f4c2070416167417653e788260a1c2d7866aa7cb181c3029390a7c74c6c358860708754f862f08adea7bf0a7413253dd902621aa9edc3eb08754f3e21293cea77711149dd53d981ba119a9ebc59f25f54cc699882ec82274e0c8a0410d8226007c08653d584fe082a9e9c4eb09da4b5a9e8d24f2616))) (q (ReplayFast.packedGroup 6 0x305c07f8f17092a576428b8177079e15847b492d12bbe3d6c734842100764b447ad95df1cd2017c793912d0f3a1e6c3d087cf10721f848fc8f6f24d206ec0c381890aaa4adc78152699e4e04bc0da84cb09361044214844102aa49a4781512d80be020c042941d025e08ccaee8f36892b3c5c24a8f5081ff1b0439b86c90d961ccc36682570ada305caec80ff0ac244b42009012a25b125487492d1225a575e09784d0a25b577c7678035225a1e74aeb87a9009e02a413a908aabbf051c26855d78f3a1ea4aeb80a8a25b3b3c86d805f006a44b207fd5df16021b0439b86c90d961ccc36682570ada305c28b80fe97c707e426340ffabb20f6c1e680ff0126023c5f195e081ff0f34aa487ad0fc204bc0dd81870ac21eac3cf804101fe40ac7498553094e4074894c05f0842020a07fc3cd2a920f6c3d7921f01fe2f8caf095d72bc6261c894918cabc71df415e55d784ce575aaf0d5d1041242045b94be384665744104908117ba178c5f155df8d821b2c2b684d0abb3401c24a90b51e8a55243d5879f09a204bc0a38ec3261b10949864c17960215b412b86cd0e661b2c36487370d82305c26855cd87a61a1c15e5441805600840875313809e4c4c1074c17825e305ca2081771e2e0f3c0e287dd0f5255248098bed080e3fe401995cea8835104ae655d7a102574e0e8820eaba34a9c14255cd825e305c0be849501fe3d441e781c50fba1ea41ed826f17b602a41428035254e024c7675441825e305c1e69440a5a3129c2634c17a00e125485a8f452a922e0e3d687e1165b0f4c0e24b018ada095c36687330d961b2439b8b830a46139c2768b01092a305c96890cb0ac22cb2a20c3db184e30bc1fa8c1ca5a32cb41e686c10d924b44a2083db162d51063b3877d0b920f6c58d8b151626197c8ef52d1967a1e041ed8b109833115423b4b2d8d961b245998b2d07ea2c7a60bd0b521d241541e7856103162c3c56189fb876627ea5c1c10d0a462c0680383cf09ce13b48158feb0ac2062c5878ac307664b440d64afd87da10ea2b8c57104212a1e03a841894ff2c2458583f5162127ee19783d888130074a2042578d821cdc36486cb0e661b344fd840914fe3bbc09790d31ee2573401a80a90f5a1f8412b84e709da445c83a818b150d095e8698f711dde00d4ae680a90f561e7c12b8fdd00b2020c200842521e1095e7b8803521a6573405487ad0fc21eac3cf87af243e0f2c0dd818715fa0224041823d00ae017c85580c9220a08241f6825695fb560c200867321e24b342108287224e4412543c3cb037529fe204873314fe051c8194a7f8e1e1b0439b86c90d961ccc36689fb0812572c7b8808f080e43c486995cd14fe032c7ee4a7fa1a6011405487af104a487cac1867307960d9caec82b8881327ec36686c90d82102453f8afd1602178c5674a7f8e6e1ccc36586cd0812043481989fb0d921b045438eef026a29d453f85e315052a1e869810d2ba640ca204c73313f61cdc86986cd0d961b24360870f0a3a10248558a87206612548788f71008e573405487ab10622a747778049153f53840874a9d808e4e12543d0d300860b54543826921a60da441287af2ba12a1e86982d5150e06e45c18c190bc6305a543ca87153e178c54e44098a2e1ccc4fd87370d9a1b2c364870f081243c4aee95d720655776027810f00560832aebc2091ee2099c02080a90f5a1f843d7882521a6039c0be83cb06ce0ce4953801f009605cc77795d5830e04d40dd55d385aa56bc85555cd84ce09d410490aa93f71b0436486cb0e661b34ae68f7113f63bbc20090f1006a029c3d5879f2ba527ee36587330d9a1cdcae686c10d92575c4fd903300924d7408749fb8d96573436095d513f5576e220955c93f71b2c39986cd0e6e573436086c92bae27ac4fd80e91405575e38795d71dde024420390f11ee2010405387af104a487c11990d301963f7413783cb06ce0ad4aecc339050e0a44933911aabaf1004878803b2ba61e743d495d0aba7574caeb81352065575e08695d58a3a1342ae6c7330d961b24ae695d5080243c2aeac12f1dde574c3ce87a900765742ae9c233084a0222ae8c0a71ee1573e13a80a8ab9b024cae5c56d089957260bd810cab4b1464365873aab2f151ca7bc3c10eb104160828f9b0b123e8a082c58f0b163ef207cc10501f200c2993c06d086a087cad24bed80a6101a5d0d32729ee397a5ced5971742173c5ce4beb80b253f40424be997d62fa42ed8bec835f0b2416781aeab57034c01e95ab02ad1276297849cab8f4494336411b823e046c01855c58076020aae1c04101515706330841a852f0a5c14d8310ab7f08fc5dc55bd84e64202924c435249156ee41683f8ab733ef48749055118744d489c8445118556de16a823f03d9500ea0191330f6a00149d855b589264552a0cc041283156ce0928030ab630b340eb931aab5f0744025820cab5b16d420e489d87c62272ad5c7d30f5a02a2ad4c6e30dc219c2840c26f04d64202ad3c2691e6d56960488030ab470ef41dc9252aa571bc4a95872510d222daad0c489263556163cb8690ab075614ac1559f848a08fc75a559d84e609b41388f2cab371e5c4585599903222aaacbc5e90ba6319aacac5d10bce17ac5e151ff808247fc1fc55938872564637186e10cd1563e02c8084ab1b0084131558b80ee) (q (ReplayFast.packedGroup 6 0xd141ed898312fe25e42ea81b5130e12f447654438e8e19cc8779565052205ccb12802d288559de24584c8a3eb01248fa56758ab61132b39c2bd2ce345f4055566fa6f252ac767566d845a0a8ab35c6c30dd958b69bc8ecf088a10f4b16488b8cae222c29a5373a6e614dab34c7bd10e1599e9bc93fd1d9d59961c283daacc702dca7382b8ac5b3ef4b1690daacc352ac86d565f831202dc3da87a90f9e029c0028150acbb012c16e8249040d596e85a826f1ea1596613492ccac9f00fca05564584ce496aaa2c4ed2a894de69bc8f510ce60914b2290b504de0f2c15e56458ce63d449bc964521165964b275645acb60a1c0e8827d2c8a097ab2dd379048a19cc15d965987a643c2b2bc7370d615956066844cac83139cb20523d89da05e491e565380fe06eab28c31125ca0d0412e564f847a09ac15e564d84de0f2c976564b82ea551ab24c1b30101591e2ad95d880b7016c04056458c1e1a2ab21c07500614de67a8803526f21feab20c5690aa958fe9a382912c715866b0c9252ac7b0d1485a563b889230da93fc3ed24fd58e6a7382b6ac6f04d4b1ac3cb0389583e1e6960eac6717dc329562d819658b2b18c267233d58be3078670ac5b01d4a96841b0cc21a2ab12d625016912562538494ac5701bc04c5629886e00c2abdc3ed2af5589e030818d016553f60a3809c810753f4041529d803a4a72b12c7bb111e1952b11c0270b4e106ab10c0392839587e2de85c30d4a4a1c952830509e64b5ab0ec06f0835586e2ba85bca6e721c43de80b2810f4dcc0435619a36e19c2b0bc4db03120552b0ac0690189521602f8423290a4552b09c2912c2345fc055560f8e360d9a058c18903821f743ed87cf227202dc05884290016054ab06c2e3040d582e13e919eac13091c0e78206ac0f14248b880aaac0b0a0c30495f2ac0716742cb86b0ac031c842fc922697d7064c5f555ff80ea16d420d55fd868a0982aaec4412ab957ee13f92c6a7cf019489c883927ce02d2afcc4db02a557de2af84d5264153e60c394f8aafb01041fc54b189aa211c89c855f285a064c02b94b0aabb20e489c80652aba02cc24d957cabeb15b422555f383a20d14131539388721894293451380be104a09dc13b0a264e4c2018e94abe315a42265393827615b49c955ef84e602a29c9cf19089600d405387af242e144c339813b1b0a3624243932308023fec2c08d8720624c2631685950b364c6c2904d87885609e430e4513a02a04ec2b68d87203e11342898e952956032c81684451f094b4638195228a2700ec03d813b0ada112c33984250a26091481a83d326120074013805700ea02147c2879d0f461114417921f205a4e1415e84e725a23fec133852123c25502984c3d307da462c20d902d0ac22e6460e8225065a0942289c13b0ada112c339847d0912109401d846907f220dc3d883ed027636146c482452726015c20d85af112e21dc78c90310b0202a49f985129b0f04ec2b69015089a11047c280cb1d2a00ec9848f18827704ec80f84411f0a361c0658e951e32579e01a9308aa6720d490b861a9b0f04ec80f843d205a052e2b5844c827736146c495e7205a11147c280750276032c951841b0832229c062822d0252012c14383bd06223c647fd902d088a3e14065844f0ce6052c04e8233230504ee78c813b1d2a00d4af584692bce40b49c6902682773a54af3902d088a3e1403a90270852106c20c849b1e3247bc2af87af0f4e1eac3d6921f108e1e7c41887e122de141c28486b92bde4054235870f006a11147c284291b06361c8bc8425048a40c4a0c8089247e16042c2813b02660174af8818703660324a99828704ce0aec339863cabe314e40e083a30de20842af7c4290abe47bc3d6916f0a12141c3f087ab0f3e1e9c42387af0fda00d42228f851b06361c200930f0b02014c7fd826b047a44bc0f6800d0392020409d8133230a03240c3853903820e8c8a39528abdb1424af5d38910cd579e1f684a72316105c00e80792bce16fcaf4c6ab0d2e15d42028498abcf0fb48c58077094e15aca5592d109920cdc0a655e581c6119aaf1d575015157868fd80a6abb355d405555d58232210a23dc5030d7211eaa1dc02b01be50c6ad181b0a56f01dca184b01821a036c363832b2876042a12bc30b04a103fe2b686cb0d821cdc36487330d9a095c07f83d316021344263812104ce039c95b8c17041256f47a252b78ada1b2c36086c90e661b3412b80ff07a62c0426884c70242099c073826f04d23cdc1048c1781260ccc0a64bd991861e9a580c0ff0e1e1b0439b86c90d961ccc36682570ada100460b804501ce0f6c5808bd914fe145c0be95d50d0e4adaaeac4d1025e1fec3ff87a910421f840548f4506ce15840dd83391ed2061c96881731eb6007c21095d1012639a295bc2bd256e08cc2b686cb04ae1cdc36487330d9a03fc2008c1701ce0f6c5808bd914fe0a14ae8851702fa56bc00f802324ba033421d82590ac205cc0d0911497b32f641fa8bdca56f18fc39992698ada44b6345844a982f03fc12b86cd0e661b2439b870f216a0f347a8803d04de02a43d787ad243e20943f0836706d20ce416a908b0d0e0ae415e828704660824ae8801d0096499c76790ef05223ef4aea80c8960330bc1fa8c26892b139c2a840ff8ada095c36687330d961b2439b86c11602) (ReplayFast.packedGroup 6 0x572c86456cb9e92144476380691bce37a495180cb2c2a4984024921b20155b2620f9418a7fb032c9fe54a580ca52928c1c2912305050e0a1809aad8f16c443b56c588064322b61c51108063b1ab5fd30b01115a8607b8030ad330164a1645118a225afc869535789aa1422288d357217210947a4851127ee420a288c6090a2237a46f3930384fe57ec31b86390d92165c38093030e7d1446288935721723d2401d86732d32109412293f7290a420c86193832302099c30481d104c646841db96c32d423ed2b61c3ed07c601d421d870b25ae13b40b490c900624ef4027900aad3319cc28893572172434c2fc969924895b063cc88ab0e495a661398f488a233d249ab90b921aa1444344944d21a54e1621d928387de4a0a288d0d52d7e434c2259699270a20dc28853859e921ec48f745118c064d5c85c8f4900760fec9c28581210618dc31a8267015209143d5879f22aa021404490c300ae04d41f684192872402ca9b84a7094a12e428884f92b06036c0f756bfa6ae42e47a4944da89a5522b5ec4252d794ac621292b08a27173428956bd848a532c8bc5699a6ae5a62b5cd3e70f355a4e259844aa6df020400681e6a6af4dbc86986832d264d5cb5c958121854d5e7a4936f21a609cc86793571f6a01647a480352d7702a4a5fc7a7227250b29abd0cf2d72430c9b790d31e9200d403a82732bde1eb43f094bf2302420c143805301924c8c9ab81872192402c2af9144ad734dbc86996b51e9152461f5843b254a5242b49cf4926de434c01a94bf21064bec2c0844f0ce60914b4995ef23025ad497687af0f4e1eac14390c3242e44e43cf952d0c3a3ed421580592c924622b5bc4b3082d295e2d88a56ad6b00d497b930b2bdd52fe9b790d3048252fab59c3e509aa10f43f8466f8cd619bc1e0860d225520562118814ad631604200536f9e924dbc805941d80a24d5a9b7d21b26de430c3d5879f27ae420c01a941cad4f1354285537789a655da9b7d6a726de4ddc1f586090c6e18e42cd96afaa6e1cfa9bbd36f2d4e0fac6f48de70d12588c30482630876097c1db870b25ae13d4a45937708015aae304825ea6df0fac13396ab0ce61a24317862721aa588c202801d1e9210ec8c08287052209947da80c92ace4dbab56c44529615aae1f596a727ae182421d84d321923d24227844b0ab6420c11e826700f6033403a95d9083211a4127930f097601448058185026a29d2b53c48708025a9c6f48de70b365aa62ca93f326364f6ab53c3eb09d245a2b52c04d261d5a8e0b3936ea6e7064c222855f09aa4dcab50c05923de1e9c89c942d219e5a7e057969d80f65a6e066814aad33109485c5697888a02caa65d4cb106d518e26a9462aa27108c8fc54bf8b1609e401f80a90f5e485ca5f914921a952fea898279007e02a43d7921f03b21854142860f038e097c14394bea09b00fc948804d261e1604b49940b0f5e1eb490b916f22924354826848721914136026930f08d24e348679291009a4c3c36783eb1bd2379c0a5847f2956032ca1f90c31f6a5094826569588d24e3486783eb1bd2379c2cc947f27215a4e139826b21a64f5c8415691aa9247bc05590b91d8e09cc135929121a6167c8414ba19e925a44a1687b50f523d24aa490b908064c8c8fe90831742502ab48c56d000201640328ec721860fb4b48900b0916051c2688895021a05dc0538bd920995a460c9844524361e9c89c88c3016e413414884ed24ba4352b47c06925464984b0a48bb87521bdc19d88bb0e955a3606d816aa67f0fb403c933ead1712a42a946678cce10eab44c6f50e495a1e35e82d8abab14bcaea568586c6078416b42ed89160bb2b41c48b0a415a0689880aaacff20648d2567d8d760b62b3dc6cd05d559e61df87588e9b1d8c378874ca6d34da48f748b38de20e8c4028797116622c43a6855f0e4958962239624aa2f0104a8b91f7297959be1df951caccf136c0a991fb0155513e01a8059289e0212b30c581283158b62ef9418885310a40a955b980c2018c3f2556586560bb2ab1c32b0d8e0baa9f3c44127cd510e41187ac885310a405953798f3e0202975c7390c7149861de956294274ec415c434fa6f23b3c1a78fbd0196599c345434f815e43c41e9926121d2064c2b0834f038256e43ed434fa4c243a47a890f10ac20f4c1a792eb216a0f6c509826f089228ca975c34f24c243a40c990f10ac258b41e9834525d602dc3dc87e103814bae143829104c2183c8774a13a1e20f4c85a83db04de2f6a1a7d26121d2064c7a890f10ac20f4c33982672ad60a1c14890ef25d60f6c9338a13069a1124587834f16b94bae13390f107a619cc13e908b007e08fc97553b1a7621fea509d0f107a60f6c9338a1302ba27fa930c68b2886415487883d326f23b3c6fc8dfb0c1e3d44930826704d609bc84590b503a259748cf8297050e198c058855b0ac6438c27384a90aa1498693095652cde436c03293ab016558f60028152aacb4de476784412cc1510e93090f107a64de476786731ea21a2c307941507da00a4011802f21b6110403280b30f761ee490f87e128860af4119809b025e06eaa21c26704de58f41315261acde436c032844103124154279818724c2052c22485550cc6510a930c14b2cde436c032844103124154279818721e20f4c22485550aa6510ca0a92610cbe)))) (q (q (ReplayFast.packedGroup 6 0x104b618dd69acf359ca97c04f05c6574aa92c4a50d6153be011802f040d054616382c302a1536616e8208a877036c0b942eb8da20baaa04c6950d4a16a21cdc6e502520c420aec39302ba0e6a9f5c6370b521b2431c53338c12098c08993eaa5c7110c999413f827e4b8a459c7611165501e13d9600a77b010cadb53b5888a53629bfc43926fd4d7e022935e97d711145f5532ba87606aa994c06f2a85497e2709406a45f09e4a7750b9814248ba44cc6e3113137f601b90b89b6f1adcb424b9dab2a2e720a2c049028933b6192952e99a3011c9da42c587c64ef20e6c2c5039911661f38458998701149954ba185022e823a6c04b2c110e8e1d1874c996f1104ab64ca784fa57ca650c3772a49128e27784a288bf4ca41fd41138c1257ea070c6112811006e0898cb700820f8c15f86090502006c07087390c7618e42c08da308be33441f6868903d245a492f84e909d63284b018cc288bf0f8c0328ced0d1207a2070c3e301460b1c1628dfd19ad006e08982810c1202bc15f80e10e7218e431d8ca70d12006c02591a12bf622b42ce8597068e0d04151830d2c12580c98d837508be149a00dc0e102260a0430487390c76160400d8da32a965a3a653c0e10c12044c14087390c76160400d8da31b6e5814aa58d9880370384304811305021ce431d858100820f8c05182c7058a019400d478f883e0fea070c1130502182465b80af057e329c3c78e0b00de58346dd804b23420744afd88ad2cba0d04070966d2c39038630495fb068e07448d08281052e049407095ad2c061ac4172820eac1b163c6d1c0411b451e3e65b804107c6028c16382c500ca11043c6878f0f4e0a1ca05960cad9729bc52a877514e133461f180a3058e0b146688dfd80b210946fe5331a6620822089c1132d8b0104b61c26f01521ebc4128da6ad2b13b457e5691883e47e23c7c0a3058e0b143c787b701695a3e6c98db72c2b13b466f560da34236ea089ccb71bae552c6ca84ed2c1a01041f180a3058e0b14032841f0f1e4fdc3db81131b61583666f8dd2a85705dca15554f823a06c2aa5c2c7058606240a8d54923f60542aa3c7d30f5a5522a7dc3d30571526e11693f987620a8a955c32507b9462e3048fb58e7218ea70ec6790ca5368ea05826b0f5e1fb49554d7b8d12547a6b8c4d50a6d337e1f69168996f337c0f4844707c6028ca4d8cb699db028c16382c5231532de6c18d7b1b4635c465b83e3014655243d787a719da1fb402b80652352384c11993f91c3a09ac7da4d7b9ae232dc6c183e3014652acaa487af19da20940328d9909e6369cb258dd29ae3434c65b8cdf03d201041f180a3058e0b14a7d8d7b295635c4032918aa9f7337c0f4844707c6028ca4dc4d52a92157c0c987a72272211c3f89401816e191c29d5327868a552c0b5525f81460b1c162925e996f337c0f4804107c6028c16382c5196e497e02c878f0f6e4d1a65bccb719a2019402083e301460b1c162878f0f6e337c8ae81e8a4af1574aaf4cb787da337cb118cb7015e474e066844e996f434c65b8d831976036c66f81e900820f8c05182c7058a19cc14892351986013c018805723171e3c3db915c9e9309e49554e338292553a70ece1d1b6d337eaa487af104a369c66f4e1da9565ab46e04da784de3d2266fd5490f4e028c1f18ced00b2019402b8da719a20fb48c596ad19bd369eaa487a701460f8c676806500ae360c8698e1d028e012404d80971b4e01246cc8dd301b605d40a2810905c6551c993824c9b4f012404d83ed2c3a52ac2dd96ad0092368c6ec80db02ea05146d34e1d9ae252acb568d7a9bfb1e343cd925e9b4f50041264d83aa9247ec68ec2c705864e3a676c2c7058a0104a7d95489953474c334401b883e006a0f4cd1d058e0b0c0f48dfd2a921e9c89a8ca91b4e06240a84ca983d237f41f18d1d0082028c16382c52a921e9c3c6805700ca387402c8ced07da1eac3e08ca91c66434c6c1804924ad32a620c961d07da32a416382bf058213b421d857b2c1a05dc6c180f101d611a4097856d09a2129429086c12935583627682c7058251c46c180f108d24712a38c04907da495e06d9623006137262ba911c83d307a467692571a3907a668e82c7058a0b0401a941d1b06486c3d787ab0fda1f04078846908024c3c2c080531b9209040f450d380820b1c160921b08e2434aa37c04f2c19503e020940f24354aae16282c1007e07aa92bc04d261e0b1c1608469091e360c90d803d21a74aac3d550cf87c6228a864c471297942e616382c1210704d4075504d82ee495a7dac2c5058200fc0f14f4985860b041e583649d8f09b4a384de989ce51ba6f3c4ed02f2149a5d0c60906820982288c5111d8e2e8485c96c51e922e8485c85111d8e3ed4948804d261e0fac6f48de72d221eb48b796952106413486994c322d1402e065968e9f6b14447638ba121723ed49be900a9f6b3d247da90c9219e14447638ba121724986026930f08d243562af90c389aa55da7dacba12d8642e25d0cf490082029c7a492611f6a01043d387ab227220e44188ba12186107c220806522820fecab691f9050e16242d790d521a61a24301866a97431e9c9308fb50a223b1ca5590cf088a52c45d090c8a4c33d2402085111d8e37a46f380cb00d24a8cb0a926100960124841900b0b1e5b2c3d588312656) (q (ReplayFast.packedGroup 6 0x4b2e132928725955db68929294aed75cfc9d156bf847a5afcb2743a38b9a0e8c3285769888656dabb3c2d106c94d5e2af9356aecb1604a97576382f614a2bb0c2d10411138e26d84e2aebf01043c7c5890f1d5d762fc827322f55d6e2fc917aaeb31404271575786e604228a5c421229549d6027927495cb10f45725755848a5212ba9c4e5224d5786af09448aea3220c3d8964eae9f1584596574d87e2074c01841c38ac20f4c0e1574b8592043aa7dc3450509180634294fa89bf180426f87f0ae9308b42e1574789da05ca8bfd17f2bdd5b460a396d0ae8b051c24584d0ae8709ac84a574185960b34929535f89b64d7ab9fc44315c95cf64188a9c826304c440b55b5807645e412295b485d31244174810eae7717e44085739a4561882b9bc49b030e35c2b9ac4db2e6711c4283573185c20432b97c6e50dc2155ab96c2710e421882b95c2711e8d5ca692587050ea95c9e892926690131b7c26747f78fee2022b92c5f928c55c8e3878528ae43062c0dd52a183164a84a4b571f8672055ab8ec5f9087e1fc28a6c46f08d64532454c1871151526601d8135275a11c4a4c571b8fc21ffab8cc3b50eb15c4e2409712ada3122cb685561aac220cab8bc18b09c214eab8ac0e10d615c4e06e84a2abe7061c0d995f2ae230e34086570f83720af2b86c1d30afd57ceaf99126ae1716bc20d5709850e099c15c5707830e0552b82c33906cd5bfeb7f8ea4908b11544228c18ae0717e430f5701841a00ac08856ffa92e3b9ab7ec1110056083aaeec2e12bb95bee0998794adf3015cb4842dd83a209f416e820eadef06f406794d0adeb1b84371962f853a58bab76c5f90cf25bb291dc43f2475495601580cf24a95bce05284e127ba56da91dc5b124755bc61c5820ca477162433c85f907f6117c43b8835054a48eab77c0df00615bb6023859304da117ab75c2c9059a0832b74c0052bf15b9e2c48620a75f011c9d756e5860a06b2b71c249048e0c42b70c17502e12dfe15782a716fd5b7e08e8310adbb09c496656d983a25b62b6dc03101b24b92b6cc27d28dd5b5e0c59296adab05ec29156d384fa496a9a0c2b9030e4d02a97c27d2a5d5b4617195c8ad9f0a8489356cd8ce60af2b62c2d506c94bbe13892eea5e706849798172a4ab49540ac56c389b6141aad0c68507a656849b0568f90ca485c9b04827904e220a9adc33926b54dbe3cf936ead0b5684310560d8542069c06454cf87c6533ab04c3d30ac20702b00c0db02ea042aae9c1d12ba54d2e26a855f08e24d2aafdc0470b263b1c3f781e6aba70d1413e825cab6f062c2708536a72b02942709395292d5686ac482bca45b57dc390922cab1348343fd554b8e92310aa64c0db02ea5622a36c47127192b960528ae4a87713cca1d5451868a0e5aa21c59304da18729c9c3b307a948461e982bca317157cafb885f252d434e329884910f1375e6e985230e6e4c6a6e9c5252b4214a26e0c4ed28a136c61e781c09b4f01a402592289b470614a1d81809b3f01046c18d95a2e202a26c9c0712991360e26d85089ad710e431c441d8dc61b9403a841c9ad318f49c9863a9aa7136c26a8ea2994701c40d284a901b205040964ae78dc61072572c4e10fe1144e3d5879f0f4e20e421e851322950b1e270818b02a90afe16782cb02e1054630486348037054400d8267008202a43d7882504fe583465141518502006e00d82bf058e0b0402096c51a7a2b946a5873915ce34cc0a880a703161e9c3d58d53226a1f042b484e71b3e03c4292817b1a552b9e00d82bf2d8a34f45728d4b0e7235a4aa54ae580360afcb628d3d0582360c8698d331a5605d46b58ae715ca0b8c69b8da30b02552a6b5c26b2c0a34da664c4ed2c953296054944306c927f60e89380914f0104a3642bf808227f44538cc90b02368c05394190f5e2094651859d0b2e369c15f8ca50c124c6c20f843b07da374a664c8a713fa010405387af104a369c02080a70f4e44d416382bf05863294304863b0e5a1ccc941843b09a613b40ab8d94914f27f40208dd721a6029c3d788251b261604a0c8da31946369c15f8d6b009e109420f8cc9114e374a6c9c041014e1eb48b787e10f5e213c4128da70c1218dc31d86730e1e14442b183d324f214243c381c11bb2134c3a381871acf15ac2aa4ca39b4e36c24fec0411ace16044fe87391b4635a46c9859d0b2e029c3d387ab226a20c41fe84691b3e1ce415f8ca32636470a6cfc469058e0b0c0ab84d32385364e0208d9302a2029c0c587ab1b8220c42b484e724220ff26b4c5811b461ce402084ed1bce11a41fe88370f62581490d964b1ad1366639c81791aef15b429249fd9ace160415f8da313fa5064212841f1aee360c6c98cbb1b3e36626bbc2bf1b76335c6cf8e0a93fb359c2c08da32b6e58148698d670b02368c1618d6902ea18241a295fd264e02f44fe4d67a3165834ae98d771b06434c6b38d92aba75834aa487ad22de574cadb4d9f8096229e06588a69aef010405387ab0f8236ec6cf8151030e4a8c66b8dfd2a5e35daae9d6052ba557ce14382baaba7434c6b481750116370426a855f0a121c3caa555ad81b605d4ad655b7ac0a36eaad6c04f05c60442573c2c305822b941bb8ae6ab2b13dc9e5538184c64e0412f556d841e328431d53278c124c9aaa5c6090c75550e21c863a9baf) (ReplayFast.packedGroup 6 0x121c99184010a4215dc316946881c7376c6ef84ed01c61d140b840e387da13b421d802501c6106c2bd856d29391d1606f83ed09da10ecc468745083615ec2b6852308b652723a2c02500ea1d12c46c0df150e10640128745af561d1206fc07701be10640948744911316242fc83e3241a20bc40988892f195d0e1399742a6bb007c9ae52c784fa4b1ac45cf710cf23dcac44c4712aea4cea8b9d1732675621e341868721e162163a38534b10719d42d885f9087e194ac40c38506de098ab78d6f1041561fe331987d877e1d522d5c6c9239216aac3dc26b04e64272c3cc3b704c561de5fe919530eb2ff4c3a4c9db0ee46545fe8c9cb0ef1d943b6875f188961d63bc8c9e97fb1dfc3b48bfc993b1d943ae8c4097fb1dd464e4bfb8eba1d9c61b4be197c22fec3b18bfcb0e73d2c0328efaa8d70104a3580a8a71701049c583fcb0e361bc1a7858b1e5d61be2c4858f1e6d58e6b1c80b4b0db0194a40586b80f26002c34c48b0ada619e27681770a451996332822d3001619606595caa7134e34a40886700024e221a4c4f70691618e0c49578a7530fac00e93a882df368c0b7586189e62bf2c2fc04107c6028426d985eadab15a4b6a585f8fe24e1ac2ed4a9269a616e00e807927321012c2cc60930af18442d258558bf219e49775853834215529a7c27301561ebc3d6921722de4d3c21892d8ab8357042275851a5224d4cb52584f8d121142c26c56b08a1612e1ed8a328afb08a42be85c0b0930624a5d56db83a25b6a16dc31901d20b6ac23c26f04d641e2c22c59f2521610ec219845186a1db464258458ed61e0c62358438efe1df43b28c38b083013c171820e823f047408f80c2b07f1d74529583d94be298ac1dc6050afd60e620f94a4b06f1c5c9135835818a0ef406146f78dee0cea596c56316590496231812501c95a5e02c9696b06701d420d58318f9e054a928d2510191393e14382911c9d60be304979eae830a1cba0582d826a27b2c15c287246960a616682cb27bd393e16682cb24a6393ac13c283072560960af8180b047099caac58218502556616682cb2ab1607e31985aab03b0f2c4a0581b86020bfc16682cb04ba098c30782a2b03329e40da8b0eafcb539cb6e5747a2765522939c2cb059e5d1a6d2c2cb059e36949398e40a9bf010cbf242bf85fe0c0c16582cf02d6537c15f54e3a9c61e9a6cbc2cb059e061c0c481931b2e49cc6f95817850e494ac0ac70f0a114d4616682cf07da4d42c09c48b2e954bce27992f2b02301a4bf64b0596320d6c582574b8092051cba556898d765a22c07c0d326cd6036b519126b01713547655809808202a43d792172eb5601e3ed81bcadc344d4b9f801728910d2606d83492dc160163879226b00711a4ad6578784f65e1ac00c57b0b7d119e2528466a90705ec293445f88be5d6c000948310f15ffe06d8180a50b139c24597131bd21ccc942446781c6119a425c7192f0e1e1c425887ea8d751ac3d557fd81c6128abefc70f0a19544e02f9512879f062ca4b84e12fbd09de16a82770e320f3abfdc60927b549ae1a2926b04b95fe60c591b8afef1084a7957f581b65b82964c4db25b1205602f843f102947e601c82412909209e38c92c8810f108c02f8241010e47e21e7c3cf104e1882bf9c34503095fc6390850cafdf4fcc7da47ef8fde1872adbd5b7292d5fb61f5804d2451573e01f95ceab6f56dcbf5c7d710e1430e23490c2afd3013480557e7927a077c4a257e585aa07aabf1c03f007a3fc2444c50107ed221e4438889105e20f41fd97e1800247e29f5c3f1086e4faabefc7cf10d614eabeec44327295b1e2c796c6afb710c429d546b90620ff2a14c17b285104fe09f946aafb305fc4fc57d7a35a0e4ab2bc11d03591cc63989656afab163c8fb56fd85c65bf2be9cb9d18d631942eb8b9eadfb013cb7e57d180de46a2a0bc059282d5ee627997b92952068c95b57cfa9be05c2be6c38b021d5f2ebc595f98f4e5522233c47d08cd23060c488c12bf15bf61fd83f90b0211a4b7e57c989164712be3c58f21394e3e19c938eaf8b1d245075539aa7208ac18857c3868a05cabe0c4d90a115efe037809b0dda1342bded32f27015e2e2b4978a9b2b01046ca97bb8e3649e2bdcc56b23d15ede0ea8264af6b1c6c2864083888a020abd9c1892bf15ec6279964aaf5f18240868ca104c600acbd7555f888e13840cb955eaf5f00840854d698e7235a2bd6c3b50cd95eae1dc81b0ae970b3cba5519382ea464abd4c1a1018555160bc9544af4f062405657a58ada1142947c04f2dd6009c038928e879f1c641e78368af4704740a64a5f8e8e4b6c3b4876f14bd5e86212841f1db95e7e16582cd04c9117e2fc85890cea117abc3c7192f0d47de99d91f719855e0ebc18620af3b36a46d58310af3711143f85799912a0832a76d4ed0c415e5e0138021012d10ce2199795a2de142abc9c6a70e755e46364873aaf1f0ddc131578d8bf219d430d408380b2020abc5c4e72ab95e2638c9226af0f19dcb8157858d3e168abc1c04129d95e06aca8172aeff1ea4aa4577d82921244268577b8a42479e24491e6aef3062cb0452d98e2e4b62b7bd44903165bda327c6d90db6193abbbc4ed02f21492bbace9508e23b8abb9c04920155dc620e807507da0124914900aa9930b8ca6456838ada5a0abb7c41d1c21))) (q (ReplayFast.packedGroup 6 0x27f630489fca93b00ac0b954938542032219ec6f50e46566419e472b864e59ea393c7270d1a1caa176c32b05d94696164832706210e9e1d391a4a8bf0d3496551958ed21db45e44bfd993a46545fe8c42a7fb0be4185941d02994faeace88a2a64f0134037809aa1a3091411f8eaa993b1d1c64e4bfb8ed22fea863c35b2d11117e20f845ea17f0fac9f550b58dd65df2572c3e515c90ba602782e8a1030a049935007866247aa7d8c0db29250b6e35f82da8def0ea437b4f45b0225fa2761c0412fc5222e221888a9bc7007ca2f49eb88725272451d3fd21a23ec47a289eb0ada572cafa80cb0ce63b0cb9e82452eaa42fcc1985af114642d4a0e932308ce05f4127828521022b2a451c3e32a9210943d787ab11461e4c3cf84690be6022437395d69bc31c0c21d49eba18e3ec47a289eb01963b0c8f787a7108e5cf49fe90d11f625d5485f957b150e038c24d844309aa157c29a87490a2127ae7a290c71f62378c6f096b91d8647bc3d687e113d6507485a8fb10a220f6c1e98563038229140c38421298127ae7a28de11bc63ec4b5c8ec3200e061409a89eb023e0534199971d848a27dab5cd773201606140258285210227e29fecfb12d724ff476156b99f625ae42b6971d0a220f6c211842507a642fc85a8a87283a12ec8038135030a29e2b5cc2452e7a3ec4b5c90bf2af660cc07185bb306e42d4212851107b60f4c2b08c1cb06f01eca0e90070a220f6c09a83d30ac22e248c68aa0ae7b00ec01b90b5283a401ab8ec51107b64ce2b5cc24522aa1e743d491ef1e89412621282c49f633ec47a2904901c6064cb5c87ad0fc25824288523f884a48fa824c14b0ad63d147d89581217e5ae43d391393092447c82490d109e65574862841f21695ae6aa490b5283a486c8034beb848a2faab3bc56d2ced591e11e80352c9e44bc3d5800d26f1590e38586b0aa2b473caa440878072021aa58d4b126e61e9ca8a54c1915e42fa9e1c445014644e43f8800f28594ce61e98687256543362fc84431c39432e1f2971ca18b0fac92e41a383460d2ca1d50bd8f4e1eac41c8831196e171c1fd50b3ae7a1eaa83fc5f9298245227a1c6ab0b49038e0718f42a00b09b40f34faf8cd232a49784ec188425ae26edc4b3150d038e6ed8ec101c6431412290cd2166109416293f7200a41fc027941b21964ce4133860903a2044c9e190bd07da10ec3859381289e036cb218faea7873b0401a93c322a94ce66ed8ec10a221a1c8ecc3d325d943366ed8ec1006a433486582730d0657bc3d7921723b24bec2c098370c41476686580e3218a41fc2c593610a2143369eb90cd0d0e1442866cddb1d8241fc13592ed1bbf0f4c2884ddb9bbe376cb2391d9219a19f499c90cb04e655fc2fc8879244e44e4000804122ba42ccbf48faea673618c85991d9219a19f4b2380e3218a377c6ed95490f5e1e9c3d587ad111e44e4418916f311e41fc025900b1f5e0a44223911f217a58742d785110ca6158c99c588f81c6431433e826b047e163c668961323ee42f47d797712009618e8ec90cd0cfa377c6ed97e9308a3ebcc47907ea3b3038c86296470a220f6c9a783d30d0e432c30186891882261458a9537087606140c0816126ea1cfc024814723b155fe2fc957eac8f618c859804d261e11a46ef8ddb2fd23ebc948858107d6038c86298372196611483f826b047e593c89787a7001a44e48ae90cd0d12497422584d32c8d624633e988f852248d2c31d86307c6038c86285110e2e432caa4856311461eb420f916f0c1242f4283945587da5152c31c04101c6431405387af243e11c48028503306e432cc47841f217a5f44c31823304d614441e9907f0d0e4e0c15d588f8a221a1c1e983db25663072c31d7d104665734288583781c6431438b8510a95b4bec8fed30f0b324e42823c47f261d19de13c86770bf260da6eed2210c1e0a7401380290876031cb5192529bb3014498744e3888e52b2071cf4309c6572c06680e3208e623c8fe90b30082138c7d79425217a57d433995490f4e44d489c87af0f26122c2b6961d2fa2577c2d7823323c21b9c29085ef09a61624c3190cb088e1a2486644e3b11e138c8fe90b289c7572c0658ec101c6411caa487ab0f3e1e9c89a804107c6623c0738dd91bba109498682452832228c042858d0b0a002c271856d02a606d40d983db1839623e071904731223ebc0c481ab200a3d0c0be88ff13ea623c85984030199623e2b680e3208e0624aa4889f0f5e134c90b85252bea623c21d58919e86038c802817d243615b4071904701a61eac3e0989508d26242c4ac03d01da04d422680cb1d8162463d79217312242cc3d5879f0f4e44d42b680e3208e148c2699365030e4a8c76081352619624e3309184b12315b424393232bea100429486730c5a160438790cb2b7a18823a2d40d2a91038e07190b308cf15b427684870a42100436493232bea4f6c316985681c715b407190bd0e8a619c7a190052bea113490d87ab08ce20c486686892ebe432a3a2c48b200a011423480e3217a107c1fc88370f62486c7a14467afee486c76087a7019644e488f8fae81c713b46ef8ddb07da10ec07181771e86401401e95f50ada119c3a290b32a921ebc3d592171062623c290846909120ff49f985892195623e33985f70e1e1894865988d8b12186a3a2c56d2bea) (q (ReplayFast.packedGroup 6 0x1c92b75c10b021e0b8c0c04c978c7e19ec3a491df18de325c2ea85d919361bb45e656398e1e57b2ac4d6ad0f4d55ae2fc84471099542e4178cd0a9e31d241e754e7993a61dc6244d058d360bd48f542cf859e099caac8d05059e099c18082f5059a0b2c139826b29ce370a682c2cf04ce0c0417a82cd059653c4a858d0529cf606c13194e7086e369c128550bb0460b3aa78c2cf04ce556468c826d059d539e356869b059a0b24103820900a6168a8cbd5130b62108ca854da5850e0992167c2f51b4a1a6c8f582cf243a0c0416581132ab209343178bba9bab0f4c8cb4db3806a5d526d2c2cf0d1534fe2af8d709a73493c665d1312291303614884472c712ede3ae8761181921ee0328441052258e23c8c8e90b4b1da447242cf999660a4339830105ea1694119824d059e08cc16682cb24a60a1cb0842cf859a0b2c1678d2519f60f4c15e87f924a622b489c82872282342a2d2c67330521a246658d39059a0b242d2804b040e08342c08791059a0b2c1679253115a09f4143887b1c4a1444bf2914090f721ec6ea914129ce18023c8c2cd0596358c929827d050e21ec69f45a58ce660a43448ccb1a720bd434d91eb0d5a16949488da51a0a1e445db86590cc25e7a6d2c6730d12332c34d86ad0b4a4a4417a82ff07ba369416682cb302e48d26d2c69b0d5a16946929871047e0f4c5c547918f2236ca69ccd191ab2394472783d32ad6061c0c481931b49332e34498290ce6332c68c98571ab2393c8c04ccb85ea0c041288d3929e232b467a9741246a21ec6628ccb04fa62daa78c2cd059653c4c5e8cfaa9e3016416682cb048a605cb1c82b7085653c43fd4dd1ab120ada69ccd391ba216042c58589198a62ec6664dd180b20b3416582451ba210acb914d398b02162c2c48d39317635126e8c5810592162c2c498bf04125bacc5d80331a0e3814bc4827d1ba162fe16682cb1a0a62f6c0b9180b177014cb7558b99456289c2e48a24b16f60a4c0d587b8baa273ac2bc68919cd5c8ec0b963890f71c641e6887b0c4147763d7946b242e11a4b91862087570eac08a880e973b166c8ee4b278a924bc256fcb9d15be2c9c2f58b40973b2e7456a85e715b92e762f685e916492d0e1f783eb0a4a1262194c329166e2e7459a432996862d1c3bb8b4081ef0ca41ed80f706fe61ea5a1c77d1685030606083dca35b188cc2b40f7865203dc0a391acb16b0c141ee587b86d65f4c93e58158eba28bac08c75f16915f4e1d883dcaf9f4c3c2d4562980ca5a42a06c70522c1322e0258c8a8f7f44e43df4223a1c6162c84341039ec63d342c98f3281ef503444a83db06fe0e041b583292c52040c07b82e31056024c1115629912a50341ed83812c51448601e9120ac53305c415540d87b60e0444a8a01140e178450540c187660ec406042238496088ca065521b0f63d8c1368f32a7975fd41a493caa81b0754b1482629917091c64553e18ee6282a97cc4370c75448690d940d01e5243e4878030992b242401840c180d20302649ca0d141e1d745054bc38bc217945d84b3d8ee61d845a4482b967a20aa564cc6715912cf659e85e527c12cf659e85ed15b12c86276852090572f0c59045d190561742648c3b303592d2e3b38b4a991b2cdc59c875d16752d165e087710eba2d125a1c77316852e763b88b9c9917073c1054c8999124be44514c898e361c648714bc196862d1c3b28b4a973b2d1c3be8b38967f2cfcbe98b9d0baa17b45e0452d8aae14b40714c6798ce17542f68ada98cf2b542eb8b2298cb0fac31685a298c32eac2f68c52967f5f4c5ce8c950bb22f22564cb2715be176459f482b9056324463385db18c92b062c08ac9158131763ae8bb497872b542f18b26977754845dbcbb70b9617942f08bc2976f2edc2ea85d917752ede5db85ed1915174662e85d11912179c64545d18baa17446464c5d98c231742e78c5e992317742f08c949663324c648876118f12cbebe7816a9593178c2ed8934958324dc4ee85df139d14cec089121191a60546454531875e0f52296c52d0a622cbc2998b3a8a6314c42978b308a5b2b0c560852d159162ce01e9406acb7596c13882731e7962c620d84b0ad43040cb50589f8446627ac03c1891186601ac57c51b089962b6a3688670fc606f2c55c56b2f5562a638b9278ab8301d4ae0952cb14f01649b940838326020ac52c0412d75628e2899418a607182498153f580764fd492752afa55e47bac50c19309c51cae0fb872ab13f087c01854d18abe4e340e2846929a1627638187529ad305ec6b453a9a9524ea403c98012699626e2389576b1331a24225589784420a8a0f6c60904c1079601c8080800f07b400381e4b12b1c2c9c0588f847e09147585863a0da064c7c951998d2a4662c1bc6ab0d4a13e2bcad79510fd60562e98bbab0236044c0a8bb90b922f02c0ac5e30bae3222c08c5e90b9e176c5db57e9881a3b6abf1c55b30295af602c938580765af28eec3eb29864772396c72d0c4a1ccc9c257c3884a433abd5c4f3083e55729bdc03526f632daa58c60327b50dde1bb863a9b831114a584177ad5a1e9c8f740dfa09a37040bb80df2f555df646195f8ae7b062c8e89548ad73206437b51e989e647a2b44c01d261d575e0c397c2a9e7108ca794afb94f603a457d5599884a5262aaad2052aaa5cd2a60c47121a9) (ReplayFast.packedGroup 6 0x9cc6068291000245fa3e3c29b0c1e099412f834105091ca6a5f921a8e4f054414245738666640a298c6fb262114be28f9374893b0cb4903447b83a209f4b2e44798d86168a035c06b2ddd0d9e412836688ef13ccc29447587660ec406342d388aa5c8c3e3847882330464803422d8e4e566c16b41198d8e30543628c4f0d8231d43758119045a309423b835106b614c460d422d8d8e305408c8aa906321b1462780e905821b0c63186c118ea06cc1af9529100a202c3cb885510a615cc25c8c5b0a061dec3924119898a316c1168b69023206dc61241198d8a313c3638c15045a2da43608c75098a316c28184bd18a21acc08c849d1656575442b881b100e14bc2ab86c318c6494460382d31b6e59945f742d385a611ec071422d8dd608b48f18c24845b1b14627822d023a1b0463a86c7182a1b0c631831506be1a3cb4381df01ce2e9460b8a5c845b047425e8c5108aa1b0463a84c518b6140c37586c318c61acc34d86df100a202c3cb881910a622c423a8b2b10861ca4603822d320631a42e68ba490871b1c60a86c118ea0ecc1dc8c2518362d0c86347298d86318c3638c150d8231d43948c2506be2d0c2c487268e5327ec1a8847b86de240223bd251180e1b1c60a82c10d86318c63a86b9155203a418c82d9100a202c3cb885510a622c444685730972316c281847b08ee1624394457395521ae4234899d133e314426486dd08aa045c421849f1832156c2b9843d09aa4b469ee853a911b21543638c1506320b0434b9909036a31a462d84b918a21b7444683ab0816084c2e04119822a046455484bd18a149461d891a786620f725a1c337098a46c462d877b18e924462c587228e570e343954901a34e306a42dc6c3200d0dfeaf8837e8a9f1b1480344a18dba0bcc42d84a08a933784a9144cba63a03221bfc3192cf905c61da83dd065a05c48a7837f302e463cb8c87030cc6196c92880290046026c066437f876a0dfc1ed8385070e453c0b883dd065a0cc426585490892133a265c4cb086e4b42265c43b0052008c265809b0d2a0334c3f925089971124b3f417189960ed41ee832d05f60f6c1c2836d02e21d5c2a6854f0cbe196c48885d71201153e1da83db06da0e141ee82fb099605c43ab854d0662245432d41718cc61c143a7817089970ed41ee8331229e0f6c1c3838506fe5c643aa9597321615342a78695005a008c0848b43099505c60d68171321b00ac929590b8e0a3782c84c6db04360eaac83c07b049d59fe21d802d004604245a184d0abe359fc402437f864a0dfc1eb422d8dc608b418847bfb0921efca1752b98cd208b43365285a8fe4ae2711c3d3057521ce2be85c107e200c22b2c0410ab61594883844b313219cc882858904e657bca3587af08d2485c310870f1bd22c84880977d20c51596af880411c46389c7148e2509f6641c2b2910110e64bfc273867332124084b4192850e1e44142fc9230b2130a44223921b0f5e1e9c3d5921f22721f04271915d2c4e06440db81b50016018c3f282bb062e03aac83d77d3142418c3da942b0f52486c81055f1815e3b7406680592be24404bbe98a520c609ac139826f21324414b0285108e8b11a424584872042437c01e8745285d5ed62b197b4b20b0474648547ba68e0a44223947aace70f2cb3948098dca2022c68d8d12341640e11096de96f308fc5bc5901850218e2ba8c5932ea21882c7fc0412bdd5fbe14197eeb1fb13aca9b8526b1f7632cb0158f998fa31fc3ba8c32b1ef16d4b0e58f585025aaab63c23f2d8d375e2e191b3045e03126e9cdd31bae11f439858f3850e496613e9258b1e3522c20052eb8c120a0497558ef8dca1b8c20b58ed8e721a2ac75d5ef22764572b23c26b2c8d321e6428c870eea30e2be6c2fb05ee06c2a61d7cd021552c6a6194b0b1d3638c14192f8b1cf0a0cc2058e5883e4fdac71c72f0e6a4a0ac70c83322de20d490b87210a1610c430d58df83aa0a54b5558dd8c12329cab658db860a0bdc128555f8ac2557a090c121316115ce35b86f30ae61a42a83d2651026541c284579b89aa5e6ab9cc7172e7262a2c6cc5f92fb9635e23496b0b0ef17e4c3b58d584e6452443c888322721ec48ae80012bdd634e29d82870e8e19b2c68c221317a0942c18d8310f69633e12f826103ae0d1c9c852a9a4324aa466158cdadb20364b7158cb8c260d1c963448581ba013c0bd82e3090a0442924c06924916326277843ab18f0d0415158c5865a5f4ac61c4612c0563061a2826303ae4f2a5a4cb37162e2c6c3b38b0e966f63045a4876f166d63063b487811675089e11382a2aadb182408981d10b3e014cab653a380824e8ab1fc67d048a58fa32bc44505221d2432b58bfb06a06b2b54c305035a449a241c4832d5162f617b82a2b17701e42dd841aab1f1a2433653a3a7ce4e8a760cec12b1d1ece02c958f0f664572c5bc4d526c21c5c2ae85058a0a21fac28d2910aea6142c3bc675245d61c639095ecaf37028cbcd56db809e5b6ac2bc2c10742451c347581b875e0dc41ec5817876a4bc2b80c2e3009e5c029b6c3bd26d95b7e1de96de8d1f1aec1af82d68d1b0cac36393312ac511de346868f08ed5d060248096aacb1b1cab255b38d8e0cac177412b825656cab91c117027946f608b845501d2127c8de813c8e4b1ae416c880b0f2e214c45884770d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eac3cf812f225215642ad84350abe1d1492687a7226a10dc0178029028205244b080c9030e4a4c99e496199ea4b922acc12f086a00a40de973d030e03243a28559028e33d40a0814925c91d160a38eea81130fb48bf8137011238a4712802320165e822b2d735085b50bc0da955a845b0684458408987da38a4712826722fe570c3d39135129a10d41f883ef23fe11a404490fb0e62379c2938de920c605ec8809497204102261f6917f0082099cae187ab10620fec2c091ff08d238a471281370f3e25340178023005a4eb481094c32ee604bc76e80892d7e08cc84c96f12e0104de95c83ed1f9638a4712826722fe570c3d3894d06a210d41f883ef085a43ec39885652d0615b42929777138e4084290838b20c611a43a28961040251ac09b86bd114e1624116442da63a4c5495c83ed1f96099c8bf95c30f4e44d489c937b20c6062446084e3085a441c3449104a6f74c7495c83ed1f96099c8bf95c30f4e44e44a684351162061c27191070d1244142c4940f2c96408298ec3ed257245fc98a8fcb04ce570c3d6916f129a4bfcafa910121f65df4a369063122605d48105315a5720fb44a686830502441295cd2b904ce45fcae187ab10622534140975f1fb94ae6133917f2b861eac41887a7227201044a694252976061c45882812ebe41d2458c435116145fe1f58f5504ce02ac1f5917f1f824a2e1f583ed21be3d543d5879f25ee3b4c7048e050046402a928c5d711c945fe1f683eb21be01942208f55129a10d4016827d211e00fca1294212bae41626d1c065314925368bf8673129a1444133843707e20fac1f683db1b463d541e592511cda00ec33e8245257e3dcc49387a323e2487c98a866aa4a30f2c46a867301963c1c225855b25fe215c7b64da3a2fe0f6c339894d0a22099c1e588d51b46032c4bc844b083e156c28883eb1f82215c2b590ec9b470f6c28883cb120e2354339843507d6008c01680cd12f2112c2ad928b0f5e1eb492888250fc245bc94b81c5030e01fcafa92ff1dca06146d18eeb06725d9ca68528ba49e570c7695251879600a43d787ad243e1f8415a928b252d45fe4a6851107d60f6c8bf8f550796107c4bc517f87b6144413383cb2ce225e41f682bd0bca45fa634c3cb12f12536288826707d600a41f68f5f21be010405487af0f5a487c3f0894d07b60f2c634967311aa0ae4143897924a2441c1488fcb0196032476e81872ca549461f6897907d6437c34491050b1245fe2ec85ed1302260c8df8986929b099c1f68f5f07d6437c020851101521e9c89c8435005a0f6c1e5917f1f964944883829109c625340c3818904aa05cc831525184ce0fb47af83eb21be010428880a907b60f2c33987af243e10dc1f89251124e0ad414391f10cd549461f683eb21be3d7c2f5962ca2ff14441ed917f053a0fb41e58673086e0fc4335894d0556480e8f88926a2ff0fb433e9106a18f178c4c34ec186fa098a3d9c03b07da441421b8ec10f66446a6dbc56d1ba5325e36982f0989f0fac1ef824f192e313c4974c97848a08fc75c4c4f8b12313a49ed46112f50d662e6899486ab0d544a0835912b50d561aa83531279267621b899c98d314441ed83cb13093146a27937b0b9a50620f1c01503c50dde21b802f00460ddc1074c4f8b1e42aa625d5131ee5306ec7d98e89833506c8824c15848a1eca5cbd13b268d2d0e133858122bd2cae139913b249d2c1e67c8eef31d23ae2214c6c90b45080600a800d226a44e421441f583ea08040184b0585f6480a57dcb0506a60d7c5834aa9890e10024cfc609068a0a04a4e8262933b00bc13148b1805a05b41bc8172911b180cac74857887a01940c980b30a7b50cc94b4429831210a2251c245289d08160ff8023003a18a43168b43040a128c17a830123622cfc8dd843b0a7a1062251c8570e5e18b40ff8b43040a267400f960315522cfc25f84a290af22c401186c92d5d0816102804b0b3e22344cf8e611a0e108c42b8f4a933f012c212841f195a215c731488d840a223402585970c5218cc316899f084a107caac88571dae1b2460385bd1dba325c76d499f840a223402585970b3e18a4364862d15f6301c2de899f08463b4c7668c971da1267e4cf90d895f72d0c2ad88b10066167c314870f10ae2bf46f784d32bd9267e3648c070b7a437c64b90dc840b18cc4cf8b2b2ab2008c5a195370c5210ec31681ff133a22c44468205009e165c42b9603180e16f427a817f15f52cae446804f009600cc2cf86290c5a16047878e5919fe0fec42b882d1e22301c41c95131e31267e5a1855b116200cc2cf870f2cc2267c6f98b971bdd267e31681ff133a2d0c2ad88b1111a081402780230066165c2cf86290e1e215c60385bd167e12fc262843b2a6e134cb0195ed09ea403c0bf899e95f72cfc25f84c515f62caa603d2b9237619a25f7c4712ac2330a42bc01d0c52215c57e4b9789aa57b24cec6e313392da6aab8cc2968718b42254b2b98962e5c2e98c4c963b0074252841895531b8c0118629087654dc277960290af215c20c49fb89e2580a4cfcafb1639267636f8b3e920309bc28848b18c6618a40118739004210ec27697bc911b18ccaac86fb0dc2008c2cf86290c661b24b0198c9236e4cca42bc6e50dfe630a42ad4b10809214e2d393990419210e3a8866c90170a7426548078cf2) (q (ReplayFast.packedGroup 6 0x2c1cc718db30d1239521f0d3f7008216041fd88370f4a4afc67c98fb1d710dde049804107da5e8404f8089086e0ddc31b86390b020fec41b87b10f4a570c95f890119f233d4c71437781260fb4bd08137013e02247778c4f048a36cc3d9911b24b63f72116c193284107e6119946e826f027c04983eb026e3d54ada8e6c826f024c04483eb04e6234c06681371da64a2c8ad413781260fb4bd0941a813f024c1f583ed1ebe437cbd08c1907da024c1f590df2f423d7c7148e25011210dc1f7810127ee638c84c98fb0c75024e04483eb07da024c7af90df026e4264135809f220a164c1ef8944813f0fb40498f5f020238a47128089086e638c31c867307da024c7af81372132022421b802f013e48d209bc3ed01263d7c0808e291c4a0fbc09b8c1b220904de1f680931ebe040401780892cba0fac86f80411c52389421b83f107de185413995ef11a61ebc3d5921710625d6c2c48683220e0ff44a2894908d2168c224825f0d86131c14b84a903f1024e0498089086e0fac017825f04c60a1c19c8137045a3f040808441068a597c82c422d886e00bc044825f04c60edc19c82cb050e10d40808347068a08b494183771f2e55243d39135058e3f642b592ff30fe48221bbc041011250949cf826b04e6410c83a859d06ed08b60208d65284a36ba09bc437011200bc13182cb07d6008c014986501964a8c80585590296113404b91f5030e3824726855b025e62b46c84093804634a4692900b1e0e022421b843507e200bc1f7825f04c60a1c19c914101261ed41a383450f9e3cacb0b8f670e6215b4bbd409387d63d5420f809282032404044851107b66072049c51107b631a2044c093129a008c01681370112530c097850a811302240808f670abe3db48bf83ed1ebe25341a883e11e3611c4462890b07220e2c1c2837902fe26bc4af897b12e2053c11684ff0d7606dc1ce8f0729760cf422087b5102620bc30b8cc28a1702240808f67026e024c8bf83ed1ebe2534011802d2986051c736803b084244a43ce882f07f2140c0178023005200b464a8391133504de049917f011204047b383ed1ebe04dc2858f6d0ad623cc4d284711e36051c73684211321142e09b8093011204047b383ed1ebe34a4692917f129a008c2858f07201639b401d84212252529c3d08f1b0fc21d14795818b0379142e04481011ece0fb47af8065286d04de049917f011204047b383ed1ebe2534011802d025e530c78d8471026a23644d28e6d019615ac783986d1ed9024e04481011ece0fb47af8d291a4a25341338023005211a409b8e6d012604bc8058f07013608cc2858f2b1162061ca5d87b50f76499490f85130e9e15ac9c68f6c8e9f0fb40448f5f22fe107c4c845138ab606e4b66844a8a17019426d984929021ed43dd8f6d24ca487c2b5844b0a0e19ccb8740938112024c79581371cda11a41f68f5f1a5234948bf802320163c1c28581471e3601143df4093811204dc736917f02020fb47af8d291a4a25341f5802f00460fbc45881870a1613040a384990d9e1b4c805844d1e0e024ca5d820d0f6a542c79d450b811245fc1f68f5f083e23ba09bc46922fe02241f68f5f007610841fc88370f4a142c79581370112253421a8023005a04bc09a8f1b2fea05d4bab450b81120fb47af81011ece45fc01d846908420fe441b87a5106645bc3e1882d107244d46948d25086e10d426d8565271a141c2858f1b1eda1c3c2489283026e06d499e83390e1a1d3c625413787da02247af805f22fe1084ae2410181120fb47af917f083e10d44a683f107de02246948d250e6204042b6852108d245fc0bd8f1b008a05e4795838507da3d7c01181371cda402c783899112f206e43df4137808a04d48cd942e820325341f883ef011234a46928731086a35da044c94d0202144c1f78137045a0fb4458819b096202241f880230052032c46d809911ae10348f888e08e8b10d4011802d2fea05d41b981108ab338ec71f900a8a27144c4a68137020208b4133917f2b861eb48b783f119f233d47758559271a3b940bc8db68ab3253409b8101045a144c7758cf519f222c40c3826722fe570c3d687e1004600b423485591dca11c42af8e970e8a06f22acc3f107de1cc46f34513929a04dc080822d0112099c8bf95c30f5620c43cf8041004600b421097f7225247fc1fd812f08d2530c289902e82030404044813722fe2534011855928364fdc83a828320851d1609794c28ab336bc6d6842120163aa2080c089026e099c8bf95c30f5620c4014855908d255f4210874512c2471406588cb02025d028e2c48b1dc92586133917f2b861eac418957d026e1eb48b784db0a0e156c22683ed01965e823a2d17f0112099cae187ab10621564234957d084204dc3d6916f0f821e9c89a80410e8a13ec2b2817f25263a5a3a2c55912c21d14c5788ca8e8b04dc065917f04ce570c3d5883108d255f41f697a08ab3022409b826722fe570c3d5879f0ab21d144b08435238a253421a839123854a4e06588ca92c3022409b917f02fe40a446597f701963b923a2c4fb02fe242c465847101964bdc74b4559a2fe010413395c30f561e7c0448023005a2534a61812f225210d41f883ef0ab2258467c8ee519ea1d124b0c023005a25340a394c28e8b1cc4a414559828e45fc13395c30f5a1f8409b80890082) (ReplayFast.packedGroup 6 0x23da481c61903be25041c5895a91ff23fc044870f0e8a024c4c3875d1316251c4c185d512f123fe1f583d707e211e404483d707d632243a2802f00462604b788233129223da475c437066a0934a9d97b68d7f0f5c3a08391005e3b02292c02901860314331959686a71124473416d8e8a0f5c044890702da0d4c48a85250ef61dbc48b89190a4f1b04a9845258a4a240c1a98915121a13140168023097e042cab286df05921b1c94198cb2b6514964868353122a05b43a2890707ae0fac01183ef005a0b4418a852511d6042429389170e821b041a884990e7654c4485870112321afc8f989052d722012293c2d106a624540b68745120e0f5c04483f107d60fbc38787790ec632244898919072a0d3c8d587170d8a403c074890a8a4b0d4c262891486a705b43a28907011200bc0118029005a1dd43b4877f122e246448986fb23ca243c2f0890882db1d144838089086a0fc41f583ef005200b42928527122a1e043b4877f121a246448986e12a4e44f437d82cf019205b447f873125064494366890512060d4c82281891f51149e3a289070a4a0f5c04483f107de1b7c2b6890d0f061dbc4898919059e1cc42984525811210d429289170a4e1dd425f8914989f27744f1875d13bd312e1c1917487630ec4bd6474587b610dc01798810e89232e011802d0212130408847458e8a232a4a3c3f107da251a3a2c3db086e00bcc408744983724e44cd85e513a11d1660d83d7086e0fac0179887189e312c3a297d304bd1d161f883ed05f20cb42e087449897306c1eb868b0892312a627c895066246c41cc83af07b9312e0448437005e097c13197d30cc60dc419889c498370f5c04483eb070e621c48984491226243448b81710ec2246260cc37104c52c1e21b802f0502098a4e2c9c5160e27243ae89c6960f1d9c3b989e8938b27944f3876113892b06365849883bb0fc41f686612245076ebf381db03ba258a4dbc98901120fb40498985237e1ddc4c1897f081a12e44be496592ca27a43b789c692cb1dec3b189c88a27144c4f28781138d25861c6978e92af03a47ff48e193ce1d8c4f248c586e20e1c131450b8f66142c49c47b3926a0cb44c245bdacd61eca289c7750ef62712285c771126d0f5e1f883ed0a16144c46288e10c6216f41eb85e30bc226548f889288b7b0fc41f689d7129616f48f88661126e0a944ab49478cbe16f2449c2f9112523de1f883ed2406260a1ebc62d059e02241f883ed13961b8c2de85c10cbe638c17c830513a60f5c3b4898091c32314289850b07e20fb447b88e1128d257e2f285ed139d251e4eb85ed132923de46285130a16022447b89d706ee2764499875d065a481c4ed48f787e20fb447b85bc92870fc41f689cb23e224ba47bc3f107da47c432f893712721d7449d48c58a260fc41f688c511c31a242de48c5912a1b7c28982cf0a160fac017802312ca2384318862d23c21b04c71820b128e24cc80381db118a260a470c8950a16259404483eb004600b41f689d90d7623844ed87611382131425f84b911ee043c4d48995136e0c64074900d08460b4a470c50b0a2610dc2ac898310b618ec0b888e08ab30f4c044451381121a1c28583f107da27548f885c105f20c142898ac112860f744c2450b81121a1c285855912be27742ea899692bf144c4b08331130a174c49345598a1602244af86df112a341428989610dd615645838c190ba61de449786331271306649a85d9132d2c1e2e385cd1269257e28589430b92171c4ee49438112250c4af4961866a144a4afc68713b9250e1e2808907de1b9c3bf87810ed2024c4e689c313c618cc37086fb217e580c17f856b0ead1efe37086fb2505142e28589430f7e4be48f0874e929b261c2e489808d1f0c5434747bf92be0a0c28580890d121efc1e683db1299257e285895f0e9f1d3cc3d89928e9f172c3a7495f9286142c0448335049a62d41e9894d930225262e58978928b26342e589a69287142c4a185cd0bb2264a4a1c92f0b9624a2462c35d20f1142e317850b0f662314317850b0f6618b40448449128624e449b87731259250e2eb85d91331142e344850a919f611c79e82691e5d22c64cc899b0eba2682285d66b0c5e0b3c2d7843707d600bc1f783ed0a16233c3df88b104d6098c1a389432c0642142d8908c92870fac1f68ded0b62380246dd8d1049d233e13788b08a17142c4a143e187c224e2462d251119d22c61f583ed0f873d2c2d88f528f7f0fac1f690af0b6242da3d9c3f107d600bc01195410f4b1b0c2d4474f8b9226623a2c9dd13aa175c49a455987e20fac1f794ef0b524fc2289c437236247ac361863486ef0ddc4ec450b929617544a344a99332175c4ca43e1924e1dd449b437793ae1dd44c1413792f226643ba899a813f027c4f189dd0ed22612049c09313be27743ba8984813f027c3b6877f13cd0406080876d0ef227a2080c9e30ec6277a04fc98b0eca261a049c09313121dc44c340938efe1de44f2408987d60ddc7aa80931da604dc8788e091c0a027c04484370202638c31c86891b6643ca1bbc09306ee39b401d81371ee234a4692809f011210dc1f783ed2eaa3dcc344915f180e18e485f86fb2c050dde1f680932f4204dc04f837709520f8477784ffa5ee5dfc3ce44a9811224044a143e181264fdc1678137013e02241f783e125f2))) (q (ReplayFast.packedGroup 6 0x1794493431b87d60fbc36284988437278c3bb89c8805b0404044802d04361d744c380890eba0c6c1ed836f12290c6e044875d07b626741c2891485830c941d7836b07b1086e01680890e8e086c62783531389086e3b2875f13c900b63a38089063600b410d84bf05820e2c22a896902da0fb425c84c51376266c47d83f506322744b3591bf12720e844ec438b897e0b241c5445581121d7c016821b097e0b040b683ed12ce12e426289b9132e23e435f83192cd646fc49a89d5074301fc20691bc858326bc3af89aa8437086c3af87611385086e4ef876b138d00b61eb821b07ae0b3c18d874701121d8416089bf097e0e2c26283d712c612fc011802d021e12fc4d388f501d20c644c9816d097226d41d08943081a10948de43a187d6008c01483ed0466026c8da42c181121d8418d82c1074211542a789a488ab12fc1f883ed0bca24ac8f885cb13510e864c884bf13190b0637880890ec21b640b683f5058226421c5c6df086e10d4011802d098a1b1c941870d075e0dac676810b2ac90b060b683f50d6e131444a84b911de25744c784550582163c2c2958505b50c6e3a3810102da02244c485df0ebe12fc4c2897b03bf0f5c4c083f512f104060b68089078a077c3a387630bbe146c08084bf07ae266c4d783f513a1077e0ef831b13ca02241e28137071617b41f0438b93ca022409b83f107da47c41acc5d506ed0c6e0ef83ed063659ac8df83d7127227642e989de8637077c10dc99b13a205b41fa89af0d8a1bb460d41df81121dec1c581df04362594292987f0d2a1bb42de421b83be0e2c0b684bf04360d640ee836109720efc331987f2b2e1d6434a86ef0e0e14ac26286ed0ae2144c1d088d3125626a447889a3063625c2469c3f5125e272c47a89b512ea0c6e18d8217022e103416184a08ae324a44c6899311de263c4b789950636085c35c81170dba1154161839d0ae10d6610d80890ef205b435f8996843702243bc83f107de0fb4b3586c3237e13141eb8101135624d447c89d5097246ac35c831b0db6085c4dc8977022e0b0c1ce8357101e20148f9889512cd077e1c5808902da077c10d84bf11a60d6408083d706c10d66044877902da10dc1f6959706b246fc1eb866a86b323844cb89291326197c1ac48e18d7e197c47083f5125e17644e548e1928a26a2469c16d2cd60d8447086950dd90d864d089d307ea26c210dc0890ef605b410d80890a4a16f44b241df871602243bd81df12ca14941b085bd91a626fc1ebc3d70b79234e49689470b9a27021b0c0890ef605b410dd66b0dda26fc36289a507ea26420efc38b078a05b41f883ed11a6077c13383610b7a4be425f88eb112a47c426288f70c32228c1c9821b07ea26c42b591b68437253c48d899512ba23bc36d821b062a078408a985691ef269c4a9891f1396258c47a839f0db6086c16083152a5204548a348eb91a6077c133838b0b7a4be41b083c502da131444a84bf11d61864451839311ee0fd44d88449029646da47bc9a11252251c1ac48eb923e06cc47a48d3871602243bc8955097e26ac46989cd2cd60aa449a48d381121de40b683f5132d077e1c581df097e05b422488d311b20fd446f83d78c5e0f5a289c91f07ea24721c5c0890eea022428983c50716024a470c3c122551d161fa89be8d7f27341fa89aa8bbf25944c589890ec225fa2e4c2ed13161dac4c245598d8234143df45258a4a277c3c189c68a4b1de43bd89c28a3723843ba876913d111e637086fb059e4a0a1ebc3f107d611e2176c2ed0f061db44e4438b889223920b6c08907a605b2176c9e30ede270a0efc44911ad05b61eb83eb05da0f7c3a283f107da2604292898902da249c8f891e1129a260a0b6c745130214944c483d707d6146c1a782cf05da15640b683f107de077c1c8838b0e62076c6da41df8e8a431c1f582ed0e8a14944c4816d0ab214744bf85c912b6077c83c83d70d821cf4380896d050a0d522e4c74507ae022436695630e7a261c37d8767131514961eb83eb0a360d3c3a280890c3225042ef89870eba1dcc4c5897f0b9205b421b802f0d7e0de422482650a4a0efc33198968d7f0bb41eb82848bbf1d141eb83eb0a360d3c30c894101121c64176855902da177c49388eb06f20a122efc5df07d641e4ab181df12b5177e1f5834f0c3225043398437005e05ec1bc89031fe23cbc99d87af243e369415c451babea1562176c16d005e008c2ef82ed0a3623dc1c78391041d146e0b6802f0bbe008c17696f10e8a26042ac83d7086a0fac1a7838b041e0e4428d89870dda1b148e1438b871e0e2c4c4861912810bb63a285df13020f5c1f586bf131223dc1a7861912820bb44c3851b03ee17262f189268a3726041f8802f00460fb410691f10b910bb635f85df0ab210d401780230a36148436282ed0dda083228dc3eb01121d1435f898907ae23dc1a787190ab205b4011802d0a3625ec44a84c512b623b4087895691ef1d144c48559011226143bb856d12fd1afe2ef855902da1d141eb80890a3a25fc35f89850ed61df44c58531130d1afe3a28981005e008c35f898723c25e6235fc74501121d9c4c589470b9317244c145df8ab20f5c1f883eb08520f5c1f5843507e246448e1455982da156421b87450bbe1afc4c445df8e8a0f5c04483eb11fe0f7c4c082230e2e0d3c4c285c70bbe) (q (ReplayFast.packedGroup 6 0x2fc42e68b7680531a0c976402382da008c08080290a26024a014c02d0047024c2858559086e008c01483ed011200bc17684c5097e12e409b8171237e59ac334809b013e045c49388ed130a25f44c1807f0c865fa208bc76d13aa176449a409f927617644ed402f811200bc1ae86df04360fc41f782cf089247841eb8731026e027c26184b50636039c1ac86d903b625cc4bf89b311e624b416183a900fe0c7408b813d0f8a203c10a821712a207744e041db91ba1dbc1a9409f813e04da017c1db0e820224298835d0ada0bb48f083d703be00bc01184372ba2098a0efc1db0e8210d401795650d1a0b04be441db843610dc01781db0892024c360835d011212fc0ef87bf06c20cc40b8863304c50d868d8809283bf076c049835d0d821aa42b68b070e7d076e049802f00460fb436f835d026e112c16786310c5a4784285889531c655040ed81df083e41ea1aec2cb0e021b7c360928286ab0e1c1ed41df86aa25b41ae8958813f077c04f893c85830224049839107b60d84160863307ae1d04298851d05d90d861c88089097e14bc28f86fb23b60bb2160c39107b6022409b83d3127905c609b893d0d7e1db41b0409f8ede0d82049c17101260fc41f58089005a1b2423c809f0a320b0419683dd07b60c24c7185a28583024c0448479013e05c401686c907e20fac2d485a30c6653bc16081128a330bd417f83dc88f305c4049802d0d92231a18bc29100824e7a0b8c13707e20fb44af874f0dde250c8f885e1126d024e04985a502e21b8421b83eb07de1bec2ef8479062e1b2c28c95a50e7e232c24c4317811217242d28171026e1afc3bf83168b93173c2e445df87e20fbc47345c98b4a0c5c4c387b3076a0bd41ee45a582e204dc2e480930b4a0bfc17a817113ba177c1ee89868bbf1b241f883eb05660ac449b88eb1295173e0b881370b930fc41f685ed0baa179c2e48934812705c404981368b9347c44ea40938126277c2f389e488f3112c0b8c137059e024c0b889470b4a27642ea89e482e3024c09b817113ca17844e84171843611e40b88437005e549c12f4479859e04dc08087b30b4a11e418b45c7a97a461ca2144798bda11e22d2c6c90f7d11e64a386ee826f11e416785a5026e171c2e488d30201172609b85a512f226444cc87810111171e4bc899113421dbc04445a5826e17242d283b5229e112c16787bf0d961b0426845a58b9204dc4c889a101121d9c285899888f3112c09bc479132e169409b899907e20fb42e791f1132904de2d28335026e46c44cd413788f2169409b8997132a1c3c2ef85c7132516962d285c98126266a2d2c5a5133211e44cb8437005e02242ac89a10eda25e419897d3303609922d2c92908f217a44cb44798892086a18bc5a51359086e46285c904360c5c46c88c5059e1d1436587bf11be1e44044421b897e086a18bc8df118a022418b83d708f116964cc83f5139d11e62d288c50e8a1b2423c48cd871a476a463c3f118c9231604485c9118a1d1446a88e311d21dfc89e88e5119a13140d988c691d707ecc0f48cba3da232a474c089118a2354471876d11d1239e16486cd0d610d761ae893e91c31bec360873e91bb26043b789d28ed71dac13893ea91af0e448ed45c991c2022446b88dc85db1724176897e91c31d1436088e511ba0224462878111a9237e46288d491af231446a87450f061dbc471847988f223a2462c745086e00bc46283da91a71b043df48b187120f6a3d9c6cb0f7d1e9619796de862f11a418b421b82da0f5c10d476b914656f4ad347458126239a12bc2fb04ad1c3611080c48e0f0edc08946ef8e9e250c4ca85e113ad0cee37a839d06ae0cea080c10101262622016c093005a27a22efc43707e20fac2ef86c303f618e42d146b79e7a1c847a645df87e20fac3d245c98ab617222e9c3ef319116f6370940c87b31db41ec457189ce5b522a7c04107f5149614198dc8a3709fcab645138662481a285c6c1200d137e1da91a281271c3c04944a98d725d6224ec03d2ed5115620f90bc87c301cc94743d98ce661d21d0c03721050e2e22184de86ef09b4afd436b84d24ef209bc3f107da47c2049c137012600b4080808906d60ddc1da838b133227741ee832d0bd6142a1c5c36b01121dc44cb80890ee2024c016813706ee0ed408083dd0bda1eca1bbc9e70ee2278a1b5c137012600b404483f107da0dac24e91f113ce22c42ea89da86d704dc1b5894706ee24dc49485d512650dde4a384a9128e17b42ec89d686d704dc016808913ce22c42f6893a86b3274c2f2893a862f086c0b641db83b624bc49281e1124504de09b84bf012600b40b683ed06b20e2c08c8361136225acb3591bf0972131449d89db137a23f418b83a086b3024c09b90070d2a15ac8c7421b91be235c1fa88d883bf1d144d2413781260cc4044802d026e481c10d4137812600b480383d7066205b4362920706c1024e01681010112262c049813712fe1ddc4c283d7128e26044c185cb020225e209bc09302020dac4ad8979020204dc25c897d097e25ec0b683f5130259ac4db8927098a0c5c476807f237904de25f897b03be05b2049c101130e0224016898b01260d6409b436b912a04040448093005a262c1b586d1128e25341bb436b8dc20b249418093130e251c1bb894d07d650240fe85d707c10d664a3835886a7) (ReplayFast.packedGroup 6 0x4f845064b4b87725b3a581cca702fd29a695b94b9062123d652788f514d12bee21293f494cf27fc5058769141d27964f28a670efe1db45374a6794ce1da45354af594d2299c3ba8a4e873762ec1cd4783824a00c23bec77d0f063112578c9df2d9d0ab61568b1515ba0aa457a42ad95e20ab41558ad295e32b341598af095ef63e457b8c830efe30da57bc7790eee1dc461a435795f62bdc581835715f108a6b658229307e29425a3ca2d302a28aa59ecc0f176e3042583d2e918ba2ec21e0c3c103b52bfe6468b3d16962d1a52cca590eba2972573c491021929f66438bfb19061d8c61a49e98dca2b9a4f3cc3f0bc230ea4f2ca4f14a21d9452a49e383a209fc10749df87820ef433649dd8d9646ba4edd843190231f43b48c3287b33274a738bfd07b21dc4623439b87364adc20c49d986724aa24c8c58f1321275e2c7886293ab04d402c943693a327445c449d3878254724e8cbb30ec62ed24e7cbd90155273613780e29397064c4ca49c984d6271e11f828114352716ac480a690ab52a400e88549387016411649c1847e57324dfc03d1fe526f6c5f80c29377033c01849b9a53e26224c8c991198526de3ee87db0f9e44e4abc49b580de47d24d9c04912d126c602b98a4935f0c8409e48639986218cb9949ad84de36524d5c47116d126a61378fee934f09ac1378f98934b09ac137907c934709ac137907a83c70b540f149a186d6038a4cfc04d208d1b4ea04895f0eae301a178c2f10da6166c90948c78502231a4cec6ef0499266e14194d89333136caf1499789da1a320f1c1e301e126562b08db093270f4c9504991a2c60daa4c7d8170cd91c462b187110a1126362c093a48deb0d941b4881d0dea0cfa4c5c46d08e621ba4c4c3d30ac607024c3c03f2849261601e96ba93071ed400294c69303107c162497f8c06167c9d08525022609fc31d870126e925b6b2598c1069213cc248896c92fb0f4c2b18c3292f71ebc3d6921f0fc225e24bbc28312ed25e61e9928c92ef0b8c989497585060f6a4b9d409306e13e434c85a892e3091411f8e5c92df09340b8435d86ba18d206ec0dd01b613e24b6c69905ce13e44b5c0db02ea04424b4c0db00610fb6277971487c3523421d41d38d0e0fb207ec1d3009e0f84ba6820d0d7e03ec07e891692cf11940724965a92e062c3e649638076532c1fd495f860a46ec654495d9102329a4add3b32435041e083820c92b307440184497892e51724abc4e92c050d06b01812d85063ed208dc2e3009e0744307827d258e11ecb05874d06820a5c3a7932d319a046c095812c8baf175c3c4495584860f4415e495381b649d24a8cf09032e3c524a7c8ff0c760edc39982a3312e0be4998494d84fe46840898c8b2821252eab9883a922b181c48a49498c0a5c32439c1df10e5251e30489468cd332a40ed8668928f0a04afe49458502038a4a1ceff08063bea4a0c0e1272124967b289251ea524fe1339506927b16042a7493b80424c3a49cc3c1292524dec1894ba926b0b54077493381a610d2497d76d24c524a68b78928925b488c0dd492b81b6043a494d7df0c69249e2748520924b100c73548c580ca44e441c80b5118a52ea0b6c24502d9248e7cd93ad1eed247e3058dd2923b0d441e583db1709246e94c843a886b019421a491989a610ea48bd73129ad2456278843a92271c84288490f9912439a486c3db11ca2912152c2a51809242e3078ca692130d1497949078d3212245f1490589da3662481c4ed0a1523fe30482811f6923f627685ce91f7183c2ac48f988fa122444048f787b6239460e48f58ec629aa479c30f061206a4b9748f1b21a05ca477c3d32d8123b600a94de91d7061c94a4083826a020a474d11f05225f92473c01f29c123961e58dde91c7061c4cf48dfa2c210ea46ec26905aa1c6c1b448d986725b1246ac3ab022a1f1409e48d3814a53aa465d1350016055a463c34704c523160c38287268922162d184f883eb051ca644023804607d2035c02300d51fbe01192888f7f008c9e647b3804663f23c8c023250915260118548824f008c093474f80464db23a2c0232a7104ae011812a8ddf008cc4f411b8046046a35fc0232d411a3601191668ccf008ca0f465b80465b6a321c0231b4d17a601193e28bbf008c33340f9804603e22ecc02328c9173e011925c8b93008ca0a45a5804648a22d1c0232a6d1566011951a8a63008ca3f451f804650fa28ec02322b1142e01191688927008c32d41f3804607ca21dc023087507be01181ee8063008c018447986820a64130443785aa2bfa21ac885277510be00c842f0fde079a1f8d89504c5089e13183bd044d0f5e2c5823f07ad0fbe02396c687db0f3415e43eb99a2124cb1043d78c42001c1af82bc86e716bc3a4867f0936222a1b0c60904c90d761c6967a86b32d645af83f516b50d4ec0c81b7036629f218dc4f725350bb636792c285d755c4b0e92912d4a372425b93268583136c44f42298ec61da453640f38bf219e4a3d40ef81e60014077421b80ca11049b380052849085e01183bb282a46da0fec32703fa0baa0efc023045208bc01841dd860a62ec3ad41db80464bc46f0875682e3560c8dd8b3e82db08fc75b413789a6431208bc02309e64a12080d3ab3091027e2a692f081271064c2d841681130334ae5402f84ca0dcc12f402d97e6)))) (q (q (ReplayFast.packedGroup 6 0x12c0e8829508f61d3aa27c14513394676238919ca87f09c477c5437ac9e1e9c89c87af243e09cc6d8823f001a0af40db80b2a85f0034802541fa95640aa9fcd4ab214526fe01f89be8727231c1a38c5d03aa4fe41c95415b0823724a3747918d9e1e42a06ce7d26263a425ead40d17a950463079618a17b582c85e533183a209fc30488ff0c761ccc998540da8a62f6a9f4d5430a4144f689e93e8a247091489153f59e8209a4799495980ae2562654c3cb195144eeaa4818922754fae14093dca7c70a0447f98df2731284e1e68a12a7c31824140960512da4c9a9eec609004e01e413194112d554f5608991a10a160edc9e95341a68206ea4f1c27f022646849ea89e331be0edc8d253d991fe142cc658956a79b5984a97496d92da4f0e1a2958c8cb7013c8d089e305c2196a9dec98b0f2947a60c391e8a777013c4b44315862a0e822b3c27b267512562b38494a7670c2cb7251c98d2e47229d4c60727ca63c29d2c7a90f9e5ba4053488b8e92222a58ec59b0b2a008458e88c70d61466e0c9919aa657062416047098e124caa9b6c59b26d94e7e0eb825ea08f2c74823537b88d2099caec49138e2e244a9b6d3f307c12156c778854a6bf01d425584a713794d2626a93c2a68b329c99ec4392c954cae385843aa64f60841408609128e0d14131802b03aa075c15193f906120bdc1de97810e6a5f5c31d520f9d8e483c271519d81a6011426d886319864d7c0da919c900719e4c2a82911106200cb6e453d8abe14f2474c67911d105be279816ea63b08fc2c596848a7b064c29e98a0a41348247e1531585025142989d1c323690d2e456834b02494be626d95752a91497613c925ca5df099c94e52e984de09cc45152db85aa03aa967c27328d54b0e01589608a0b1c8428292eea5734b3c7d65209a1ee57bc3d7888f241243da95bc273238602a289dd13b09c549b693688a304e63cfa94fc58127154a4e2c7940e87df107c1f7528f879a32a2946c99b0f7d4a2e13792e70155284e137803d142524fe49f87b4a513162c9b05285852e4962941d5331985434e14885f921a65c0a92ec59323894946aa393ec86931d041a4873aa4534684909c7072cd948266d690f88f071064b118782935716244d543c9aaba56ea11dc3c904760ad2903c6830b1216b28e1d1c30f5d480e3418620918b110446251f58c1e571c9334ae785ce2b9a8f9cc8127a947b6a7180aaa3bb4a7c8a251c5a3ba570a8e1c88f1b5946f614e972724c546d6139933a82875b8c0a151aba35648f28d7c26d04e63cba8d5d32b2a89466e0c58e708cd3183c334519584da62940068db0a31f111427089b7252d171e2fc85c6a2ff1a0c5b743d78d060f5a8bac5fd0bf6262a8b4c0cf05a20e828b3d7172fd60b1a3a1c3e30e8662828b1c7b5016d4586990922b2e59420e3419082a2b311144e1514d8c2e5a9a4e1c03513850f5e13883d6a28f162c739513d85f20a8a895d01f01b64182802c23f0b164012894c58b2291448e1278a28a18f2a1cb9b9126a17f04d495050bda24a48da7a1c6991e852a4609a8a90a107162cadf4f998326462a106c57d04193b060e38db09cab13542af95d896072c0c0c24211851a0842712c0352bd9380609a96469bdb220421d4d71acd235c2231c02b08c537862c585892111377e2ba93529b6f096412a980d087507ce03784b7024a07cc9934db5846630da6d8c273047e54426d7d09305aa406a6d6c6790bf20a4422398d5100e17343294da78bf21a0c85c47438f7a306a2d6c04104e653b2203c7430b5a16842034da5933e522c9484d99aa2a5de26c8c0412bd935dec4e87530e0a10ea676c3db11ca30ca61ad781005630d24e5d515139532a61378c9da5ce570a64ac71b2bd907b69ce967903d9322e553807f172927ee64589fa991b2e3c8ca8bcc9917477c4f249dbb086276c64587810ede326a645c9db3086310c3b38c3e9913129420b4c6b983e31ac3b48c6e990f182413f8638990731ac637875d18d932068d08c7d8e0e625a421c7590ea60bdc34a91ea85430a844214711883a5d4a26cc4d90e2131a61388826935309ac4d4498f8872263a61ac6a718692ff61658bfc88c7007c23142e58b3a0b924eec6e113b90bb637282ec87e310e41f8480bb052202a463c613118d25262cb8948908b122cbb14565808a159236ec6dd1089319602796ea98bb5e7cc67485590aa4ea2396c2cf0e59315e36e914c98a35d24b0f4c4f8846314261bc26f2ce50c5618a9856986b1a74a2f480badea202a1bfc35b06fd195e33f86569837028cab54c11b0a258725a2c6e71689120624093d8981f1a5c352873e96ff0bf41868250854b2dfc1528b888e9b2f7c2e68b72848f1a5c8f540f780960c2c17c82470e9a03dc9a44c05947a28fc3ae8a4097fb1c2c23286b088c7118c0954bf5864a082252dd1b31775296652c8a5a95eb316c62c875d18ad04ae09584b085cb0b9436ac7350da929b65368fbb0312414a536c19303163e2a0a1c06f13d262ec0a14a5198662fd41578bae93f72bd44fd87790efe29b24fdca510ee2294a4cdc4ef13f51df6196899a8eef1ddc3be4bfb86e2044a5f9c03b008a010472c4bd9b17629a6c778a6897a34ba43b0877317a1297e96d8a5f307a1e045374bb7912a59ac93d4b69941a28143bd89fe96bf2254376820896b7) (q (ReplayFast.packedGroup 6 0x1c5c90349d9b1fe1e9c89c87af242e09cc772917b240e10ac38c80b531e63afa1cdd8ff0f4e0e6c74889d91d1e230c742890b1d1227d6390920693b30e6c74898ff0f4e23f44618e84873732bc1cd965d1dbd0e6ec7f87ad22de1e9c1f189d904e6497c65781d11d42242c66c98ef015e03340c2819313ea5f34ad1839a995f02bc0444cab9d521c6474d49d988e2503c8a6979a86970d2cab8498b801a1ca21a5c4ab00de27a4025834b26a2050a3eac589271512563ca91752715065e67f8197092a39823e8d4a310c220c49b844959cb239a4238858913b2330a144c0af019a4d2c0a58e66832f33fc7308cff1cca2fcc72c8e692bea39b40cb8e6709ce124c24a41978b1232ac65783e30146111447e92850b9e396c3ea87d10fa61f5c2698197243e20c43dc884d07fa02dc05985fb0bfa0a1c144828d00c2262c92c87952ad6397c12181d299ff012c037957113d259b467f84ab1a0e597a67fccff29563c5c9a58f6899ff01bc4f49571095659c47cc934b1e1a33fcaeb5671895652ac03789e900963454b2f566d80de27a4ab8804b095659b4688965eacdb55c4255806f13d2012cafa82cf2cbd59a64db9608a6975ab49a5565f82860d2e307829b069648dab2ec589281d16f607085bcaca71c3c1ec562d8bb23daab10c8812ba1587e344860312bd095612a91b71119041e8c68106980f163c799495f980e257c0ed56198d325e4aafec44917614a261369288abf71a04b9c55f191f63b2a9adc03d01a656ac9ad878cabcb4034139925f11fa413a9e0d0fd2782428aaf1c2672dfa4ba24ecc60f0b121a0cc708e5f12164b1c4ec8e5aa50b183c47e85591cb64fb473342dd85ba4a12aebc47b2509186e38b86810c3523c61a288f0abab064c29b55d189da10eaae3d5a50f4d55860c493a52ac15716834942521f156fe140951eaa3b03344fa4b638d12180c8af83910c692d6634486032a3a1b4c141951e8bcf2d645b185e716c1561658b8b150bce2c22539c6c90aea16a21a9c35314e6561455e4885910a10eaa8ecc0712be5472adec6d30c6956ee22289c31db549ce18182ff036249caad3d0ff271243e24b7c04d12dd569622286892272211c05b853b050e1d1ca6d496f8d126114acd82f5060234149a8896e83df07bca76559b8c061a24ac883e12521565e3428fb4ab1f3dbc7b28f471f323daaac6c4692d49309e7b28c2723da43e2579c2ad08922c3c57982a915ad470e9ff8b2f81b605d40a282bf068a2cbcb46869f03ae4a1c1de91c2984f443c1398f64970f2e1c6018c2705561124614558ba0e643bcbbe9114ab0b06e45615077a0ee4464bbe90f2aaf306240c9906eaaeb06044ff557383265ab43ed9296aadb399c7cc8e5eaad709cc1388e5e936323f44b48e651d9626c476f55659cb639b4ab1c1891bdd55863ee89889a0741b410d90fc9a0334046818f2b0d06046c1e98717263a3c72aabc21b20b14b2630792c70596046a6f7d2c910be26225b3cdef20a255a43d382011b62046c8434a15942a2d942248b66aaab02bc53691ed209d5516341931caa734cb44ce809aaa6f40147435533a0324d3c81049cf9e1e273c7f1553189e65572a94c5c91e55549eb0e86590895101e2d18406aa4700e401b8f0aaa37565486251d1a3a202aa1bac113234207441ba913ca8e301bca38551585021824b0e85a72a235aaca85d8792cd9302e2d39414844f05d43048281068a251c113908095ff324c2248afe981330242248c0aaa0f13543a151c3a65a26ca708d013238655a2628c9150c1231442e994e72e2938367068e11173953d61e980b09ae3111c0c98d7131414f2ec509108965f036c0ba8345057e4f2c1878309165d51eec77959528f553be66580aa9f6b09ecbc44d69ab2a2bf2555c19323d9125e7da84971ad127ce4f98aab08922aca515c2630cca09722eac5d5145553b627a84f72c065402a75d33725f550d6a438f5aa31350d48c454e78ba62e72a71c8d30f6a53d289ec60904fe044c8d081d128260edc89e54e1b0aa1c84bca54df8c1214c428e89fc9c3b17e470e512380f6448a993d605264d4c76136931c880f014c20341e384ea078a33bc03f0ced1afe02786bea477107c91d423b84d208ea46ec4db2aa91a9e1e688dc86371a9c18d4887883e221a4fec27f13f93ebe21c8faea9b313d4af241e3807a078a4b6ccc912d9515ec17945681fb1a7c07e431b8d3a0c6a2b2c4710ac90fbe33e83eea9af4c4c80654d18b461cea9d3c20b274e083a445c67f1115060e1408182a99709b4c5b442f801210ba6efd2b71dc1207e987844d080a377cb5b433f903e0cfa96dd2b71db124d695b8ece91db09d4ae787af0f561fb43e0893531ae23b496d54c7a56e422a96dc03f25b552fe13d80a8982b00ec2128c14a97b13cc28554b988365adcb44430b861616fcac554798522447ca3c9882a963064c0c48f24a8a735dc55b4c0d847e19f4136945300023032a29c23f052219f41369452a9073c3c7a795b71e3d171e33c85c6a8ff316c8ef8c58a8f7220457e5453981a0adc00694530ff5221e2c48886a8df3dfca4b8f8e990310746864bd599025b6235fc1d10d7e49ea152c2a517a90dd61ba8c7d040d51962c09760a8c342bc482904ea8bf179461b4841a05a503c88542f390820bcaa2ec4d510c5514e3f49004a8a3) (ReplayFast.packedGroup 6 0x3c7c4998f4e8397065c0e5828d0696125480e4565888a064c2af84d531a6539224ad8ff0f5e487c13990210c02481cae682870e3208fc80092591fe50d2e020942500ca1104a138feb2a9208b43d398ab20550a360cb81cb06960a34882921b0f5a45bc3d787e1092a43dca3690fd0ad61e9c89a87ab0f82159482f84f3281e0b1442789890ac60f4c0c385550e8e17742f08788892b441416e88fb21f90a3614688fb24361ebc90f965d079309cc87d86012b9a481c143823f0e32424492c90ba851b0f24b2e827324361e9c89c87af243e485c87a8e0b1c1e111439494e50d0616248bb89552c4e018c14684948fa343d416e90fa8793486c3d687e111fa173c26982732f4e417416e90628697072ca13921b0f4e44e4a5d8187008250941a5856b25fe0f244c097ab20cd0f2627384932c810d2e020942500ca1ca483688fd130244220e5c1970696072c7898f171e221624341841f0c1e0f2478d856307a61c5c98e8f0b0fa23c542b5883398a6472c62c47d183263e646f78f0d194e3c221e4cf1708821a0c2c4860f083e019462f93e707be21e4416972d07f63c340028ca726ce3c220e5c0450696072c7ad8f63088201942389481301e3da4793856b09e6107c1e441cb808a0d2c4a88471039615ac41987d11ebd20ce2388589083e4674661882d106645bca5195311e55072e23881cb00ca52047b685890ac6247a0e5c1cb0abe3d624a8cf5700ca162420f83fb105a44e441c9849285a52ecaed8f231ec2061c24d84f30ad6154a48fc4711986218c41984d522de528c7b643d7830a0f6c58a41cb9eae3d6426a81ca86970d2c0578f110ada3c6c20f860f11fa15644a881ab1e2a15845b2434b8c1e23f42e7855909a60d2ca588f211eb21114b348f5e869702bc0d594b129761ed43e793651e4a15b47958561083e2d92144d5d102f2247a13bc41f275908462af81cb8b12218a0cbc19704ee084414481cb1d9e3a2c7568ecb04f24cec3d792171d5a3b3c9448ed283970a241088277032e072c7498eb525263b820e5c277051208440cb858903963a1c747827931fe1ebc90b93611d2d072e2c4834b04f247dca8c87af0fda487c90b951708da11cc66b8cdb07be08fc127912f144a481c341935907ae420c0e58449057a17f4b60877b17550d2e1a58eb0851332bc108c277032e55c424d821105120d3ca5595f5073743a46e090e2851355c424d8ec3073609cca5580a90f5e485c144900f1b824042144c537051243846f0936121d914de8448dc1210d0e6eb0e8ec3015e09cca5595f50cb257bcb4a87af0f4e1eb4536921f226a1f841cd89cf20210e6e1cd8537138243b229bd3ed2c1241621cdd08927da40da108d5710936065c13b821129560e6c29b902b1b82409229bc53704d61accbea91088d6709ac90d87af0fda4dac3944537a13a4d2c9fc439ba9565874afa86592d2a0e6c815977d1fd50e6eaa487a7108e55c424d839b04d65154bd3906d20ea111429b439ba7f25df481f4211832e09dcab8849b00de27a41ef961d295608441cd86b3232a408c36bd34f205d1ace7fa8dc11fed0e6e2c485b50c7e13ecafa856d0ce60b3c32c865f2d2a2bf498d86b3073649740be83512a321ebc90b8d87243e09e44c5978287373f84bbe8ff6842352ac2c4961d0b5e0e6c108951708da11cc13c91f72a321ebc3f68f490f26487c90b8279114e4d641eb9207047e1a0c0e585fd2b9a17bc36b96c08423162490d87af0f4e503c9c59217243e44e46dd8dbd213611cc236827326b21a0c222872929ca17ec2fe89552c4e018c108439bac3a57d432c96952a921ebc90f921700de27a42da82cf0b122bf498d86b30cbe19cc2b684fb0c7e0e6c13c925d1b0e5e0c0be8351131709e491a823f286e0a34ae6952b18f514de0c985610a6d0e6eb0e95f50cb25a54aa487af243e485c2c4938b08da01bc4f485b5059e2bf498d86b32832197c339856d09f662ec13985ad26b2471438785fb0bfa05f41a8839b2b9a08cc2f68b3126521bac01087c714d10e6e6e58dcf2d810d2e23892ce85bb064cb044289931636c213bc19704ee39840cb82771cb232bc1448e6484ef02bcab8849b05ba3c3c7a88f2f0b1652ac7a7844504da08fc3418f5504ee1584ad08f3d290646ac7a642ddaae2126cb0e82dd1e2e52ac7b4844526963d8cafa8f710cb21584b4a95b71e4d0b76c3783df015e0b7478594ab1e2a064c136823f1e361584ad08f130ada23f40d58b6c85bb1624ab8849b07be0b74a55834b04da0e6c7b0823f2b423db21cdc445069609b40c9934b047e1a0c7b385612b9a1fec3fc920d108e510c218853686973cd49a58f3285bb1624b0e85b500de27a405784fb295657d42b68673059e196432f969515fa06ac275931b23ce1acc16e834b1eda09b4a5883d316a20d64b328ac4869716240c98b6b16da2dc423686d9088a0f8c2b08d231e5609b4461939510f21fe43f385fb0bfa5b9c1eb96c085bb02bc0d58f351e7652c42b08b6c832f065c1a582dd1d9e0e6c93f8ecb13b34d3c769439b9d1609cc766925f1d3a242c47e8ebb1f323b2a16ed8ef07363a4c67389d91dce52a493f801d00ee3b84a0782c5243616042f287af243e3bbc16e92e903a6228a4ecc9d911fa3b8426a989b0aba3bba4ecd2511d490e6e1cd94a924fe015c4ec965d1d2e))) (q (ReplayFast.packedGroup 6 0x1354ad2885d2b7e1c3c9ab4823a96262642ad86892bea3c8c7b384e117d50d760a380490c061a24ac880db02ea532421d8e3327fe042415f8faf2b2a15d41ae915e8e3f1d041ed88e50a220d6638b86852c763102035c359010602bc0358e691cca55b4ab2860f1cca03347348175194e0d1472e968d0b265f348f18e6d07a64c142d58a4a8207051c0ba8ae7165d01ae03594b102063d8c7938f6909aa11144db89891ee1040e03594b102063c947b08def1ed9040e03594b1015e06ac081818111ca0f6c55e410380d652c405781ab0106040c2af83f730de0f7c50c8b6d089245fa2ddcf1d1bde3cea1fbd2c92a5e1a4cbc2410380d652c405781ab0106344c688811b1e66040c02383df12a2286434197d12c3a16ec5b7940508922d747b3406b810601ac7b18f690abe3134451957310ae3d6a035c083189a01ac7b080e3079609c439083f7050a0f6c3a08be487ef038c390827101b622b47ac85890d065cb4ac3887f050e208cb82926680d7020c62680af03260fdc2af8f9900d60a14ace8f2d0b260f7c51c8bf10d0611245fc406b81b601240e888ad00d63cfca188683083e28521fbc193010631340578f41079609c41fb828502060f7c5a892e117b90fde1388d0f01b6039c4568f5729761ed43db920d105e20f42c4917b0d06107c2fd85fd0c420fdcaed871f0db9313606d8147009202bc0ba91c296bb15841e98b5c96e3107c74f4359815e020c47e856d2caa02bc0d5856d091601240a395df112a572408783db11ce59aca5888e506b11f7e066845084ef09149bc87de8107020c34492ff04ee020c6269011202e2dc4c4c4c4d99fe020c34495f5189935e6c428c82989b020cc4c855b04ee00f43018d7924361e9c62690ed0876134caf68d878d121c3c38d89452a3d35e613b808321c22dc48734cff8106626413b8f4f1eaa2dc66268b7099b70334bd2427784ee020c63dc07b175302bc5b5c0cd227d09de13b8083127b1a2497f4929a7464f9c133882d127a457a13bc277010624a45b58ba91d1e3a442af819309aa571caa44ba9810662645d48c7b2a921eb43f087a7189a3fa48178cd78312262263dd0232efa3f9a5d4c0833132180c21d84f709ea2ea4269855b0082180c34495912a9257b43d787a70e1e487c62686351ad635f4817960304ce27047fb4ba9810662642ad8ba90c0610ec26986892b2235e481190292032064c4e5957131ee569480184b3097256543d382e52c9e3fd25d4c0830c0610ec02086892b222ea420580830c0610ec26986892bda1c3c64395bc975335e48118da304ce09aca768ff496d7065c0414929810609dc0cb892894e7457c539951e9253020cc4c855b1e2a3c4c78d819309aa2faa13bc0830d124bfc04186890c0609dc5b595f53132156c5d489290ab6020c30186892b22486c3d787a70f5a487c3f08c4d1c56443487a83d32ae263dc0e084b909660624343906507ae10ecaca82e5213631de13589c0989b156c301819318992ea63018ba90c063b7c90d81930f4e313648c95a496d709dc5b58082925311c4a07921b0b0224a43d64b6b8c061a2490d8b6b0f4d2ea648c989a84ef020c13b819718f611c40578083227e0334c4c855b0d12180c66b9139108e15947b68f590d0e0f4cab884b9096631dc6268c290bda0ec41ee832d1751335e238882d10ba330c4c6c98d0a1931ee04198990ab63d5c7b08f67032650e42698bebab4a2dc63ed82dc84ef020c0cb86890c0609dc5b5c41f27cd09de3ed882d04ee3d8416e8f66832f1a24afa408381062dac809834f032e12541a789d52bea438a5b5cb7101062dac80b860f0b9215647f19563201d2dc60cb8b6b010601ec057807711f600dc02c81350b922dc482790d7048a0624aad913701012dc609a8423282e51dc3d0905120b21f84596479b826a00dc02c88790f36186ca0b85e501012dae041819700b22dac8088f0f006a456c13982450d064bb43d387ab22721e7cb24969696d7065c01b805916d604d490d87ab0f3e4b025b5c197010601ec0578089121d273eb4c90e0921f3d3c4ea8f4c8107065c4878083139e1094122803b00b202143cd91390ad601ec0578077203a51d4aae84f31fd5273e0cb89cf0106243c0cb8425282e52543cd8f632f1649fc7ad4083921e065c041902b131700ec2128bea8107243c0cb80591316020a5b2c0590e51020e01d80831ed12cc6394910894d344240e1911080ef52a403b934d0b6a63bc253856b089614c4167865f0cb2155cc3085d3116a1ac40a684c90d8a133a0cec19d2d1527a62108f56939f01644c5c4252889243eb5e8196838704d40c996992866070a041c42501051e16a138e8d11f6597476a428da69e3baa0e5c0d3031224da0cbc19703960a341a7901321b611040328f51007a08b424ad2ff21d10a360cb81cb051a12543c288f1a1ae4d3c86f4785892a262c2b58273020202ac8f687af0f4e061c90f884f25fe19cc3c2934f0b924162462c8e525bd1e1689c9141050e09cc08090e720a2183cae683d309e62314aae88f10e8e17b448787849317125413991ed03264384499d34f21d9125624a95e511f6436224ac8fb04e6040447e9554851b3c3c14680af1e9661cc7a68441301e3c7c3418f4d1eaa0f4c38b931d1e5e242c0c2834b87b61d0458c428d9e963c3c30788fd0ab2) (q (ReplayFast.packedGroup 6 0x1246248836889474b64218861a87ef051402380410d120fdc2a8856b284e107c2b284f309451596aae95f88aa3011c34494270ac9128ea1284a31d490fde0a2804707ee020a248c56b091650ac6f485712e8a46c436088b523a90fde0a3841f00920fdc224935d2a921e9c3d588391062576cabe849b08d2133444a810e87ef051caa487a70f5620e441895db276e55f21b4c1470092122c2b697452cee2254231810e857f266c8af4145828a0afc5d4435d8c062d648af863516c65c4215fd2ff057e0c0435685c10cd10afe0a292ff2bea011c04182bf06ba435c86f90d907a6135450c435d808e57d497f83f73132156c0418147009202bc10d849121da414c2e78d8707a60d742698faf06d2038a248c06508820f94051819309aa50b449f91ec87ef019487090e705c3064ca1687b90fc2582215fd2ff2bea0f8c02082e1057e55243d387ad0fc262642ad92ff0c0602bc24891011312062482e835d0876038c2698c94857f02bc87a82bf21f6272c1ae90ba85c3180c20f8928828b011c0a283f705c237e46f596b519990b8617083f7808e0514041974b08d20fdc6fc8deb04e6365c8f643f7a71655243d391390b1215420a2c047028a0fdc4968ecf21b6108c251492d815e011c06697a511e2011c13983e52d6a3b2c05587a725fe124476643f7828a0fdc86d92ff015e011cafa90e30436415404190e900d6064c97491ec87ef011cafa814511e24bfc0a280472bea09cc1fb88c5125a183c9f387a7015524b63418273015647b43d78193242e038ca2f972c918b2aac87043f7808e02bc0a2808300d629b41fb4145828a0b8602380af019a5e9417088c50b7716ec2518ed8918b011c05780cd309a15960328441008208b46278ee685c302bc0669427309a0f8cb5e98ff1dae3b5424887a6828b020c02383e32bea051417090f72a921e9c24892ff21f90b860a292ff05c10f262c4814700920f24aa487a7271644d423484d1112a043c06780db2f6611569a79062879363fc3d7921f07910b8602480af05c201ac13995c30f5a1f843d391390f5e487c1f18455092227d40714491908e44e4bcd85f70ac9115687a90bb0d06064ca1683cb252e015c49642e1b1fe1ebc3d39217227244d4423827322f610ac2fb82bf0aca230482e42bfa0b65df487a41458082509c0a288a32a921e9c41c841f08aa506465b85cd186d051697f942700ca110402080af00d608b4248406b828e012406d806b02ea0afc0a282e12b2254e242bc1752992513a35bc4251da916ee2128ed88aa302bc7278e1a87ef020ca5d87b50f5254641fb8273020240da248cd0322110d0e87489c31d9d0b861a189df02d506be0bd8845035e1cc20d1c4692715067611e8006808f011c49e8491008f23140238f5112a23cf41e5819d0c1e156435b81810695067602389511e7a0f2cb2d8d071a123d44462856b010613cc47e85511e960674730824508461a0c15e955d0ff1067604181a30c1e341c68485511e963d4435b856b09e6067406d965b0092051c341931d2b0e3cbc14381d110ae16ec17496e30cd625a417091c1081125460238f51118a020c3a28f4d142e3c7c0c48950942f5ec4041490b87961c84aa248c5808e3d447a78193118a3cf48c58f4d11fa3c7c8c785611ea923160238f4f03263d4404180af118a06ac78f890b1e9a25466f78f54921715b44228f550e6e15845ae8a17200e5d1406648c5808e3d4447e8f4d12163cbc46286731eaa1c5c1e9931c918b02bc0418175068a5a3415f89df2a9e2b9c59791d28e8b122c2b8406ba99256b4260844a808f01ac49e80468b775644b718311265a1d140ef916d0461011e035969f008d049e0c088c4808f01ac0418a39008e39a479394ab028e06247ad94bb083e1edc3dc883d0fc23dc4aed849b2cee26247b1404780d628e4041812730de0f7c47d8047030256741428aec808f23ec5b794ab008e16ec0d48f208b7711040328d0103124d9c2dd801504da5282023cf33008e25420d4d5631ebd049e0358a39010615ac057804f11f62dbc0a38abd03020f6c0e883532b46049c0d44b6faaca399255ec3f7010528e6035808309e623f451c8e691ec615aca558f5b083e55744168f71275e158c79b81f511ed28e6041806b09e628e4c3783df2c96567414283db11ca2f7251cc06b015e020c47e97b114721d041ed88571cca03349828e6c90af0b3c279856b249a036cb89814710ad28e697f806a942b158c3408c5490af0ba428f455189e615acb8984a72f724d342a890b50b6a4ad2035c85718f601aa4c5c24515b1215e03588572d7a3da242bc98b00d5208e3cf92b089030f8c9a142bf82ea0afc21c91931f6206c4aa7830f02522b9c24092988a5f180c21d84d311ca2862035c06b09231a24057849123a50da630186892b22036c27b83691429124634495f5010602bc41183db11ca12440d594b103022af2248c6890c062394afa843b1f5e134cc4c855b028e0124ac880af01b613dc50a8a191a2a3d847b680e30e360da62848865104a28e4133836905a2043c248852f10ae565251cc68922be475ca8f4a19b132156c0c995a52631285627b80db057e4ffcaca873f10af15d431a4823b132156c34495f5015e0d74a5888231e4a3d847b684db13121f749328d870a11208e057835d296262642ad86891046) (ReplayFast.packedGroup 6 0x1ebc27b921f29d60af411f909a868705140238445068645649c484692d4a4c3c019822d014e01943d387ad2d5a1f8416e8edc868702bc0238145104650741a186b683e75a942469291283a55c4b0e98bb096607cc44c844a8d6f1f4481486b71fcd1f4601e87292436002c3d695e10fc20b748354343828a011ca0e80af08ce1f4449480cd227e0d0c77049298fa2011ca0e92912d4a19a423f848d204a44447188e2f253200f416e843b0fba13dc3d494eb2a4202a23e8c193088a011c1399369015647b43d387ad22721f84a1680570fa224a416e8ee4925363bcb5297ed08fe1234c7b95952535246e02c813524020204120903c91e33a449958ea2918b41c4995902e916b180cac883e0914f11a423f848d0a0e528c2698e4d12351f368f28a248c375a3ca5141779d223bac751856307a606243e6955a828b011ca0e814502ee13ec05781ab296205fc42b861b1e4a3c547b689b92ab5215e057951c8c37011cb5284690c3505de0a28047015e05dc7b08823880602220bbd41d015e208c06695cb02ed208e2018f231ece1ade16e88c30fb50d0e534902484ef33741a14145808e50740a286b710463c547b68e6707a600dc2b18059026a09dc0e248238326011c05780cd0c3611a49878053049e25c450889f702be431240cce6913aa3c5a35bc145008e4a44b52846908fe19a435b80471ed2345c68a8f6d2946431443284f7242e53ac9448f348d6f011cb5284690c360512334c04d2c3e4d44acd461b8abe13540c994810a0e019442e88672d5a1f8c4c48f5e828b011c23381451ec2011ca0e817686874db47704177832611147898f671cca158409a9188828b011c2018f61008e5a94246847f0806011c4b78d131a22051418d94eb182105160c98f671eae5824a1994ba810752ec3da87cf2c7a5092035c2cf0895011e057806b2d36011c0358083015e033489f814521d211141a14145808e020c0a2806b015e033430d95cb227e19a40bb89328cd3273c59590e28c37572c89f8ecb0b772764767408380d6051402380af03de020c06695cb015e033489f852f0aa30104aa488230f5514be7708ee72b1255220f7d5810295020e0a2804700d602bc06695cb010663fc3d387ad22de513418f96ad03dd020eb5e806b015e0334ae58145008e020caa487a72d5a0a32041c0470082020c76f8273088a064cc52954d001a1fb48028eb1009e07444d8431f9dbe5df475041ef9dd6354c96c406b828a011c04194ab028e26d4ab8849b094a01ac0f7831f079257d41cd85bb0c350f26344834e863f07bc03581452ae2126c04197d1046652ac057942b02060514023831f1b82038c61b868721d90c7e871852f21c107be03581452ae2126c04197d1046652ac02380af079229b40d5831f04e602ac3d787a7104a44d40f7961d2fa2051c024848b2bea15b4c0995df0cc2197c1ed889523c20cd4087968317b2033c26983c302a60ce48228c6920b10c7e0a28083008e01acab8849b0792020c0a298f731de55c4252831f093652ac02385511b8224ca2a8cb6701050f26be88233295602bca15810303df0f246e081ef01c50f2685881ef8d0630da035c083028a26d4ab881472956011c03581ef0aa20f2430dc1810b4b02bc0d583db11ca0d4c22484b92b090f260238041028a020c0f797d100d615441e480a70f5a1f84ab884a5295616ecab8849b295637042d245bb8d12180c44294392a3e18d427c8283281116968368cd7222d1546ab884a52fa208ccc7798f72bea0c7c3398689092330dc45143c9a95602bc0d58491221a419488483d30d0e062434483c8892302bc0d581932efa419c835868907a61a1c1e4cb61287263144c7431f8ada604c398884483df011c0a2808300d60c7caa487af243e051cbe881af00de26cc0e380490b4a036cab8849b295608ccc778dc101c6229c1378c3703a619cc88b90a703de50e218fc1472fa206bca15823329560c7c88680e30d0e30da18fc1472fa206bca15852f1146272c88841af81b6012442b406b828a58742d795710936020cbe88233028e52ac02381af04e663fc3d787a7242e487c3c99135108e01ac341858922f6481c15e92cf0bde10ac21886b9063e1dd423486e70dd21344450855b10320cecaea910d2c2e41c2035c9b5317663bcb0e98f700de5f440a380490b4a01ac32c8449092101ae03780490b4a02bcbe88233295601acc7f87af243e09cc34183c88923036c21d9595216a0ba412641afaae21294be8823331de63dc02495f50ada19cc0d782732b861ebc90f83c991ca0af20a2c1450d120f241a780470922154447885bb2d6a27622ddd6b51d95154605780890923011c1e481450d120d3c0578083092223c42a885bb269e555a2ddc083008e051434483c9069e02bc24885510b9209cc478934f155643b22a8c04707920514344834f015e020c24888f104e6040482885c911890fde0028434879305141fb80470d12020c1e485510b76506cb5e86b70acb4d3c76e4551828a02bc023808307ee02241e4c689015e12441e4910521ee55241e985630f5e1eb441287e103820b740c3818921fa417c279943b23260ce4936960f11450f2605786890922051c0248041079216242b5844929fa5e5c9ae86ef04e657bc96787af08d2485c087917b112a0c9c2fb84cd049a10ec09584f518c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x419c3da93d70f52502c81d40b5888e04dc05980ff007a02bca1280d31432435c02c829124123b548999291133e383487a40b3826e03fc01e80e70166070c05a82e12646100cba192db172e02a2170d4d721b502d607f80b3016a070c01e80af10464364c5087b50f521f3c054949704de51820e1c29112b502d60598291015e208cafa895b01fe039ca6b85d9069d02ce05980b501fe43ca05ac0af104502ce07f80b321ba26e420190ff03863b6a059c03d015e1104032942505c219543d39139016a02cc14381870ad239148758e4920de121c2b6840309da48f41a685210802033440684528ad302bc2738569249a112c167882314d21bd232ac03d015e46d4054826b0caa208c37ac5d921dd1956875932321490fe62ec868a81ff486c3d687e10f4e44e41f98047007a195455583f908e21bd407f910f21f2442ca1286090a3a41a207fc3f3008e486c3d391390f5a1f8432a8aab07f211a437a8929050e1ebc412803d13625094a5d818711b24454839814b0a6237a4be5923d01fe1cf246cc5d911b241bc1e58abc91b346842ec90a520de09ac2768abd11b228421fcc65524361eb43f087a722720fcc02383f90deb064cb0494bb220d0fe637a921b0f5620c401e83f915560fcc0238655083e26c64d891028deb486c3d58831007a0fe4555865507e6011c20f91030dea569a55ed115128e038a555d42707e6011c32a921b0f5a1f8455590ff032658248834aab87e6011c32a8e211c3e185401e80af14d259749044a69807a57d427385310ce64a9421d91e70bee37a438792309253195490d87a722721ebc90b83f3008e00f4057914129ca43fc494910304e6597490495f509ce19cc21d85f722ed24a690d87a7227245041f980470caa539487f86f58c12176428e9061265643e232ad21b0f4e44e4271818722ba002c89d98a1223e4d1c3d7888f31221bd4989909520be43f42b584f30aaa1d1c33e8291088e32a432a88a30bee329a37ac3f3008e02bc30486f52126147481c46f581ce468413f8c7d12521bd482e85d920b51bd630496050a3a44f40258ed684770764412921f1c2e038c11d83cb1b5e56e437a4a398abe13540c994012691286601e9422942f11fcbfe4a13a69a52a4c3585588307588c66f89f52d56058c0c14a11a93a0d821a6c6950d4a0d3461a41e385aa078a4fad62306c244b24efc0af27c1273e97f82cf130e263a4e1c053295926fe95b90e4937357d42738487264610046f486c9235a10ea4d8c5d921fd1b9601286e508c6479cae8857b0835078e0f198d7000d263e30485d318a22e741c9c48d0801075633f8a1281c36084140860908fe261c0ea9391291603840eb950a83ab0a04304848d0e5e231c1c981d5317a0bba4a0d30f163a10021ffc02107fe231c4a0498785021824b558c5d127525a6c6594ea92a3377c09b8ee292974bec02998cb23f924feb48841f129524b68d0827f24264f7420d4929aa921eac3e0803d08e2503ca3280f092371624c6a48c5ae8e447a1afc35f15c109e613c858b199602a2453d85524564c8244cd7f12456615242bc4d32c7235aa413c26f249d1f461bc92f302fd1b5e19c982685e30bc421b4669847a00e43cf87eb29a5104e21696c2881f4e842cf80530a4a09fc0e8861b274d019e209840f00ce315a320c2b50c820af232dc3d307961c8a30dc04f0cb601c44f14145a18a051422a83478c1e0d1a22ad14303ae4d4a1a3c25f24a60a141a38345263d0d0e987840109a2132400e8f430d8647ac92182fb316106a630795a92c8648da0a2d0c50c1e4c3c200802123323d0c12f925329f613e209bc047028a4bfc1678137015e052c06696a5091a11fc2b581cb11e6208ca0e84692522160433998992b0214c4a7581a90686417c80e932b21ed0d0e4df827301521ebc90b861d086254ccbd3845520b506a602381a90686086c7f59075218a158c9bb4343a0ce261c84e41a9888219cc139810101561ebc3d69217243e45bc30e843103524d3c2839437208506a683589c12075020e0c48082826f0514057814b019a051409b8047283a5a9423f92ff059e15ac24681cb015e23cc23492910b0252acc4c8531266e0d0c79081a91eb50d0e220806506863c9c251d80f1e2d0d0e1a18189301e37bc78d4343aa523c740f9c26d0c3504de0a2814b015e04dc06641cb89e6493428f4137808e051497f82cf283a5a94a55840308fe12347ab8f131a26147c7918137039505de19c8826828b011c0a2941d068607cc25188c50ac61b5c01e921b0cd21e9c3d58469227244d43cf96a5261e05dc029891a8daf55847f44669808e04dcabb44a383e60d0c0a28047283a02bc33480cd227e113c22682cf0ab6128c81591171dce1ade09a83d3255d128ea0e86d724361ebc3d6921722de229c987840100a616042518eeb1c02429a334c047283a4a44b52866908d211fc24686b72056445c7218e410ac64a6448c95768d6f55a402396a5091a11fc23492910b021ebc3d6921722de528c7258e4d114e09cc94c855b0876112c27b867329d64d64853842b286d07ce1a18145015e011c411941d204644341e9803d0d6e06ac0bf90650312509442b81f321e91ade41186b7019a3b7c89f844f221219cc13992ec8d6f4434a0e90231c5638b494896a50cd211fc2469109253209cc8da86850876) (q (ReplayFast.packedGroup 6 0x43ac6e090e4836703ac07381b31082162488a41b383262b1455f85e1158d06c6994882a831b02ccb0e9185246d03c605980af2c3a4f5c023922881d702ccb0e80af0c7e48a405994ab016618fc175807b007a03ac95b806281d702ccb0e80af2452486c3d391390166111c3d7888f22ba002cb0e85af05223874271913b015e618c0e880eb279657d4b4a86732c6503ae90d87ab10621f04025803d08e2330c078858105a2083c13380ea81df09ccc0440eb8166486c3d587c1009601bc075812f01fe026a075c04b01660184b0e857500de588c01e80ef04ce083c16889bb01d503be01e80b300c258742ba85b901de03fe119867d2c2503be025806f2c46214c1058de3004501860599623007a0634030921b0f4e1eac89c87c1106206c4037961d223a16fc12182f301fe012c04d812f097603bc0d993cb0736081c16880eb019e077a1cdc62f089506ce6f1933e81df11c4661924101dd03fe059806103625874a9e82430b7e0c1417c921b0f561f043d3913901220f741cd8471052245742718c03001606cc07f439ba4361e9c89c98910687628484d431f969a2e640db8b8485e7246c030427b8c2a1a2a121d5f50ce606c403082430d1602cc0578291195254540714243a4361e9c89c98a0836301841178091015e06c40448213845e024490d87a72272039c1098243030a09ecc508ede84f702bc23880cd1405090e2fb989124361e9c121831f194e3ac2121c0b301ce5ab44788ca71d65084e90d87a70f620f8c22380b30146213426982132d5a337c773421399be3b820d8d21b0f4e44e43d792170f620f8c2fc8c1b09a606c433a98090b1248bc13d940f1d623afc18f8edf2ba60a1ca7241b1abea15b429086730e1e6232030c06104ee08bc9898062832309dc01e89be831b523c20c406381660d3c76795f52ae2126c1cd40618166063402b841b0b7e0c143ac830b015e06c417c8419094a126ca9e911d243a0184031800b045e024413b98ef08160f740c88dc10426439c2b685e905221ccc8998b2120b1084e0c9874905222d520c8cdf51be243b414883d318022d4c5be8191084d0636059830b045e09dc20580af0686587488e953d0b7e084c17c830507ba06c43948df51be243b414883d318022d4c5be8427031a06460c8824305e50d0e3948ecc845f00f45cb80a6830744e49a34091816609dc073818300f60d0c1858515223a16fc17c822f029a1064ab784a5096602448c8813500b20b84a224515816609dc0c18343061611a402c803d1912105cb5b849b096e12d404885152f8663ac1cd451580f632ba1a1c07b01ce02bc3558697011212620c1c0b3088e039c0c195710832105c00e805700f228642df98012bd25a543948ea2830702cc25284ab096612dc25a8343012302cc057844d08960334b0e82cf04ee63bc07380912a7a16fc17c830503620f741a98183091217a2048d61d00de113434b857b0aea1264b4a8afd0f061454048882a868712cc8964277816602bc04982eb04ee12ccb2a42e185c22ac42f28a9285c317842f68a8e84ef02cc04984a705d6129424d98ef01ce02bc9878401003a106c90e93991b920be49fe882304ee04d4170859b26da47ac0bf8a7b14ea17b454142e181664c3c00e841b00a610041a192430ab6016409a803d014e51143d5879f010217ac2f689f284ef02cc9878053080263bc07380af104609dc76f82e126da23c213bc447016637047728277082b1584a7842779d423ac4c3b827685c33b9c76f8eb30cee3baa11dd45300fe2f320e1d62331de024c02989c3094a4c3c34a86a531965244a3d83f081ff00f49dc40b5908e44e42238a38816703fc01e80e7016a105405981c305c2029c3d3860922721474c5090d8816702cc0e1c1c3082902ce20a80b5007a154c05980a704761e9c89c934731423b5a059c0b3026e02d420a8553007a02bc87a920931424f5c3da90910f52502a11dd6a508d24a442c08137016a10542a9814f007a039c05780a727121ebc3d38e131c3244e414898d509c6457487e819127ae038484989cd0475154e057856b0296285c27992ff249a033416792910f225a9220ac0b5026e02cc07f803d015e029c3d79217082a43747108e1f0aa6052c50b851d25fe03342fb93a90ce64a44881858104e618722a9d0ff2b4e5634add4415807a029c3d39139016a04dc07f80af088201948a094bb045a0a1c0c384150c2a154c2aa93d71c92429455e945711da04d47744553a97a43aa20ac03d0ad2029c3d391392976061c41c844100ca08b43d79217026e02d407f865521d643bc2b584f304e6154caae849b082a13cc34185cb0c3a17dc21d4655807a029c3d391392976061c2208065045a02bc2aa91150aef4d3c88c45558ad6052c28e92ff09e65cbc06682cf0aaa4a44b5287030aee4e422b4c0b5026e02cc07f80af21ca38d471b90f900ca15a461381932216052c27980cd29225a922b4c0e7015e4f5c9938609134a14744c2910a816b04dc059803d016a571405a813701fe00f405780a726561e9c82b8da920c236ac89c8441297655e40a592ff0a6203343398da513865a94839904108d2524426994372aed02d601e80b5014e4cac3d3913901fe00f49a3911f31423a7c6cd904f1b3a417494896a5256e11fc5ce905e816b02cc07f803d016a416c82892b7223e) (ReplayFast.packedGroup 6 0x8b433f81d521d2460c4a69088811f08cc0488447010602bc116822f048650ac245808f2e8a0bcc97f90ed14da038c148867f04ed0bce1198447015e19cc8f08de914da038c148827784de53a2121c22d045e112c3398233012204dc04182432956024409b80af0c1206cc28e8277210e435c135887a84ef02448c19085043640da121c0af312230dc8448bd501c508be041834f092908b611988070121040609b80af0ad643846f98df721b243b4499821b0cfe43a461b905327c2038a048c137010601840488101283a4a444cf902d1b1236145ce41018122185409b808321d652ac86e81010dea4392080c21b297a415a048c13701060184057809121d643bc80a94ab04e643740809057285613cc06d810323da439485b818701560f2c3908173262e1eba048c13701060184a0e96a5205a36246c29031295609cca48901f020213cc04841b397aa537a041c52b036604dc03080af010608b4133826b04de08bc201856d1ada35bc8098ff100960dd49e391f2845f04dc030822f2d4a11a49c49025308a3fd2117c19300c24054809900f1fe23ffcc5096050f6a4e947f1422d80c606cc041813700c208b41179389015611a43d396a5016a4052117c137204a403c813984505d63fd480c867d047e21ea116c083026e0184201901520260a44116890528063f8a116c061026e100c80a8291032611147ff83cb042719f4b314083832604dc222941d042643bc04190b704de08b4872942b20ae13844db977921e5020ea0e813704564394116826b010508b60c980ab23da1e9cb5690dc8427628410987b4845715b404742138f5250740c9964f0156099c13782131bf637e484588a3031a5b4482a93a521c5084e13787a92c9e50740a38049026e02bc0419079041746840b28c7d11cd020ea0e8137015e54545ea8103210a40dc270808283671114031861504e6064caa6888f0366082c148880731aa173470e420ba83a064c09b91ed21ba55c424d8dc124d243920ead7d11b9258720d9c615026e01840d98e11202906ce0c98615026e018c17592912d4a100c2c0846931aa4e2461341b19fe6329c7f2419184ce371c6e1818da67a25b20b2d1a103a21c1c018822b054503c62c084250a9d018e03180f1172e05920b4c8090d6105968f780f08277135492b40f180c603c409d816502d233846718ee71dd60a4433f8609251e038c140896d22763a8a0b4c13b01e20104031977d01d632bc7508ee11dca272c75f8cd919ba18fc4ef416581e2010403180611d22018405781648277018c48d80f180c6111c07886150bf204eca0e8ecd126a50740518001001250b49da87b51d3a204cc34980a827703c403180611d164adcc6a803326a903c6031806101e23a4c09d8e8a82cb02240758e8e827701849eb98911d0d03c6031941d1d9a3b4c3a48447015e064c2b080891d961354075853b000252ca059d41d1d25023e39c884480c7018c02c808f088a00d4116408f80c604dc047855121d5023e0318137011d0246a0e8fec811f00d402c8061283a04ec116902c80c704dc0308e95283a3b44774977d00c63a9cc348ee280c7018474a941d1da2010422280a7045a1e9c03296ad1db5018605780610112018c059813700c2024404784a701e2024c76840f1826e023c90d87a7227202cca548057226a48042b5809100c6018401e844704ee50848f48e9c811f0244031813700c200f404782771d963b34075c0a7016a1e9a047c063016604dc030808e8123018405780cd029604dc90d87a70166018c0488061007a2544b5680e7015e14bca068ee8812304dc03080af0c2a0224b4d8091042604dc0488277015e0184059969b0112018c01e8ecb138a3b32048c0af00c202ccb4d808900c604dc047c03d1dc62714774406380c202bcb4d806316ca04dc09a8059007a08bc05394450f5610943cf90eb01024f5c12090a480c704dc5b2921b0f4e44e403080af019a572c031808f268e15dc885408f815e0184b4d4063815e018406695cb16ca486c3d687e1026a01640a58b31165a445a030c137016652ac07895f50d1602cc031921b0f5a1f843d78793243e0bac07880eb2c3a16bcab8806f01ce02bcafa856d2b9619cc04880610af65a543c19515011e05f42d2409182ca09ac11f95cd0122064c88c4165a14a0b7485640918b1e4e2c2f784690dce134409781bd03761e04472890520ed018e05982eb01e203ac03190eb211a064c13589852372003482b8db12d2a182487740638166018c078961d00de039c057856d2b96024403086970af615d4b4a81ab0f06023c268900706a623fc0be406381660bac075807b007a018cc3b94c681e302cca5582eb02ca05a410580f10322438a0b4c165016652ac075921b0f4e44e40b48343213d05a63598165016652ac075910b3122426a0b2c0b3295603acab8849b1b82059410592932149059601e80a70f5e487c059957109363704a5582eb01d60594162940f02d2429c2ee85e50522388a0b4c0b329560bac9498165816655c424d80eb312214da078c0b329560bac10580af2a2a42c4873829103a903ae09b80b32c3a03c4025806f2ae203ac2bd911d013612ec89640eb8166588c025806f0062039c3c180f101d6587457e851d2d2a05840b48165031a06c488e82490d2e082c8f581b2841702cc17595710936))) (q (ReplayFast.packedGroup 6 0x587403795711eda3d3c252856307a602c479294711aee3c54238841907522b04ab784b316790ea660483a8883304ec023831705ba0a441738e6706863d647b6856307a602c479294711e2a0bac7a7961d015e484ca8a8f351322038a1d4ca432936291a1a1c0471a2e02bca52911f083e1ed47a787e9283a4f5c94896a51e2a3cd42c080e113410b9e023813b062e0b749a387b7107a1ed44108d171a2a02bc60a95131e9e3d64a0e93d71e2a3cd47b686a705ce038a18bc56b05ba02bc97f969b059e52ac30485310a3a23cc6d28317008e3d7c790856307a60a440584317808e0a44a52841f1eaa3c7c2b194f4846b539c948421d88922f3207fc0471eaa39843a480fe82ab093c4b88bb51086477cb8c8bb117661dd45c4413b85ba111c0c9813b05ba055429e851082ab064c2af84d505ba111c27d8047015e0d44c1083171a52348c6938291314235c49f087b50f761ee479587cf10da525cbd981550162601c29d8f1b002a002c06a80d70dee0ea41e88bd5103a3cec3e488590fca5c8c24f82350b66087218bc19305ba111c09dc13b10e21ef4c5042f38cfe552a16ec047015e0bcc7b5855f03260c5c73582dd29763d74ab995151e8d0c5e16e969885e7182402380af0ad6147421d8f2909a65954023818929563d747b98441136e262216ec0470f721f8416e8f7285cf03844a04277910e620a121c5892f1908be121800f088e08bc121c4db0bf2111ca718c1b00161f5cbd942018402003c117c01726cd08b6440939f0d61086e21083fa84030624469916283d3222441d40ff80b20a44b1240e5815644c4abf4083a3de018e8e78988808f011c031806d815e5a6a030d49f0275011e041806d00820fcc023806101ca03fc0f482011ff6509413586091fda368c28e902c84030fcc0238061015e0c5c89d826b13524c9c7f041e983d203fc041806d07e6011c030901f295655c4816903509365df46e089cb1fda409c482900883d303fc072808300da0fcc0238061015e62447f994ab2a2a3fdc7fe89cb1fdd05a6bff810c81ff020c03683f3008e03fc0b2c147009215b424581652f7e5f44b0e81538d2e447207fc08300da0fcc023819100da03940a980830c120fcc02380af2a9203fc08181e9212e09ac0b441e9a276624481c4191a9565f44b0e8cdf28e260dc88e40ff80da55243d3913902a6020c30480e5134605a48ae805701fe46a20b4c7a722721ebc3f683f3008e425c8a9800d040250b4830851d21fd054e041860901ca01b402083f3008e110403281530a3a552446294210f56064c4188cd1214905962ec836882a72314c72804107e6011ca1290408203068c08740eb81d64fcc358872f0c6903ae17386d481cb020c03683f3008e02bc048c04b0c1205948f991a1022616742cb870705460c345fe843a811f15ac48a8168810702440478083028e01b41f9804704d609cc974913b01ca40fca9781d5118a417a072d4c903210246047808300da0a4418b95c30f5e1e9c90f913922ba138c02b91a90466201c15b867f220a46a4119880707e6011ca559471032644ec836408f810601b4047804107e6011c135827325d242a49a2952f20e60754a129102811f01b40418049011e024408095c30f5620c41f9804701d60392080c3f3008e0184bbe8da3314a44ac4ac909681d70244036808f010615acae187a700820fcc02380eb2206509420f953120e503aeae187ab10621e9c89a91390f5e485c1f980472ebe162484b946b0d06481c8bd84690e1e10ac6f490f911825cb483093452181039687f975f2229024603695c30f4e44d404783f3008e07a4041804900c202bcbe8806f295658740ea9571044a126ca3896230b7e562c0d595790ade1624a358031019e0244723906f240e12a40a940918b1251ac5a882332b861ebc90f83f3008e0184bbe8dc1208207dc34192072b9a2d5c61b89550e49023e03683f3008e07649238083028e012403683f3008e018411f95c328d644bc3d787a70f5611a400682010fda20c4c52800705a2043c06d906f29563344895408380da0fcc023804100c2020cc7795712956126c04790311b0a40b4bbe8dc11fda409c276856d2bea2bf495286730bee184c8f395092461023e03680832c3a16bc048844700820184148808f283e03ac8124091888e01b4041961d0b5e0184afa86730522023ca0f977d31423fac3dd9695111e58ca047d8ff11223872041c06d07e6011c03080832062509c80f40838082018446292b7203901b603696a5091a11fc9488581283a100c048808300c26354047941f204a40ac6c08d7f203a086c08b8fea811f01b4a0e809125225a94201804d026e020c030984505d6023c4d480e52756447a072d41d203635cc6ba898e811f507409b80af2c3611fc0709327061e0bf436f817f01ca2674564406d8122111c09b808300c202bc03690111ada35bc1488e11295615ac225900d202e19cc88f83d30b621eecac3888f04d609bc3298ff11ffe17dc02591f33196174cb01406d811e46a40368057004e024409b80af22ba1eec44781011b5a08bc116826704d609bc12181b320f1090e3048263318e097a116d3ab22b9040604791a900ae02448ae87b50f52051c473804901060404ab4822e820304dc057964f02ca4222047c091026e020c0578233011e15ac2b690ed0202) (q (ReplayFast.packedGroup 6 0x50b43da882f07ee2494022878e831348f41a28dd303124a1a1fbc065285a1edc3cf8037257d0ef61d480af2b960334ab883bd07ee049445683a92bea572c0578823019a0ef41fb8193016e17e4b0e85af0ce651f40238f1f016e011c9078f1c8833034c89943f7815e0ea4ae580cd2ae21294b0e85af2bea0b3cc77856d026e5a542bd89eb223a05e427680af019a0b3c3398445016e185444086130912148438793250d9a56bcace90d3016d0ef605783a92b960334ab884a52c3a01ecafa82cf0ce663bc2b68445016e04dc30a806d008e24940c983bd09da5a542bd89eb223a05e47a383cb04e2598c14388810c2612242908f7307b64c942b08b87185e0fd447b43bd845e011c05b813700da02bc1d495cb019a01ec49280452ae23ca4092949711861f4c3f387b9115a50b4a178f3881ff02dc09b80471ea617e407f43a980da011c09b8f6505ce3d9a1cdc77b18b50dae2708742845f011c09b8f1905ce3c6a109c4390c0a181c312977a816f02dc1d44165861e0bf40a68808816f059410980b7045e0764036804705220dac7a093f5079658fc732867d2956561c7ab436b8bb2084e0b280b70426038c28882e7b1420a4420c421382ca0a44223822f00da011c13483cb04263d847b6867f2b0e598c7ac96152961084e1e5822f04d2059414884470326084a0b2c0b7026e08bc0368047015e3d947a3856d104609a41e58f5302ca284c1ed8f731ed615842c78bdb073630ba0b2c047026e02bc0368f6510463d4c05b8f47045e3d7403282e71ed650b43da87b70fd21e7c8ab8e6b02ca163c1b58f1885cf04dc03680470bb23d9205bc13700da011c05b8f650456241478c8f2901a60b9c7ae84352c590b9e09b804700da3d940579515011102de0368047052202dc2b5856d1ece3d8433f83bc816f02dc09b80af089a545406640b7852208bc0368047016e3d5c88f87bb243e3d9c1e9867f047e0aea05bc291088e011c0578823045624142ec94b1016e1ed43db87cf107a4bac33982e707ee3caca4b8f1a85cf011c7ac96291e9d08be173822e8883479c49391e72c064fa2213c6a50c224e0220cc67f07ed0b9e17383a9826e1a2c1d443f78f7221b43dd888f088e1d242b081932fb64b8a1d4c04700da57d47b142e780da011c09b93d705ce3d949c18f4d075219cc7b38c151cca0ef47b094ab30723d5a1dec3d30e9253942b087bb243e223c42782bb0bae195a1d4c06d008e4f5c1738f4d270604dc03680471eca305473292ff1ec253943dd87b7111e20f4b148f572c3a16bc32b8f668687012c2b6961d00de55c4c77962302a61e0c167856d09da574439680310c0e1b94290415380de122c0a391a902a65efa18bc6ab0d2e165cbf7430d8c1209fc8cf811303a2253a173c137015e182413f919f022655641db922918fa0a8c4a4830d05f24cc42ce931b0a1508be0368047045e3cdc2ec8f32845f011c79b8f35008e064c09b8f3900da3cccc5087b50f721f3c3f0822f1e16525c78e89051e5a265479d422f808e04dc79c98a10f7221b40368f3330d23c74aaf8f3a83d31d242b08c3883ab13ec28885630e3d03b609a80ec83130ef4a5a82a2822f13c4381843a816b107c0f4969081631d242ae8bcd145e028e2248bb480db028c0c48117016a01b4058813709f6011c1178f5d295655c4ac78f6b09365ab49a593730fce3c64006800103aa4014a978f3885bb1354408422f80da08bca55961d0b5e02d433a85f9014606240239507181a200ca3e8f3501c63c94121d5d30cca329a117c0b50146062408b80b1026e011ca838f59040315ac89640a3822e02d40368137008e5a94175847f091a3d746858d0d181a200c0518f3112ba3cfa0c4c11700da04dc0238f4b1ea652acab88f4f0936157c6b84117816a51e408b41838ac61c5c4194117808e04dc0c18f6b0ad6045c7a9841f016a1624341818909e6557443c882d2e5a4eb47a397b11e31062608b8047026e3d4c20f80b50b123ca426d81893092260c49b4183822e011c05881371ea6107c05a858900da13ec057852b294e3c64ac78183105a040c1fd83f71e51045e032806d026e011cb5284690402045ca408f6a822f011c09b941d04023c640368d211a3e5a94246847f00ca1104c0781171e510806a3c80b580da02c40238d1b1a3208047b494ab1eb601941178f512d4a02d423f848d022e3c9a117c047016201b41008f6929563d6c09b98391edd080602380b100da157c09b8f6f314235c43db849b107a55c47ad80652d223d44b5284692901060e0c98445026e011c89c8847285a52ec69f8057295e3d7209dc243230e45e2051c047045e3c82036c06d0276028c058813709f6011c16e96bd1ea6243c0c184470bf20a441008f0f235e596c9a28f1e85bb01b409d80a3026e011c7358e612a0e399a0c1c0472c7e3d4a09dc0a3016204dc0238f6f1cd230547a840a3816204dc023941d01463dbc7348f1702766174a1a413b8162011c051941d10323da205ac047016204dc7b78447283a128a051c0a3008e04dc735806d008e04dca0e8f1913aa3daa051c0af2d3617e4a0e80470146399c78a8f6d03061e6a051d41d026e011c05184d5016a3964c5388150936024c78840b5816a217402389d5315239b2058c13705ba04ec18b8047052213ec057867d05ce399c1a18f5905d6) (ReplayFast.packedGroup 6 0x15060238fb68a7b011c7e54537808e3f6a297c0471cdd14560238ef689e7011c7d244e5808e3e8a271c0471f4d12a60238f9c8947011c7cf4495808e3f7223dc0471d05118e0238fb8888f011c7d04445808e32ca21bc0471aa110b60238d608833011c6b243f7808e352a1e7c0471a790ef60238d4c8753011c6a14375808e34da1b5c04719f50d360238d6285cf011c6af42d5847e19f415e42918abe5da213dc281128e420405e89f8849319fc4bc422f869a1d4a0e9c2732d0218820c9c43f20fd062633e80f282b31d242218561079d04feb7a982909ca202a09bc6690ff904ae85991ee81ff011423880f7a4364be43d387ab226a1f0421640ed88d611bc3cc40e5804e4f7a060c03701d902de55a875d156502be13980e480b32cec0bc83db11ca30e2003c0b7000e19e402c80c1015e190c02580f71a26402a07bc0af0182012c034926f050e032c33c961104660262060c0471dfe011ca7798090b024a447dc40af8cf217e4060828724de02ba060c6790bf202bc060812b10a23cca060c58b047e374430e40af808e3e7c9178efe800f02dc33e805901fe001c7188f4524de438c14380af213a08fc15b87fb0f52570c7b140af81fe001c7188e2f01ed001e07f863f0c12001cc10828108f2637c06592a324de10ec04f80c1022602bca2883710dbe301471f40c18876032c95180c113f2048e0af817e8183032c034804922a1001e30480ff000e0304089400781fe19f4091926f050e001c799907d2b861ebc90f92cc800f49bc143858f047e0adc3fd87f90f521fa441c95c322a6001c7a0800d05aa5a4478997711ead048e07f867d0c1210ec091812b9b7e3d148434123a4de0a1c11f82b70ff61ea4951982502464a44b278f4c824749bc065863f230a587450485b12ede3d1486b40ff808e19f431f8d511f9e03fc7dc96a5252261147cf82eb1f86586c2d8937d01c23dfc0c293ef086e3eb207fc0471fa6011c31f8eff0082570c3d787ab243e20c407f8fad2a2a3f0c1f7841f1f3e0fec2c0894c81ff011c1e681d3057208fc14391a11f3d03ce11f8c36816f19f4732806d80ca3b842fc806d245e3ac2036c0651dc2016405587af242e45242c0806d25f63b2a036c0651dc20164c04406580b201b40328eb11cca593c3d7921f311e0af2032c04719b2337473d91a1081e39941438c9d1d95016602c806500db0f4c7724065855e019403680b701e503de025900a81e70f4c7b340b784ce0abc032826b016e0f4c85040b78c7e637c3048113016e030695196a3087502de1e280af88f6632cb02804b00d2074401891a10226182432180cb254610ec3a783bb1c7e119427c85410dbe297a032c04704ce18fc77f826f04e609ac7d68fcf1f3e545491491a117aa012c63e8fc306ea16c456d4059808e18fc02c80651dfe09bc139826b1f5a3f3c7cf95150a4a25347e18fb90b025b22032c06500db4a8c93795210c8601b497482731c625142036d5210c8649bc9518f631a2609c4a288f4080cb0194135806904ce032c951806d015e012c04a811f0c12074408986bf087600c40b38966815f4a8c0c38069019660d413398231b7e3d14c6f8609210e04fc21d809f21423fd426980af2076551c9b240afaf52057cbe2909a80db49bc1438069019660d4951806504d6099c119822105761824aac87fb08761f3c036824d280a0cd404f90a114aa297c3a48541213501b6304843b09a649bc11092a3030e012c12481d1022649243a7833902ce033c0ac8da080cb01a46888d131e8a032c951926f306a01941108609087601b4b718123249101b67a68c07049a501419a8a4f14963d9c8e5809f045101960348267019660d46898f451e9a49bc9518d1100ca28745148f6700da301c3048a25087618b442d809f168d01b602580f70f4a0252032c0690c7e032c937823f1e66012c04a962b1eae5d242d88a4d065e030202cc06d00b20aec1198e65008e01947708e7b19b23374137826b1d7e3ac4b0296d90c12103c0898ea11d1e10ec765833901a6134caa3815680b3016476f8e650ffe1f840328ee104de09ac75f8eb12c0a3a84bbc8ee480db01940368ee080b30194770805900db0a1c8d08eb104d6399202cc0471cf655ec76a85b1087e1fe442487fb0f520164329406584e6399202cc0471cf6336466e85f91dc2399491a95491d62103c765404780ca016405b813700da011c7b08f6501e652ac05740f380ca01b402c80471ec202dc09b8f651cca03cc2d7934d015f51e47ab4065abea02dc09b827a80b302bc05b8059270a02bc03d8065016e04ac33c941d01fd04ae09b8047283a3d4a057c065283a019405b8137008e0ea4c3480af1cc239ac1b58e5a815f01941d4848b0ada04dc0368047028e02bc492812b1e8e05eca1495c9108a53fc961412b808e02bc05b8137075201940c9844530d23ca427081472cee012429582710796463c46189b710f21fe4b9086830b12488c310802700de1c3c09584e92d0502be1d48065028e59dc0c9852b016e0a4427187bb111e43342d7961d08c650a41fb4065845e0ea42b683bd00ca1064057852b24e602dc09b804705ce34a47af88e90a2205e40c444198522106402382e71e5510d6022923a87ef02dc33c8291088a011cc5087bb243e223cb6e8e1d0b623cfa032c0b7026e01b40238f5d00ca)))) (q (q (ReplayFast.packedGroup 6 0x181434a86a5261e214c26a84690a0e217489a94972a361eda0c1c1f30c22038440c801706d619a40c186550cee1c5c2b189c3283a18342d1843b167213dc0bf418383e618442c482f10d4e0fcc0708819002e0dac3348183083e1d0ca5586050d0613542af886322c2214c08d874e85e310941f981f30c2216240c1c1f30c22038440c867703062852103c6cb29a107ce0f986ab002e0dac33482f10d12074413f81130b9e321c8af94ed1942081410342f185e219540f986ab0d12038440c801706d619a4217827f0226173c98185a322be53b419c8ca106fa1cd42c081ff0b2e580c3db8bfd08ba4aa40888852811b113c0f780cd011a26cc44244658c0610bc21d91e10b4607fcb0191d7133611842328b590dde55c48c684cc885f180c344951f03f618d2186d363158218d2178c1f30d5603844bf801683e7005c31f82f1002e4f5c32a81f30d4e00ec070881900be544c49f883b10a620bc027821b0b0218fc8f9801683e7005c31f809081c3005c070830d012207cc186c0e124d107ce353801701c207cc178c92d0e8507ce07086ab0cfa091400b93230caa1094a8985b1107e1e4ca86830c81c307cc66d81f30d4e1a2430880e10e86017c00b9323270a19520f9c8fb0ada03843a184fb11b2107c33b83d3002e0dac33486050ac223dc60e8b052bad0386070885311f6181433b81f30d4e0f4c2b0856d2a4e57444b287b683e7005c99195f50caa1a240f2c9290c210586344950281c323ec00b860501c21a9c47e87b7035619dc0c5856d2da20f6c5ae40e180f60222037c5230712148200bc51501c21a9c11e80170e86017c0378655283a214c09a81e50f421f840b08819165a19da0b0c06f0caa507442980e1019a052c30286a7026a145411e80170e86017c0f2879d0f9e525c23387b681c30584355806f0caa507442988d925221604b52847f091a11a428a804306d619a4070861104da452443c887d10fe44d43e0916f271a104c30288810a3a1eda070c1610d5601bc32a941d10a64a44b528403002e1d0c28a86692c3616c4070874f030a0bc20b0c06f0caa236494885812d4a11a400b85150cee07cc30880778d124bfcb0f406f80de206428a858f002e1d0c20f83f30ada01dc30883df2dda1aac30785590cee314c2b0860480ef01bc40c8515002e1d0c0cb83ef0d5501be28a858f002e1d0c20f83f319a20fbc41a86ab242e183c037868925fe1b4c03b8c5e80df145430892890ced005e28a806f0d4e005c32a84250482093c0668a1e813705d408640778d0e19da00bc82300ed004600b80112e4901de28a806f0d4e090440c8039283a026c308858b02c219dc340826d2e7201dc30241618d56617430284d50886058443e87eb072719d42c5826d200a10bc009907e82c31aac2c5826d2291026e03786a706d62154302867709aa157404d86ab0126110c3a4849b094a14d443587cf02aa5074429836b0cd212cc200949726da1eda04dc605283a214c1b586693132180ca5c85b512461edc1f083931ad101beab8806f0caa5a9460882eb09666262037c51500de214ca55860501be2064afa809b0d56110c08487b7082a19da084d5d10c121a2a04dc5150c0a037c40c856d0b1e0fcc04d83df0c1e574433b87b7035615840c58b6c81bf13542af89d681371a24c4c95f50ab6517440c406faae2129c28a806f0c225f4408480df020605d440c890b0e9d01be2f386ab2872179c35598993176012403795710976026c1268327096604340848161021d179e31f947102131edca5586050356062c4da961d2fa20894a558605280a093419a867707a62d7422485e6820701240a380db27fe042408193fa92531a0c12293852b6a225c02b970b0e85249e38b85630d0a25f459a838918fd24965408b2500fe2b722f4d5eb2719125e13997f889071b3c2414485862e125c242859d0bd106fea4b818b0ac206fa07bc04501ed248e2af94970316477248bd43d122d246e9c182b8808f011ca37490f808e50fa479c047257123c6023914691d3011c4d348d9808e250a462c0471245041602381049187011c69948c1808e34d2448c0471a8122260238d5a910f011c6ab487b808e3562438c0471ab921b60238d4690a7011c7794851808e3552426c0471f2d21260238e7e9087011c7404841808e3f3a41ec0471f1d066602381988527011c1494833808e3f1a410c0471f7920660238efe902b011c6a74813808e3512408c0471f0d20360238f82900f011c6964803808e3dfa3ffc0471f011fe60238f748fcf011c7bc47d7808e34aa3e9c0471a5d1f260238d308f7b011c7e447bb808e3eca3dcc0471f151ede0238ef48f6b011c7ca47a5808e39c23cdc0471f191e460238f888f1f011c7c8474f808e3be23a1c0471df91cce0238f7c8e53011c73c4725808e3f0a38fc0471a911c0e0238e7a8def011c73a46f5808e32d2372c0471f351b560238e728d7f011c7bb46b3808e34ea355c0471e091a9e0238e568cef011c7834669808e33f2332c0471f25195e0238fd28cab011c77d4653808e3dea321c0471f0918460238f028c0b011c78045ef808e3f5a2eec0471fbd175e0238fd08b9b011c7d545b3808e3ea22d2c0471f8115ee0238fbe8aef011c73b456f808e3f122b4c0471cf915560238fba8aa7011c7e64551808e3f522a7c0471fb1) (q (ReplayFast.packedGroup 6 0x61c06380650daa21249eb857680db0f4c34380e500da02ac26a8e55269e1c6c3d787ad08d2487c3f095cd0572582411f8287030e031c36a919b10921bdc9eb95ad0aee626c297406d80da1c0c76a95c11dc5042e055917126ad03962b48eeb1dae1a1c055807512f5022e99c8ee48047107c9fb941b008213fc75a80230ab615ac2b68ee71dde3b8426a94a71b323254aa98e931d4a600c4514023883e433c234841f27ee506c03284ff1d6a03941668e93009e5524a0c87ad0b1a16143f080231d4a036cc33808b2b5a042c7708ee7114604bc2af96348047010474995490f5620c4af187ad0fc233ac03582d11dc2008c77382f5004a033cb069667030e032414f891685eb3b84027810b025e2cb47774023aa921eb43f087a7226a013c02095e10abe062c0678a0515862bacb7b80b900450b46aa487a7107244d48678ce5008213eca2d8ee7087a2b94af082c700161be436e8410859b107c4c0921b1dc21e9c867913508d253fca2d95d12dfd03eea4b8ea481cb019427f841f28364fdc75a840b2832433c23482cd01ca061447e817c81cb228c1e592e92a921ebc90f85810082013c17a85c5254e0b44652833901ca03ec1ea9393292503ee02780fb10e6008c3a645c58292577217ac2332b9a3bba166c41f00ca13fca0d93f72da63ad2032c0650ad6033417a82cd089d01e620f807885eb107c9fb941b00820bd42d8975510921b542b4847b0e9248a413f81ed14c9019620f93f72836010403587df059a0bd42d8975510921b548d0922904fe11ec38382a300ca1bdc449826f079a2f7a032c41f27ee010416682f52eaa1b54a0d88490ce648a44a4827f0dea632c5ea852f13020194c76844085eb13fc42142cd883e506c34484ff109101e612293bf168601e2165cb5922bd01ae04d856b00d5026e35185c501360b3c17f82f5059a0b2cafa844b07ba156c68293df0d520bfc3ab82cf10a2204c1a683bd00821a6a351c5c501360b3ca0e95f5089e112c2ad86a301965a94428880721860ef2351d82901991a6e26a96532bd9171604d82cd05964f7c00b409b80d60bfc354875b059e0bd404d885105ce0d34164c3d307ba0bca04dc56d0ab60bfc354875b0d46171404d8e051c7613541648d911a490b2635182ff0d521d6c2e2809b1c0a394c221856d1c760b2434d8e510bf20c04692469b8e1e38142b68e3b0cfa34941f182cf014255243d787a7243e518c3238c8730423734b2c851086030284aa487b109010b2628c856d1c760b2433e8e51059e310cc1088e485930f8c167867913c25c943d395491a49026e2b6855b059e0c0417f82f506060b241e983dd05e637fc71a84d50d4a1a6c2388d852e9633bc01d8d1f1b324abc64a979d025e026c6f2469b9c6a37fc1e982cf185630a43af869a8d4b38d46ff855b059e12fc1ec870f0d37364468f45c585fe1aa43ad82cf0d5a0c047228e4b0a3219fc1e9869b185212cc25f8a87185a31ac2e28e15081a30f234dc56d0d4637cc28c8e4b1c8a19fc1e9869b08d25d2c670842525651a6e6f98e2b059e1a6c35784991afa11c461446a38ada156c17f86a90eb60bd43518f45283a0f743528d7d1c96338435b8d148d4b1a9471d8d2519ea363486a813508d24c3c20080530b02591c6e646a5859e0f4c1798d1f19de361433bc135255d19a6823948a8cab160494888f08c231ef489484a8877f0efc0ed4605877e031a05bc0b7156d179e5e68bc90eba2f2a28acb07200e2742282c0071dc512ee2a98657132620f2253c47128da21843cf87c100850ac61228a5116ee0ac45c44435b1b649da1b5c42100f10d2e5ca876117250bc62128b988487204442689230a9d07ce1e98563048a2e220f2c6092c46544420d418389b60fec4b188cb1059010e021823d027704d4a6280c081c319e4916407980be258a00bc0e11032060c0f9861103ca04ec03c8743002e0dac334841f129619520f2c74f030a1c841e5834a830704ec03c8743283a107c32a413b827601e43a181830d5616c4070885303e6184400b836b0cd210d432a92fb1386586cc658185164504ee0c186ab00f21d0c21f83e503e618442fc80e11032507432a813b0f6e234c41d97e1247504ee09d86a7002e507432a814700f21d0c0f9861103061aaca64890f08bd04ee03c874303061aac0f28655283a521c42940798306005c12180790caa014c987809330ba12cc178407980f204ec302407983061aac0f986110cea17e400b934d295652a42d786a700f2225c922939904664bba09dc1830d56038440c81f30c22129c353813b0e2e19da253c24301c22064a5388530abe060c355844307c607cc30885f92ae251c424d96f30f6d0bc630281830d5607cc30880e1103219dc38b87490aba51fa121c18304861a9c253809305e1129e28a84bb002e014c98781830d5607cc308867508d219a41b580e11032129c30284d5094a17e428289690e9d14560708819094e157c30244bb84861a9c178c4250ca9090e0f9861103061aac2fc80e11032005cab8961d2956126c30282eb09aa110c2af8655114e0f8c3a796f304861eda0c1c1830ab6038440c81f30c22005c1b586690cee0bc432a856b0c0a13542c48681123e214c8b0874f0976046c35344bb85e219540f2c1f303c90bc600b80530306156c070881906d619a42b589c3283a) (ReplayFast.packedGroup 6 0x3bc476e85b1141103961c283ab1cb2039474343ab831605641608e6a870b399c0728eb2870311ec42183810ad103961e980e48703056429740e5807e09ac07280a886c70d8c0bb83810d4e11ecb4d8d990ad10e060bb844d03f2052c20f8edd1dae3664731436386c6212400b847b07a628049fb890d148a0dbc08986d486c70eac7348eef06c60f4ca0c8a01121a29142c08381070a11d41ee832d04110eae89f844d03f2375c1d58ef114ae3b721d5d13f1bae0f4c522847507ba0cc4196844d227e2eec311862d0876485452c436387e6093c1ef959f1d6a163c5cd417782ee396a0fcc075115e2a1cc1a81290a8905de1b1806f0f4a0eac0bb81f916e23a9475098330ada0f84c4c826f27c63a6a1d5c36300de07e475094190b02330465e856d2bea16242c78ea507c23a64109826f025a3a6a1b1c3ab283a0d8a1d5c3ab13723a821d5c1f91cb505de13980ab0f5e209490f87a51d521804ae68287046608fc74c83ab1d4e5b4c95e81771d350eae13980ab0f5e485c05794ef2eb632ac2c0923300dd07e60fc8ea5269e3aa20fcc7a50756099c137826b1d363a649e4851b0c1246840e88ea700de10ec75482870cfa552426983d30ac61ebcc4d921f1d0a07e415d43ab81561ebc90f83ab08c23a621d5d3d71d520eac0374461847e573475443abaa921eb43f08b2d131204542b183d30f5e487c3d28cbb197e1a1cae68955057225e411c807507563a7c3e2898102790f8675483d32a921ebc90f86872b9a08fc15c93831d310d8e7428e5b007a3a8c1b18ea52bde1ebc3d6921f0fc23aa43d28273269e15843428ea112f2121cb4443638f4a396c660825506c63a9c9eb8e991d5209acb2783d30cfe1ebc400898686c705f41b193d707b6239458a8b09049e17ac569436382fa0f6c47293d71612093c56990d107c2325c57c85e5162218bc3168ae906c62c621f0c401261e188c317802107e24f6a185c25530660c2cafa8aa90c460a7a185d7fb04aa1414543849b306616bc9eb80750872134c14f8401080a11a401996930ce60b3c6bb84ab09661234226830b306e1184064828707c2399c91a8eb287c3157c1f082670c761c3caf68e6b111639b2230c167017a27d21f0c24f1caa39ac4b880b11cd90c2e20e85bf2a7a35a4b54429f883a16548c2830b0b7e4874893830507c206b212ac6890d1a0a7c12a8a8708c257d427c870524c5095634686892c3e3ebc8af857d04aa4f7a2e2c6030d12587c31a840108fe221214fc6030d120a7c2e2801d00ea01cc05d866b237610122e2c6890aee026c45a4577880a1a34010829d2ace4b7214fc29f0d190f56396852080df01bc1ea82cd9d9e39842dd8ecd059a3a74ab487ad0fc25de476942cd9d9e01bc1668ed10aee183c14e96d3068a39847568ec104c901be1668ed10b8a3b2c47e85770c1601bc16691bd1da1182e2e28ecb0aee01bc2dd82cd1da2265c93183c1125d171675d8e6104de16ec766810b0e363b4a037c2cd1da20f240378ebb04e217143d780ab1cc117161668ed11da616ec76685c50ac201bc1ed8ebb079a0f2413887190ce6485c42786210f1617842b68c1c80df01bc2e2cecb059a3b4476985c5079101be1668ed1079201bc1398e6080df0b347688ed3079216ec766806f09da3a747309569239e5de2037c2cd1da23b4c1e985bb1d9a15846678ccd08761834305856d23ce374c290806f07222f6a2ddc2cd1da257c42dd8ecf13b239822e2d34f1cc116ee1668ed10aee1a24333868d07aa24bc2a6926287ab15dc1668ed105a3180c344829d27920a04539866a859b398433e82d11d9e0b341e5928b050e46840c48eac85a30f540038da7059b39841ea80070b763b4c2bb82cd1cc20b4405587ad0fc21ebc90f869b1d7619fc4bc8027017663d2168c5c51cc23aec1ea800704d63ab43049605258e321c76982d106e219fc4be469b87aa001c2b18ed28b8b0b3422483d5000e15dc7308ebb0c7e333c6668ed3269e0f4c2b18ecf0c120a0421d84790b8a3b3448a851d0eaa1a6c5878bdb02fe09ac756899b2a5d1a6e76983dd06620cb434d8af507122c7a34dcccf199a2f0c34d8bb118f208fc4cd8eac8d372f0c2f68c610c5a2c1a302cc5b190a17b45da45c5859a0f540038e611da64d3c7678ebb050218242b183d3089218fc29587491aee2cec61c8bf706de09ac9638eac88231d2452e42cd859a052c76642cd9da615dc226855b089e0f54003863f0a5613543a48d77059a54b4c198a8706e70a1c1b942cd8c7e15dc1668ec887ab398476984111d9e0f5474e95690f5a1f84057870f199e3334bbc8ecd0ab223e46f44411882217642e293d51d9a18fc7698d770e923aec76983cd1d5a093c11f83db172917162ec8ecd0a1613a4275863f199e333414088ff03da3b4cb0187491d5a093c11f8b7a8823333c666827304d609bc7678ead27b23aea1eac4ed07aa09cc2858ece87ab0f543d7933b30d23a2a1eac9031d9e485cabf870f1da65e1c75d856d2eed0bd697983bb08ed0b46168856d000d0b462b58e9d1cc23b340c593a50fba262476942cd9bae16c4532429f853a4884063802700e2568cab381ac80db1d540d3860480cb0f4c343806d00ca1c0c05580e58f5e1eb490f87e1057253e40e0406587a61a1c055934f0f5e1eb490f87e12b9a0ae44c4823f050e))) (q (ReplayFast.packedGroup 6 0xa0447240e9889615ac0744115987e59945a040e98116095420c811507a60b4c4218ee90ac21a1c6bb8c3318820f642b692b3097e12e426288950a0a30a45438c2d1546304c38a80e91db50b4e1e9867f1882293c0668d7707b20bcc62188950ec2304c61986bb256612fc25c84c518522a1c6168aa31dae03a60748319083e0b4a08ac25504ce022c7368ef10126112c2ad856d0a0a02ac72a87a70f62211c08a806f27ae3ae414081890a21045623d8ef1088639b40508cf719e6185408a84811dba17dcc198635230a431a08ac55f0229106614083da87ff022c421834b019a19f453542558c56022c21d84d304aa112a1b2c27f1d710ca62b1960684ab477c38782670ab615b428296071cd639b473383d306aa0bca045c68916d6022c0cb8e651cda0f4c2b1868706ca0ca412a806f07fe168c3198355187630cc2c792b31cba0fd4141937518510ffe34686030d1218d4983895f08962bc454392f10972179c1ec897512e10ca65b5808b032e0d9473686871cca180c344856b054225f41ee83552cca0cc419443658d1a1a24a808d6b0b461b24042873e84bf01acac8895f1f5e16d4a928a86811762645b5868d0d12180c2b5856d04aa01bc0458a8715e22c9c93142578b4645aa045c55b0c061a244af915f0c6a0d5438782571daa107c0454257923236420f9c6090ba506c6269843904be098401383392e0e0322042c68924c60a741408ba1013e4b5401392dc805b06ccabd802d03e64f5c1ff8233010a43747a5867d23de1ebc8d0921f050e0aec1e990de810b07cc0d9957b07fe15ac1b28b7f04ae00b448a806b084a0214a4c8f112e261182042c03b084a2dfc11981d9036647bcacc94190f4e1eac2c091350f3e0214005860929be044c30d81b087ff00b40d9957b03e64f5c1ff8425122a01aca4c84191a1a3c44b898ca308c3013cb0189e2883300b40d9957b03e64f5c1ff84252932091401d91ef0f4e1eac89a879f010a002c0ec860929be044cb6c81b1a71e06c21ffd0dd1e96091433e91ef186e1e9c85791352c0a044cb6c904f0672486480641f3805a06cc2b583652af6093c20c90971b723cc40f983ff210907ce122867d186e41ec2129499070250648678ff3025e160423494bd0c120a0431d90992f5e0e240f94419836655ec2b5802d048a0d941278419089619cc2308f4b21be09ac8ec4461884a2e649fb85631ebd10662b5941d02ca0ffe0358609139e263ca73974908020ffc202402d836615ac1b2957b1cc606cc2b583652af633540358edd0ac618242e984190b76103c4e7898f173a3abc1279749050209ac01644198c1210ec269856b06ca55ec28e8e9f1dba0f4c2b18cd500d60104aa492f93136364464a87ad08d23a343878ebd0fc2328c1408b2d31be11e431d812f0622266c26883311d5e09ac5ed41b3802e01acb4d94ab0a7a1c7c2b186090a6210ec6d284d30a82626caa487330f5e06cc90f8c770951100e137939a859b010401a82cc87c308fc25143ab802e10dc1de826704d6457cb0184a2870b1b0439d4365819611321a5c47b0ad21d2442143218c4610ea13bc58b0b1e43c2049cf6d06423bac04990a704ee40bc09a838121da0b6e11e8135006e09acb2787af0f561fb43cf87c10102010c00684692d62079a049c34b05b63db41b283211dd609dc8178135070243b402980932d264c3a1c0d54926164c3216dc3211dd60d2c16d43659eda0d2c7268e4b06ca4434345860927aa142cc65895702590d961908eeb04ee40bc1a58365209243b21b2d3d70d150d3614e860f24c646dc91b434b86423bac2a7829d0c1e5b4c92d92372c623db49df8db722010c862a78e4d24de0a1c0658e4b089e402c7b68673009648d485342778a9e39340ea91010642445c1a58eeb24de3d1414390ed053a09dc88c434b9eda0c8488b81d52d6a4402190d41d21da392c726854f2ee63bac0ea8f6d220201e416d41d58a9e5dc47758f6d03aa443499a90ed0642513488b43218a9e3db40ea910d2ee23bacafa822b0ce6593428841d58a9e5dc47758f6d23de1eac41881d50642445c34494390c062bc497892628643153cbb88eeb22f2507487641d5864207548534321a2323db41909877222d0c862a78f6d2ee23bac190812b21da0144202433f8e1e3642190c54f1eda1824bb88eeb047a09ac2c0912f001a60cc14f93cf21d9075688c854f30665dc477583211eda47bc3d78e4d1c96075430d91a1052a4e620ead2171eda445c139914930aa1604a9781d48643153cbb88eeb150e4d7ca0e90ed084a28040ba890c85b70d2c88c4243802e0d3420c93d709c6090c23d96a51b4a100c234865704d63954298854e8487507440893d709c6005c1a6841900f604d4b4d88ed0a9e144416d855b0ada195c8f7824321aa1eb423487e108024514a4688e285b76264a0e881127ae138c00b813511da144403d969b1046195c9938242822b1354238846f08d60f8c0508d912a921ebc3d387ad243e2094b59838b0fc217fc34887990f2e1f2c455865b0e4607140e096d704de04540ca833f0c820d9419082db047a04f21a5d1011b663db20e7c34b0ef61dbc5e940f984ae093c8c68c1700e6073c07c43639cca366477241f9ada63972072c61506c601bc9eb913f0ce605dca0e814b070211340fc8dd72b96156c282817f01ca) (q (ReplayFast.packedGroup 6 0x360118273001a0064100d41d00dd006600c802331fe1eac418957b01d25d7c47d85651da9006601181ef2836107c394400d801a01bcb4d80e92af61e14011400dad3655ec07480230fde003400c83e51b62334c7578cd51385003605580e90fde0034100806b0ad605944e1420193720802006c7af243e1e9c011868301d202846d8823f246a0034ae68e97245e0a1c21885c926b605da100c0231d724d3c75840f3abfe60cc543953f0cb2449c2a5843a8047008c074c0650401008e0a592ff00ca14c4424957b1db211246758ce70b92173c0118eef09ce01bc770941d1386158c0bf959f049e2b5a011c065004639a2072c48700dd022e00b80a102ee466c27092d080cb0a8c10e806523420a6404580f301ca03a417e8cf919e20b2467142a380ca468404580f301ca03a417e8cf919e2338cbe983d30ac21d2420c40e981d203947338e6d0ac20f4c0458e6b0e92110c03281130672182421d80f322ce396cb02816307b62c6a074c06504fe556410e840f00de044c38491a10532637c304843b011603941518093061603a42c085970b3a2ff4aca931b02ee27f4282919d1d22013c171943d02010c2e03281130e1209fcaac808b0ab6158c28293d5062e1ce422042a380ca09fcaac821d081e01bc304808b061618ec074855f05450c2e032827f2ab20874207806f02260ce4304843b0b2e1674aca81772a9247ec16340e980ca09fc304808b0c7603a4151c5050e724f5210ec08b01e6019407285692342044c1db82a308f60d2c1ff82f907a61584be9841881e70194072939d022501960328eb900ca39740798eab04de0f2c0458eb701ca3acc3a48d7706ca0f6c5f340f381e601940458eb70cfa3974304843b09a603947598443049e35dc75c874907a615840ec81890dce1e2445f88bd0f52211cb8b853b02ee061c840817524363a1a0c4c189043a18120ecc5610e9231bc2248c5a831317b43028449193503ce03286d501163adc127860901ca3acc07982811aee3ae423c874907a629745178a550bda0f741988a6e81e7019472e8eab079609bc1b2984a81cb01940728e5d011618242ec843b0a0a134c0c4806501ca022c2ec850501e6158c75c41899d563ae40b6c71b04de0ca2079c06501ca39742ec86090a3a05dc21d84d3011614142e98915198a331c14080f300de539c31d870f0e6a360c358885d03ae57b489a8263000a5c7a079c06501ca18241408e5d0bb2022c28280e90b025b2401640e581ca022c0798cb1195a182420794df258e1764b02843b00de0ce42828e6d02ee266c2b1952f11ba3962079d4df0bb203cc292806e81e70a0caa487a7226a03cc67a8cf90c124b1cb02843b067205dc269899b240a54bc74b40f3aa921eb43f08041011614142b186090876174c07488570b2e167459682cf025e023a074c43b0c76134c19f40e58dea111430494df258e1764653843b0a4a0ce4381847b02ee266c03785632a5e23742974065863203940ec80e91cbe39b473280f3122a158c127897107a601940b6856b15ae2e241b783890c12098431d987f10b62c1a0b6ce6d011639ac33d81558ad62eba079c0e91cda0c647328e670aba005c0458e6b0e9235dc33d80e51cbe0764127897102aa2f34224828131be03cc037830b1cc6375c2d88bc681e72e9400b858f083e2efc0798e6281d30624074816d122a18fcb2783650f4e44d4304843b0a3a05dc235987d036111ae18c816d000e593c3d3863f06ca076412782d309b6105613580a1047e48d44908b7b0c8e19343f840e9863205b400381d9049e09acb2787af243e1054074844906ca11ac4e08eea88d7157c11f8b7681d318fc16981d9049e03a45bc4415863205b4003964f0f5a45bc0ec824f0c1210ec269846b082a03a422897e30c7111ae13580e5138e038a20ac16d0c7e0b4c20a982b2a59105618c816d000e593c3d3826b0c7e35dc0508dd706ca28ec52088d10c8a518a0b6c03f03b209ac0458ef102da105218cc1d901160c64735816d007e09ac7788415a762573218cc18901160b4c18c83650c1209ac01f95d1087605dc05487af0f4e487c89a823f272e06c21b2c25500c90c660728e5f0502039472f81890116182473683d303b225c412785592ba210ec6bb8e6702ee110c3a48561082a062c0aa8b951cb22d3c23c850f07ba641419295c88313039437b86a703b2093c06689c881e74e64c1940e581ca0d440ec824f12e209a41e583db00ca2dca072c08b05a603ca032c08b01d2189c31783190312099c1b28e6b1dd2158421d846b08920394276850500ca042a235c26708d608cc12795cd25f61fecbbf806e86cb03a4045831903120d9473387490ac235dc20c9665141e112459d44199872112452a436581d20c64045862f0312099c16984190a0a158c05587af243e213cae6823f06ca1d243c485ed0bc635dc631441981d20c6404586270312099c05587af0f5a487c3f095cd047e57440bb977906cb09fc75941899de239b4140851103120d9218cc0e90c4e0c6428e855908320a04aba451b94925994502431981d2189c04584490ab2147428283190ac60a04230446b88d6599460e8c2f0bca2e22235cad71666179458f446187b606045874319811603a431385590a3a18bc1698e6d08320a042888181186e2c442f28b0885a71a1c33e8ef084ab) (ReplayFast.packedGroup 6 0xa1491c8287052a0a64c49953f01fe584411980fd01f602b207fc3e300ca39a473584432e7503a6037800d00ca399c77380ef1dd1034e0028019001a0194307829d0b9e23f46ee91f524ce13a4224912527a65a8c3388307060a0bdcb6785c109621a5c8f584c6800b15b400240ad801a03fc774400581a602cc037801901d2001429494ff0a461c3c39b95d109a656c405680e5028203ec0bb4141803253fcae880651dda3a5475384971cd5039696a837b27bd02b65f9800d00ca399c7738e911d463bac13986852b56489c19c85f927be3ba2002c0d3016601bc006806502f205dc0028e671dce3a4413995490f4e44d405698091dd102b614e85cf0362134c1bc88eb015900160bc8177016601bc069818b01f603fcb6980051cb20394a4b400589c2062c0329549113e1ebc3d38e930fda44d400240ff80ca3bb473584971d2903ee1f1806501f639a4c6c8e5881f713840c5806501f617e444f8e9281f70f8cb9f95f881d3034c059806f07c600640068065196233acb7a8cf119c632e405085f90cf2110c1399505093a05e466040d38032034c6588cad02f61ecc2b697c9108a374ca7f84e90e6e075c4b095c90292050497280fb06f608b2069c56d199205dc00c817b0f6602cc03785290a461c3c39b84e901fe03a420e95b1083a034c0068d99015e33d477886b1053a16d4a0840ff82f60064294870f199205dc059806f01a600347758685015e497477496d31d6503a6059806f199205dc0698d99284e3b72069c06503f239a2059c06501a602cca0e80e881f713a4ad892e5259503a6074846701a63a140068e912ad21ebc3d387ed226a4c8c00240e981fe034e06980e904e609b49918e5c81d30194734826b26463ad2069c00d00ca034c7348ee708ce5fe475240d388ce034c72d800d1cce525c0c580e5a26a1f6cb048e6c81a74cec3d787a7242e44d407280d3003203a475340d381a644d4a248019001a3ba4074d6b1229103962e784d302ee48144549364803303a407d80e5001a006403281a91dcd03ee00c80e900ca15b4245848908fa01ac0b282111d26486c44087a72ba244d407d421181d20064243806f035311a43ea401981d2006400680651cd232c46568e671cd617e4243848b091211f40378e5907c65f74b108e5a81ff507472c40e981fe006473584690a0a0194734800d1cce157c44c8e5f09aa005c6568cb101d201bc283886510ba1fb44478847000611fc0048e632196004c4b490051cb900262219833218e16bc1438e1c8007000c004972481ff03fc00c850501d201bc234800d035217e433c82731caa02ac3d792170c3a16042478e9125f600f413c8eb2835303a403780190a0a11a400680651dce13542af9577016503fe00c850508d200340328eed01fe3ba2074c0190a0a11a4006806501d23bb47748e6b01ff09cc72a40e981fe01940748e6908d206a4974826b1d6a4a7ca9741a980321414006806501d23b9c73484691ca903fe03280e91cd211a40d4806501d200642828e93042217dc73492e904d63ad465380ff1d4908460328e69001a3b9c05083e328c657e2074c0ef01d20064282800d1cce396426a821081d317e423485c70032141400680e91cce397426a94e11cbe0034733844307c6157c185821c81d319e423485c700321414006804104e603a4a03946b1d665d94071421da68a396a074c4d5088617e405083e300821204b9284330f6220b4054861907f90016a249497002a0014a9b4019803211a403280e9109211ec139821d0e06121c037858928d50876032934f109106a600680651dce395477041078d0a4842074c06b00320034b7a829d01d2121c245848908fa23f42e7806f09d64c6cad8822d250e504413383390b6a134c0bb95ab03f2509c74640e9803211a40068065016a01bc07481a9020d07e600680651dce366477741a9804e4b7414e860f001a01942e783c10ce215f454384ab02ce0984133946b0b12163c75a41678772059c0d64107853a183c1a3843a81d3019400680b5053a01acb69925b03a24af4a0885cf1b6e5a8c07480c90d2e01cc2e040e980ca00341a6829d03a2504490592bd2da61174b51870b0352377424c931f0b6e11240278163020e0f6c1a940b5853a01ac23f848d218a008c97d85990351008e14e8144803311a40068065002e32c4656801900de02d4732847f091a39b494c80230876160497d9143053a0d1a05ac0e50033006473280651cd211a42c48e6d0047003473380651cd262dcab5800d1cce01947348017299607e200cc0651cd200347338cad196211a4245848908fa39645f992990b1257441fe8e5b105a44d4a4b400d801a006473284e70b9e03a200cc00d002e55ec731821d1cd610fc18c831707ca15ac01185b1000201bc200930f0b02586c02980191cba25c4127826d12622e9c27e907e800310fc91d8001000602d210ec00d002e008c2b58e6d07a61c5c2b18319043a1fbcabd8e6309f632b465895451cba270c0378589083e314c8f28c58843b158c10e43198d06008a18bc469001a005cabd8e630ad6008c27d8e6d07a61c5c2b194a310ca21744339217109e1f8c3c389890e8e061c23b8d671cb6118426980a5219639acb6992891cb90c2e05284db29125b0a164d18530650a8e5028a490712298210ec92719d900664b8824f1759))))) (q (q (q (ReplayFast.packedGroup 6 0x5c16680110dee11ec34282730032156c04598051bcd004e03280011092004c42185f908f61a1400b827300325074074852e8027004c2ad80328027004c019c0012ca9004e000847b218a134c00b8065109209cc00c856d0e061c5c8b98dd90a5d00460008065109211ec38c8685002e09cc008806f059a162431088830f6252fa008c00108f6019442487190d0a005c1398019283a14bc2b387af242e18842c08bed0ca900169a7855f031655a4b0393a52cce1e9c3ee886b01aa035c89a801103820b1c19d88bb103a5c5c29c8859087a127a001c7a70f5a44d43f096f6800300340528e67015a39ac22180651cd2001473284d5003200040378401261e160401980531cba09b48a4887d0fd625c41c94001814a02b473580051cca004c001827d03a2029473580051cca019473480010b12398c03a841b282a28ac72c8339068a4aa472d4013801a399c22180651cd2135472e94cf002625c41bb40ad800a0294732800d00ca000cb69802300ca39a472e806f0b2609b40068e672bf639b2052c0ad00de0014077800d1dbe02941b18176814b03bc00280a500ca02b416680e104e602a43d787ed00de3ac42828003068a51cc9ef40ef814a038413980ad00de0f8c03282cd0142003405487a701fa3accb9280ef29823a1a07ec0a500ca02b4166827301521eac41887af242e01bc2c98ec721924d8474b80ef814a003414684d500ca02b4166806f014a000c00c827301521e9c89a80ef0c1e0a742af80fd02ee0d140ba80db27be4a54bdb802129aa067c09f40fd853a183c0c582c72e7a495419c812f27be098401094c281df029403280ad059a09cc05487ad22de62a477840158316511c163973d038200541ce837f03d50386056806f014a000c0028019001a5b4c0e8827d0a0a0384ad694152a5e354cc19858102ee03f41f180a1001a03bc76b8273032503be2fc844330bd0386056806f014a03bc00196d3000a02b403780a52eea1f52056c0a5000a02b428280e1050e03fc3418019261e014c91a8eb681ff19e42fc82870142006407f9877027a014c987413d801a3abc75983e5087a16c416e40ff85921002070c0190802038421d85f70b0202b405280030032003407f961b0b4e4e649879127276600cc1a280a714561ebc133921705a6187207fc0192d1202b4032868b01c210ec07f9833027a014c127985904621b0c0b8413d80324c3a07fc0191275038600280030032003403284392c163d0c8cc84f9068a24ec13240ad80ca003400280032da6008a052c003000a003403280a51dda0a74b6980ad028a01ba069d6d3053a4884063802700e24f7c3e38345035902b603280ad1db2000c0528eed2da6639475a40ad80ca0294776829d001a3b9c89381872a921eb43f096091ddd029603280051dc2000c052820101ce00340328ee709aa33a467280a106a20f8c2af8d912a921ebc3d387ad109e518c1c587e122de17fc9c680ed08de1f1445587230cb626243a4867f165a063c3c483230279029600680651dce00147708e93014a530403740a580ca33ac6738003014a09ac4a58eb4814b019474980051dc20034773801926761ebc3d6921f0fc24c3c2af801d04923bba001c005001a0194056800701a601bc07080a500063b9c451941d1d264cec3d6916f2f763bba001c0190bf2000c33c8dd9014a006474480e9ad62226a001c0a5000e507407486750e4217e4a03861f000621e2074c00d1d2219e4c5940e1800e003403280e081a700140568007001a019406980e19cd2399c72f85f92ad60382069c005015a001c05080a50082034c05483e3001a1ebc3d392172e4a615407140d3814a00140568007001a019477388a30abe01940068ee7008202a43d6916f01420f8c3d394630bfe1f841c587af243e13546748ce53112141c07687c501670f2c94b8641038a063c4d740ad800a003403280ad1cd23b9c77088a309aa05b477740ad800a00640068065015a01bc05985051dd23b1473584d5261e00cc2af987081670a7486292672d465a2496e40ad800a02b4059826724b65672059c065053a499c19c8005001a02cc7338e651cbe1c84afb83cb06ce2192059c06507e60b3400280a90f5620c414e92670b125d7c05986732f06173c48996a3224e3b52059c065053a499c00691b724c502b61f980650a0a3b1473582710e420b3405487af242e162490140a580ca4ba2002c0d3000a02cc0068065014a156c6bb88e507b602b40748e691cd639b472f956b0cf21d2442540e9815a01bc03282cd01d23b147768ef11b321a147da81770bee5742074c8e50ab6006403292e92b861ebc90b921f01d23bbc3a4841905e503a62ad867922924acc15e82b907ea08cc1438b87148d02b600680651cce3b9c0718ee901260b342fc86791f6902960698005016600640068065014a10ec290870f015a399c77380af1dd102b600c85210e1e184c2fb800d00ca23941ed8753015a0b340748ec51dda565c77840e983d201940578eee815b39ac0f48e6c814b034c00280b300de0194276817701d202940568e691cd6398cab5845e815b034c00280b300de019416692e901521e9caf0800b015a3bb407ed4271db502b641c83e300ca5cfc2fc96911db10296059800501a6134c276817701d2029421c806f00ca112cc1996230ce616bc1f882671b6e) (q (ReplayFast.packedGroup 6 0x1ac0228017014e1ebc3d387ab242e44d441881090aa221c44198495292e107c2b08665051223da084c27322f65d7c2fb856f2ba2525c3cd4059808a005c05387ad0fc21e9c89a87af243e485cab884ab0ada112c33998ef00d60164a9396950212525c33288c31182213413986012c1245dc2c489552b9a08540ca818f0bfa17ec9de946a8213005c07e8551012609cc2c495cd238a08fc0be95d7088d01660228017014e1e9c89a87af242e03f402c81092eba1542084c0fd0ada112c0228017014e1ebc90b87a7226a0164ab89497021204943328ec7115a1e4202cc0170a6e17bc13994970f6a57442fb917a802715b403580fb01fa005c0cb80ff2a9201643d787a731de112c90f9135108e084cb4a8115002617ba08ac06b0ada112cc7782132d2a55c424d8017032e045404983d30686111c099c26b05a904562219497109a15843a48cdf09a614d202cd5f501fa03fc02c8197022a17bc1f78091088d045600b95490f4e44d407f80fd00b2065c2b69497020a17743da841f0ac2241447b41058ce6005caa487ad0fc21ebc427810501220192082c56107a61d240e28789025e1b9c26784d108b612c41838b050eb230e202cc197002e15b4035871f0ade1ef4aa487ad0a7a1f842b08d990e9258243cd8059030e59e411740ff802e000409a838081f703ec07e8653104221b440985550ada62642bd844b042616940ac95d10f7103ee00b865301fa03fc2aa803d0af615b422585f901f604243dc40ff8ca603f42aa82732ff223f43dc40fd89ce173c1fc95f481f75b849c340ef8ac6180c00b921b0f5a45bc0778471131a503a077c603002e486c3d687e1165a04d4000803d0ac610ec26988572aee05b423496a5050216ca070c4d502da4d3c2b19549298236446cc87af0f4e1eb440687e70ff2487c42788470fc245bc596938d025e03bc34480e081df4d3c052880c81c31a1c38783d301c21b9c3c487470e92190ca6d97092a3d0386343870f07a6133424d80e10e66587422780e907b2320c1fa80ef0eba1d2408a951f0c8503be6478189044a3724217940481d31a1c1e987471aee076c3c486032a3e0ec41338c1f0bda5732070c41f087a35e206bc54f102253042d240ad820a0144aa494190f5e107c90b88332e861842032c53d0bba0fbc27140518dca014411f964f0f5e487cae685a4806716949a788208033001c2eb400f801a006400b98770032003433c801704e617e4000915b0f5e485c30e8581111e42e40198583001d00ce27d86d90db622443598651050e0334ae9827d2a5e5f62007c00d002e000400c82730cf24bb400b80190002456c3d3800d0bf201941f380a109ae1fc4865800f04e619e485c87af226a00cc90f808b0f5a1f843d5879f0f2600d491387170e3a1ec41e383d1015a192c154806f039a016c40b87e5114a1f6406a800b00fa206c1d38157033101f600584d70dd2128422c8503037a01f42f940d589ae0f9c01a80a101021e340dc84572bb102b6139939a81170a2c11b82b680cb003400780170002006413985f90cf242e48ad87af0f4e44d401992170c3a1eac3cf888f243e00d491387130e3a20a443788b900ca0a3c145803525da01be15483d10f2a016e099805a80cb19e42fc82b907460ada019c2c31a3a0dd41e788c304fa0d140668a30801f003400c85f9002e000401a80a10886456c1398679244e1ebc3d387ab0f621c743899217111e518c3cf84810c3a193c1f4800f07ce1604c3b803307524bec1ba4033806a21bc122939b25da0204147828b063a5bea00cc001001a005c00c803300de236c295828103da0194140808a80cb01946d9853c814b089c993408ba7d60792037c019002e0034000806f0a22182404584e304fe467c143840281170904ae782750f5e1eac3f687c110622a742d2941d03c62042037c06f0066003429580011aee093c032406f8066006400680010a56182413f81d103da504c032c67b048a02c2028c26b0dc900ce00c8017001a00040328051005a024c33d892d19be35dc019824f09a6593c13587a725da10541e6894480cb000400b8db300190146b4e856e80675a742234019802e000400c84e52c9e1eac4188033153a2082019c001001a005c00c803309ca005c00080cd05b6207c028880c806736cc419401983a2006400b800110f600d40069755106600cc0e18821084a0b144069661308100ce33e82450921006613e80171146000400682450cfa30da009d4970f69003600680168023109401a98a3014d0036006969b0bdd00362ee80110a6e00048ad87ab1062003400080110a6e456c3d687e1283a190c09a974e802300443dd80010bba15841e980130af6507433b8642802710b41738d990f6a24149f04011ad3617bc00885610bb9004613780cd079600442f7856b0a3628da008c00104de493c3d687e12c6e190c1e5941d0af607040c396d70f6a41342eb89ad0bb900368bc857a8003000400b8065109209cc006856908f61a1400886f7002601bc00c870309aa1c5c2ae8d9f22e61e9429793452ea21b5200cc001002e004c037847b001a15a400c88fd1b321e9200cc01300de0f8c00080110dee0194424847b0d0a005c13980a1001a15a400c88430bf2110c019950502f605e407d87a48067003400085691086110c03288490bf20d2c009806f07c6) (ReplayFast.packedGroup 6 0x10ec7d784f509ee077c1d580a90f5e487c42795cd057208cc11f82872fa205c4251866d03ea238407440459082004ca0e8463002a005c020800104e657bca0d87af083e487c39297d10466573432b4015802e004ca0e846300f601145b58014808b1094a0d8840802b005c03d8013283a118c21280cd27ee24345ea84a280270054b4d8015002e004c022807b003215acc4c8841100610dc1de804708c6112cb5292910ce611fc2c0865704e6486c0e983d30f5e23cc90f896907c20af2023c013008a005400b807b003215acc4c88412956509c3924045802a4bfc022969b0029011602280170d120b3c00a804700b21f240d98609046a5b243294059808a1a24023801500b25a9494886230a3a11a400b921b0f5e1eb490f916f27ae005c121856307a65b0c3da81330f21016600b8689059e503c436805100b2266c1904047808e160400a8059802e4a440d98981129a0142023c5812522194c2c7894d0d7d01160228059002a0244023809b014a1c5ca558017130220ca023c0471041026e66188370f62552400b409181220294059809b104102ce2b184710a1a219c3d8921b002d029624a85890b49024633980910ac612542d29283086226aa048cbef01210166052880c808b011402c80a59022026e9a7801680b30114b5292910d9e11a416780150ad611fc00b868b007a486c0e587ad22de1eac3e087a7226a528c209884c808b005440684950ac621c4b5292910d9e11a4167847f002e1a2c28f957709b6199200ac0fd002a011402c809b0aaa194c26a80a510420f243018017007a029c3d6916f0b4a157464a92790b661c3c5ac8634814b03f4022809b0ca6155400b803d014e1eb48b798a90b49026e0598001014a005c02080450bd211a404d40b3808a029402c80172982004439940a5802e049400a4059808a005407e80590d1244fcc4c801701ae0334ab884b3013603bc329409b808a005400b80fd01ae03840844059802e011407e8059008a20349a7881080b300cca07858929821542023c7170b490116009805901fa154c21b8803002a026c02286030d1244fc00b921b0f5e1e9c90f9135008e50e427a8faf09ee0c342da86b1019a004c3448657313255c425c83d30d0e0eac15e83d7047e0b94251404580b203f400984630aa6200c00a809b1082005c2c48045086e0fdc40a863f04e61a0c57d80012ae212ac99d97f9259e5e0c44d87af107a11b423986f30bee17ec90f87ed10de1fcc05284a3047e401491a82bd03920e7c14940a58096050c0e8829b28cd016607e801308c60054392841f002601643018689002e195c1e9868727ee506460f83d7094616043be83b107b901660098017284e210200ac0fd002603dc00a88030032175c00b80591b661c9202cc4630032175c00b83f7102a109407d941b04ce0164420401581ee03f400a80a50ca6190c40684430bf20c0400b40a5826202460198016802b03dc07e813d0272005c050800f00f613543eb87d30ca6190c1f180410886157c6c895490bd21ebc3d387ad0122487c3f691350fe20e2c3f086bf0bfe09ac07680150f8a1fe405980a50fcd04f600b800f01ee03f409c8653008255242f487ab07ea024441893af118904e60988017001e02440284131a982005a07bc0fd0026154c3ff855508e2005c07b9549281e1e3c3d6916f0b1215442a797b5014a038a07ec01301fa154c3ff81310bde005c00792910b02486c3d79217243e04e42a893d7088e08fc13595cd0a9d04e61399148826303f400b81258a9e04263ff80130aa64d3c2a8868901dd03f604d801301fa04244018725024a005c0098657086e200c09896a52c3a55c4c7b848d096a4e44259831b0b46112c0bf865f15fd04c632b85610d6e0002092c019026a005c32b85611706486a084c0fd0212003c17580170e66498400741098212000409296a4821304c400b813900a64c3c23481088273004c03d965529720334227913f0cc20512098c0fd0e66005c29e855f006e135486a95ed08d21c5c200961f106503fe92c814481fb026c00980fd01fe04c4401847f091a10dc94c86570ac204e40009291002e04f425198450b32210413997f92a3620f209ec3d304d6593cbfc87af107a487c4b788410d0a4a0209cc65707a610dc02f8037026a12ec21d84f71386128c11e8081255a1e82098c0fd024b11a400b810982124354408410989aa15749a79577101a39549eb826b0d7d03fe07e801708d2004c07f810910060064a4385d682130f9426a855f021255dc3214109a71a21742af84d501425c94abb880c81ff042420284690026167c07f812521aa1afa092c469007e17a207fc01901fe175a084c013009a014c000800f01fe003207ec0132d4a03f4000800f0bae4c3c02980ffa3f2128a07ec0fd0816004c40188110802005cb0f934f101903f6b52801729e60002009c823002503ee33e80a107c6493c57d842525da46043d387ab0b1a16148ff839f05160e2c3cf846d261a1a4409c813080b34f740f2401381f6004c04480590e66005c07f961d0ada112c07e87ff102236643fc9695020b196434540ff8ada112c07e87ff100e1f2410988112d2a36643fc40598ada03f43ff840b00b220340cb8643020a112a02cc41f2836005a009c0fb01fe004c07d80fd00b2042208ac7e50fea0a4a084d2690ada))) (q (ReplayFast.packedGroup 6 0x18ea047c00500d610040809291283a03ac081844902ca4f9421d92fb049e121c2468469080a00748a18001011e05fc28e815f2b2a0324c1d91b3150e55bc25b80e90126091418f82e1026a3c6c046902881d305fc07b863126fd023e035840102024a44a0e80eb020611240b293e5087611fc2468405003a450c97d810901d22cdc25a84c32b6655bc8f582fb05f20bdc2e1983b2722565404787090b4606b41ab83950a590426002810102064bec9488001048a5074075844902ca093c074810f017a0424ad9882a821f2b5c0db8aba82132b3c56682a7159618c41af89870a21040e97d9291049e112c20084bf2b050406200868b089612fcac192fb2522093a07ecad714ea06d455d40fb800a02f4094854b02ce099207bca7d01ee1dcc3b38781189103de07b876f0ef6327a07bcc450ec2311a077c39725560e62075c0050802113405284bf089e101400e80c525f64a441278a5a81d3100497d929100022c240748b17098629e403f824f15a503a658485e116210136002804d00d2032cb52844d0982025a070c005048a0f2c413826f0f5e1eb490f87e12b9a0af415a8673050e112c2ad81c12c6e061c8939021283a437a06fc27f090a4f5206bc00504e655243d687e10f5e487c90b87a707c6028422191490cf202bc1c587f10b0e16449a084dd079623ba067d6f5000903365a28bc130222d02059c00500ea52a45ec80ad85f6512a055c4d51c4902966ed80048137320c04d8c750eca31c204dc75f0ee231ca048caf70eee02443bd8773187d02463bb8c410f023262046c0350bd1022600282fb060e066c2654087a9e6437a033c0050ad60bd2032c00500e2066c06140618886018493c405981263cec7b38f5501be3c6a028c59f049d011e9e48004806700140bf83df0066281c0658001049e262a022c2230b125f1a019c03304ee42aa019c5890b16423a00ccaaf155a1d8c550401782fe005600292f32fe64bd2009cf5f1e76021c7b9400f8b02099c57d400d84e634e2002c005001a005c30a8273001e6024019400f802e004ca0e85dd008e15ea006c017001a00140078013283a00640228495104200540444045801a001400784fb00260114020805101521ebc3d3921f107201640c8806507a6573416a823309525be48d440598bba27042794051808a0104002801301521ebc90f805117aa2392028c0510bba19f448d40518d0e246a022c013283a1694028868707a602ac9c192e680330034002800f0026051ca0e826b003201640228bd500a101660098049041623a2022c00d2a921eac41880410036004c002800f028e0124022840b083e0fecabe85810b0a11a44bb960109e61e442d8843f00ca55243d588312afa1eb48b787a7107213646cc8066808b0034007801309f601140c884a8808b2f540094019801a00140078013283a208400a92e8800b003403580130032011400b8041000a01644388089011a099c13584e52a5e183c0c6811b258e5b642c0866500020ce4119842503050236002801900b21a1c4448887008a005c020800d0026039c2b183d301524bb43d787ad243e1f84ae68955057226240e2823911a9022600684fb0e824ba44518d950e360f342a8856b07b64b4a02cc005008a005c023c6810b12003438b85ac800b011400b8019001a004ca0e8495014a1a0c1398afb000201240a394272f0651ac29e87211226140423481ef03aa5804002884c808b006400b8033801a004ca0e80328033006400b8689001a13ec0098045089e112c0668049028e5f44c7b95710966011c02c80890da20b8cbe7408980261a2422780cd028e5f4400684fb002e01242259571096601640d784a5127a180ca0e9441011a10ec217897280b316040fe81690201011e344844f019a55c4252844b0966004cbe881470c06003427d915f0c6a1caca20808c808b44fc49e80170032010400686030d1262642ad80cd008a011c20f94190b0218d438789192bd9011e29e856f135a1732022c013028e156c00b801900821a24006941d05962d641ae826705062d8c23484bf23fe2664ac18103083e1e6a00cc689002650742d2868700324bfc89f8013283a169400685550aba135400b8689019a051c0b685b305964dec1ae4019802650742d286890c06564400b800d09f601acc5d844f25fe112c066855507a601240a397d131ee55c426a84b3097212940b685b32c0203ac53681ab08ca50145b04015802e004ca0e95490f4e211c00a8833015a107c9e640158a6e003400994ab2ae251c42a8849b05221992006c015001a006402280890ada004c024836902a65872022c013091615b4b4d8de90092051cba2889523c22a7a00cc017002661a4a0e819710421994afa8673092a36642a88745114630dc009848b1bd21d142b68245000214c49889744801b005400b8013283a00640238059001a15ec02287bb284e1ef43418db52fa1016600b801330d2122c2b6806b2bea022402481472e8a011444a83db021e033c47380ab0466478437683350f5e1e9cb418de90d2e487c89a84d303560da4b0e8bd92a7e197c1e1833902ae5734426404784e6005a022c0130ada211439b848b0ae201240a397bf06d1006631f80150c2a49a200ac013283a118c00a80010032012400b8041008a626434486030cae156c2b5868707a6154c6cc883d01b6) (q (ReplayFast.packedGroup 6 0x41228051005e16040598f5f1e2203e47ad40b3800a01dc011c1ef0166119c01140b3805e01ac0028077233206ac2da819f05da490c0f7941d0176013412780ff089202ca07fd5f502fe2b7a03bd41d00d60134002824f005e017c344989900ee22d40cf817f026503e613680f881fb102c03b8051000a0134000941d2a460914127842322aa24743ce87a30fd2487c3c980fd1e763c2c79683d32b9a04d45c282671516453c30781c880ef01dc01740fd800a03f413380eb0042115498740fd809a00141278001048a2474028941d2a4600bc2c095cd03ce2dd47b88511038e1a0c0fa85f10bea0de42d78c66817701340008005048a093c05d80fd144102ee0268001000a09141278a1f089a0144a0e84c1014a60b405d40fd809a00040028245049e01440178469283a1134227930f143e007406298930356289c05d982d098a175205dc4231e21014e47283db143900160268001048a02ec002827d00a64c3c23f806b00a20134000802f0b02072c4b481c31a1a465c6904005817601ac0268001048a00bc2cf80510b020014133818f038649b4211813d2e563dba05dc02f0b3e014434186871ee10016991802f0b3e101ca0e818500a64c3c23f806b0b4201440268001000a4c1c1018ad515ba2b844fb8acf0846112410089c311025244384853124721c1456880bb017a624c1ad852d024203f2002c04d15de27e45658449000a10d45758a7703722ba2028c04d00020914028405f805e166c2ca804d0ada57d40b2931b09060f52028c051009a00bc035941d0ada121cafa81652612014423389b92bea121c2b69323283a0134017805f016706ac921989309a2065c05697a280bf50740268001005e1604059826b1c0203fc80e805f08464f4207fd41d009a000408396b5204102ce028846713724c8ca0e804d000202cc13981072d6a4262059c04d00023fe4851903f217e0f4c8554051816603fc0cf81ab31de00bc2cd804d00a201aca0e81ef094a4fcc9b6821d02fe04e207fd41d005e02cc2cf804d000200d42c095e701fe029c3d7921f02763fcc13595cd204104ee0268001006a029c3d687e1005e167c2c081351c022cb484c40ffa03238048484085810a173a059c0ff283a01340008035005e1604059814100a64c3c234813b0f56029a09dc0350f3e1f0497b813b203905060a08e0129e642520a0d01d278a3fe2059d41d01fe0134000803503de02cc09a90252056029c04687af08d2487c98780531ff209acae69032816707bc07f941d009a000401a802f0b02591c0598ff9213a428c6e280a709aa157c3d587ad2bda19dc3cf87c10fc2016c04091450016017418a40b3805e06ac2ba806b31de067c2528257009a014c2d089c3261e1c2425a80a5096e112cc498197016629d454a8a89151a2a4c542818502fe0e943b986b506a2053c19e40b39b92636c18d80b281ff5074026800122b61eac3e0879f04e6041c0178581001a00d407f81351c020204005805d07421a0c976918103a60f1c34787f7052503fe0268001005e1604006827307e640d4b5a868301c254cc8c0851103de0a1c07f4107a2b645f408340f9826a0504083400581f20012036c06d0009034e069800484632424002422f85a20012004c009000903ce0798004844f57cc002422384be0012011c02300090216042800481cb0394002421d853e001210ac27b0009084630d800484171f440024201990200120fecdb7000907e69f1800483eb4f7c00241ed8e2200120f5c2a1000907965a5800483c724e400241df95e200120eac9bd0009072eb698004839311e400241c588ee00120ded1cd000906d6405800483674b7400241b1b1be00120d7c4cb000906b623a8004823f047c00241abb06600120d4d8350009069e6c98004834b49ac00241a1af5200120cfca870009066e910800483334bcc0024197a24e00120cad24b0009064ea96800483235944002418fa4b600120c4d5ff0009060e457800482f3498c0024177a5ea00120b8d295000905b60cf80048193032400240bb81760012039c073000901c6038800482d30a5400240bf817e00120aec29d0009055e14c80048197032c002406980d20012063c0c70009030e0618004818b03140024153834200120a2c1a70009050e0d28004817302e400240bd817a001203ac0750009050601c87fb0ffa1fa49b7413f93e2291403f8a1c827b543ca8941398d126264099c4b915bd04c6b1780048253099c0ae876a803300640948ab90ef62a9a094c7610ede2a92092d2e50009046e81a90211b663c6a087c3372dbd042600280730e19040eb22800482030be4c5a40e9a22202347b840b5800a0f041df80c6811f0014133826b04e6496c855402f800a4a44000806b283a4bec202840122860074246847f090e023c31f80e929a202d4a5492ff0ad6072c3f78165049e05fc94c93910afe46cc32f85b70192516418980eb050a0d44132802f048a0db45708ad7159e2b8c5668ad915a61d8435e86f1075a22cc45b82d710d22442075d2d5000902d60028401090e023c05a80e9800a023c2008487080a0074344989925fe02942bb85c4811f0014202801d08025074035929101d60404081844902ca4f9421d808f2e5235da047c101011e0f6c140810100d61004948941d01d6040c224816527ca023c1ed91431832) (ReplayFast.packedGroup 6 0x51c024800083471d1c5f0875f0eda2f92084c10900d61b7c19a81fb03ba0932059c06d1482068c51987630ede1da451f8a37147a478426280b28347089407c832f016501b603680b4816727bc50d8a3500fe0272036c06d01661d4422885490cc61534063419b80da02ccc274015805e00540bf89ff01f25c720a0c0eb004e066a082c5630d6d03ee01780fa81e301d40e391bf0811037e17e830907b9033e12285e6811f1dbc5c740378ec23072017c03724d2037c017860f0ab204b404788fd01e215b409880f7038e08e2047c5cf09d2033c035808f01ca075c398408f811e183c2ac85cf09d615b401b81410e7a07f43608906811f183c2ac812d0262173c27484eb019e057447e806b01d608b4130857d0e6e079496b402f805e068c0df800501be023c80b8f55012609ccb5a97f921be41640829694805f068c2b6806b000a037c04780371c123d5401496b511ca437c01795f4837f068c0f7800501be023c7aa96b521bd068e002808f006e43c20bed1af1ea209ac845408f811e57d433981ab0b5e068c0be80371ee1068eaa487af0f2615b406f8245084a0e042f990cf025e1b9c97e408f82fa037c01b8f71220a36cc9df808f223505f606f803b048a1094ada858928361a0c43b815984163d7a082c03703560414afa402984e600a209dc179025b0f048db817081e30f6c58280fd1922009c0d940e788765a8c91c40e381f209144f640e181f227ea01bc56d03a600dcc7786df0d4217640fa848b17c500de07095f501c619cc01b81bf03a6145caa487af243e1eac41880e701e2091412a82bc81e3550c2c08afa81cf099c078954281c706fc070851703a657d400284ed09d213ac1678213006e19cc073822b11ca038c97640e7806e1764afa8689059e19cc0be8341048a039c135964f0f5e1e9c90f9135057a0f4c0499017292e4162073cff1206e42348448159211d038e13388cf02761102070c0e7034657d4002803701c2405c115848b07b6239448085290c622ba2070c0e703a600dc0d195f50d121764002812d202243ac1158db301c2038a096c1a307a6039cafa86890bb235dc0028561161e2cec1ed87490e72211480a40e783a657d434480370bb206fc2768d77034604d400280e703b243cc82c8db32542437c47281f90355039eafa8689006e17640df84ed03a6068c0738005059e084c8758db321b201d43c180e100aa038c9e3812c83b30f4c85f85612aa2415a0d1c1d92bea1a242ec81bf1aee13b401b81a301c60f6c0f341a3806e1ce447f85290b02068a0f3c51111ca36640f4904a83b357d40e980370ce659320dfd5f5059e084c21d4037806e037e2b681d281b7595c0568001013a012ca9d403781be109412280372bea572c224850b2bea1a24b1181ab033e07e406d83db27aa641c18f40df848a57d434480051ea63d54ae5844907a617647a78d770ac21d240f48bb50202079a01bc1bf2bea0b3c01c803b006e00146848f2f01be3c3a0dfd5f50d1219cc12081bf084a17647ae8f5f1aee3d640ec8410837f57d43449755257e3dcc3d083d30fc206fc78c89031e5217641158f6b1e8e1584b6b41bf826a57d43448d211ee60b3c2b685d904263dacae881bf1e5109060028f4b2eaa3d4a11cc245002508d61228b46844308840b24225835a0f7207cc1ad01f10876344817883273dbc7ad819303560dcc0cf420b8b5e06aa101c2bf0b9d080697b802c82d301cc0b480c483f704240b241f5861e0bf403d880883cf0cb40b241dd80d2032c0cc804b02f6030a0e9c0cb0899073e17e833324ea0ba4a6e41c983f6641a0e3c225066a05920e1caa500fe2e4a0dcc43b0a161974345416f87b606140b788e516262c2c58687c3081a3d5c2388f1082df0f6c0c288e51611054e0a9816e833301a406580c4826f10942c7813705a9063e2108a5c82f702642b98000829b09f4605407b80f6053202ac07b00a9059603d8250812f01ec1254001812e000204cc0990001025604a8000813b02740004147828e0002024c0490001032e06580008097012c000406980d2000207dc20b0309033657f80cc81b710e407d40bb81b602ea036c06d1aed043e36f810e82830574933413d848a225a044c303011104ee0eb8426812f01a404b409980d2026204ac069012904e60b497b682670574962412182ae2e8208dd8ef1c5103fe0808b05032103f6075836d03e903e619683dc81b356b425b94c88177009406c81d480db045c03640b38a7e151c2ef80c6809b013428e40778c12640202fd4f72cf2031a028c125018901360a9819904b6031a017c17b1ba606243454023830a0604027892a8027073c4e84005805e01ac0118077000a63bc0d581ef0cd2181c10e400580d6507403b805f005e166c01180bb009a00040028245049e0144b0d801307a603e47ab80b30ac600b4224862d1aee145207cc04d00020144002941d004601dc00983d3005e586c035805f2a4602ec122824f0166521421184491eca158c5cc4077805e008c03b961b283a01340008005048a093c028868b00260f4c059cb3f0d0e1b0c8038b8e8027004c09a811a80ef00140179199004650740268001048a093c02881ab03de15d492185bf230a51a417c93fd03ba065c8f1868b07b23c6cc458a908047001402880fd00ee02cc0118f30816701dc07e941d009a)))) (q (q (ReplayFast.packedGroup 6 0x170204ac12d1aed017e1828053006300540658449098a15ac09d80311aee0cc48d391e32fa60ebc064802704ba091402f406d895e067a033c1e3013e0322032c44b0972067a031d0f70842438a02fc015019659944928ae30ebe2b82018c0150892032c2b584c51aee00c202ad031222a43bca608f6e80a7005406590070b861b0c122805500a62ef45e285cb174501565d68bab0b962e62029d0070d861d8408c8bc70b962efa028c2f7060a091c2df404d80fe12f400c4037809a308c01b8c24809b013462c876f18e901363b1839a806300c402680510ec608ec6374051956a31b403f8bca809b1de4159876d17a500c600a8449019600c40268c8b0ebe070a026cc230ebe3092018d2b3154601fc5c7402d83b6045c3aa402183462f845f3877917fd00560178051005a02b413380050042031400a8147005e0144056876b0042036c13381412a420f4c2b18031009a15ac52482a301f21c5c511823d1e6d0136017805104ce050406d80210062069c05695210ac60f4c00a876b00d609ac0318273255e061c6e3903f025e030c063812525f2009400e82df24e100c602880ad006209ac13990a31b3240fa018c02f015a0144a90803109b601341368def03163cd2026c02f00be014405695210ac63dbc7b481930e92063a018cf2704da3c7200ac02f00a202b43b5802104ce0504016817f009a005403481a901de0eec018401587a60052026c05104ce0504016805f0063324c0eb81be804305a40288267028200b4056804d0ed606941a2823102ae017c07781750042098c21c80312576030a018c051015a01343b5834504ce05a40d28157028208c402f802d01de05d4010806b000a02fc0ad80530062015404e810f01f5008602880ad005a009c01080c300a6019411281d7065e08d404a406580a200b405681292b66019a029c06501f204a419391a50d260bba026c051015a182402980c303520132029c267004e01a41319907048a0d14029404d805a014413386090c760134036850b00ca00140b3815f266603bc36183db00cd036e028802d015a099c002817d119e1824285812101b60d1413180ef004e057c06140db805e001402880ad02fa00b413380c58c1218ec285814b12e502b6056805104ce00b4062806d0452089407c8bf4818b02b402882670212225410440ad80a2099c016806b028201b407080e3003a07fc06280c303ca08a40e986df0d8615ac34580db0372165caca80ac81c7014413380e301c20744036954100cd038e070806d005a59ac11440e181c203e4028826724f60c9411240e180da012c0ff8225066200b411a40dba3d6019e114802d80d601441338169005a0744033802f060e0c2417b815703225aac3a04067805e0f4c016806701b60f6c3a081130a16058c4ff40db805e01441338141005a5814c658231070a1cec36486cd04121a2c0704067805e0144133814123460f4c01681273196036c0bf89ff00ce03e462581132f22082206dc02f005a632cb6c952f01f24794b3589e480cf0df41b889fe807301ac0ee402d805e1c3c0288005005a00e413983d301b61dac0be952100ce158c0c38e250546060c26a856b2781036e017803900a20f4c13381410c12168cc8382450d0e28a40298a1d23ca075c1b894cd3171019e0178051000a05f4a90806380c65522030c0690352030c0cc814b01b500e60288267028200b40a3816d00d2030c0c38039005e014413583d32a9227fc3d6817f0fc2019cb048989213500e60178051000a05f41e9850b024627fa016c05104ce0504035800500c205f44678d090c120484036802d00d20664061814b02f64f0c06d402d805e0014797823f1ea619fc7a6990700725d54058802d1e9d0186017805104ce05040308f331eca19fc003823d2246641c2d18c070f990186017805104ce05040308f3904da09a42b18f6f1e8e142c39784d3047e1a1c2c788631e32051c89199070f9901860309907048a109450f4061acea05b438783d3260201a40618187028e018479a8f150b1e2fba05dd3f3110902d612280b397a22c1a028c02f016a02cc02881d700da052c05d80e3023e131426181d308a61b0446b88cd0c620d24088801d03a9038e05a814700a2075c08483d3027d0146036802f016a02cc03580e306aa297c4f2856b11ae233431880bb03b2081c088810d003a047c0a4805081c702d40a3806b14b208a40d6810101be03e4a1e80e3168d05b611280f9065e027207dc069035202748a7868b07b102d607d80b502da066c114822501f20cbc04e819b02da08a407c823481c701fc071416d805e066c05981e90dbe075c0f381f9037e0de40bf81fb02da055c1e141fb805e05fc032806b02d20c420f3c33503ae03ec0cd80b303d207e40f2828101a61a2a0f2c1e503cd07e607d80b483af0cc411240fb833602cc2b580fb03f22814112833116b5066e01780b303d20e1c1c881d70ad627fc502876f0f02283c505819b0a4d075e01785a3016607a41c381d7089e18c41c2839114cd07a601780b303d2476c22741e9805e07a41ed8185016a07e62b58b6883d300bc1ed8185037d079e47a8a2d0566294a0f2c8f50ef21d7c52a41d9805e1a4c34e873a83af59bc4e980c683a7074c52a8a530ec229220e9c1d314e21dec53141d38ec61dbc53041bf941e27fc3b18a0c828f) (q (ReplayFast.packedGroup 6 0x50c008804d006e0e12026c56b160a1a2c4ed402180d603fc010403789e2359a010c02f006e0084008804d265e0e12026c021003200c201bc02f004201ac00c80110dfa0e1407f80318d1615ac4ed40218c12004439a872f00d6174c35891b100420072012d1e32fa60322010c06b035616e40c8401d805e0044397801900261a1c122801d23ca15fcba496aa803b2f245e6876702a9006600886fb077661f4943802f002a1b8400891df23460c1c17f82f7032a007401286fb30fa137c0098019071a0e4401096190a4e2774088807b15e6156c26840218e6a18ac46f40198022468c18291df032a1b8418382ff05ee009c0c84013b20e0142008c01101be04041ed8013065a2c1428c805100be025a008c011002a032c002804d003201c402983d300fd006600c8015019602240094019809a004400a807107a600842b18019002600dc0188077019600142248253186210943e1404d802a0f4c010856306b100de0088015019601c41e98021000a014c7b780370cfe4acc4be4011802a032c03883d3004200640098233009a47bc08287af0f56487c3cf80112296020c031901d220619fc15e82bb04ce5d0c143927d2a5e0eecb35805480c7020c00a80cb0026026c03180548107004401080130466005406591ef0f561e7c04181870366015c91f40118042005406580710106061c0828013046601340028019012259ac0e3809f07920584809809521d23ebc0c591930021027e00a80cb002602440e386e7004247bc3d7884f243e08cc02683d30ac6001404d834f21de19fc15d87890c9230f204dc0132cd60cd436f8021002a032c8f787af243e020c0c3823307a6158c03580190062026c31e826705060ad404b82870169026e00a80cb038e59ac2248c310b9630ba048c0150196004c02a809100c50256002834f25fd024600a80cb00aa004c119804d000a0f2497f8094811305840e48d7a80430084038c0150196004c03a808900aa00b40f181db00e203cc048402d9aee06540164089838e06aa010c3d3004201fe01b8687183d00de0188015019601ac0098449006e307461186e10ee6308419a82210d1601cc0d7809f092500c600a80cb002600c42248689006e018e039802c806300540658019002600c4b35863d0506641a018c0912566308c3b88c208043018c00280150196004c1198021009a00c46bd990700e600b402a833504424682031c005002a032c0098233004201340188281003101361398106804300bc0104031805e018a010c9e91e9900660178031030200841e980150196004c5878b190ee62c5cb3581c716222c4c2e58018804315ac017803103020014009804d0042596c04a80552cd612fc1e98a7e80430054224809b012a00bc00a8449006206040098055004212fc26281f7021a0f4c017803103020f5c58c875f1635013600a8449190e026a018c02f011200c40098015000a032c224809b00fe02e405e804d00aa02cc25c84bf038e13140cf866f015a2c040b780bf016e039a05fc01300aa59ac0a840b780aa1b1c009823325d2008412c8357020e228a03fc089002a032c035801300fe015436f83350442059405ac305035d02ce0188089002a032c02a84bf0972536400981c72cd61b7c224809b00d637b421c970d2b2902b60178185004607c49dd409b802a032c009809b03b60c1417b80968137004c02a966b0e4e05443b58020811315ac018c02f0062071410b8152806300c40098015019601fe0ed8073860a0bdc0b240318026005407b86df066a1bb434c86c50196071c110990702ca06ac0448073043e12c49dd8c170991004e00a80cb0062004c00a824500fe026c5e787810efe2ecc2248bca813700543ba87790ef657f45e4407f802600545c88b930ee21dcc5c784491711015600a80f708920f62018c03125fe0152038c543033d00c600a803100a211241ed8013016a0ed4038802c80ab0054028801300fe5c6402a84490169015602a807707b501fe018807107b5015601883db00aa01c60d9802701f9004682f801120a901560179719000a0f6c00980710d0a19fc88a90ef1ede443c6cc805520e605d406640718d1601440099719019d014606580148063005405e8199002a00c422480130062013402886870bcd014e7a884211eb50146018804d0026014403f809a80a301348f1832f002a02f405b82ab152e2a643ae8a9a809b151c1e04031848a0ecc00980b3013e10ec307802c80332ca4584877b163d004e018801903de004c08083310a26469c8f183af02e2014a009c01903de01ac00286df00a20134307815d036601c403980ad0d1210ec00985c910ea1d4485e81bd07be1bac2de40ad809a01440d9802701d601c40b8815d0c1e0054065801903de01ac36f866b03d646fc0de832b01e21c9c1bc82ac809b00c42258051003214c4009802d30fa0eec0ca802706c21a2a009c031002a032c0098037009a155a028c01900620054065814500a200b411c4051803200c43078015019610ec122854d0025006602880bf025a05743078015234e00c40658013006e173c03f8019066e06d4056811d02ce04e205fc01500a2469c01880cb0eb208e2028c30505ee055c04a80ad00a1017e0e8827d0321014600a80cb00a206ac018805f047102b6017809500d604c42e791eb0d321a5434b84f903da) (ReplayFast.packedGroup 6 0x1a4065800703ba0684889989900650056017801100120f2c1e888e5002e006488890291c7238f400a9113000e17e409a97f701ae43ea00ac15d039600540cc4019802214ac02080a107c65304aa4855f09aa17a481987af0f4e36441399725242e1fb481a917b002240cc389846f1b16363c2fd861701da034c0e5880501963ff416c819c802f0044004804111ca185400d8019298255242af84d50bd2363c3d387ad1b2211bc8b78085002e40d437985ff01da22ac32d4019802200bc00488e5000a0064117911280330044017902924361e9c89a949720d6001cb028014802f004405083e328da518c81a4015802200bcaa487ab0f821e7c81490a1026a010c70083f52d7d004e00883450c12021408982632c464262004c02f00220f1c1e588e5000a004c7aa817f002a005c049800904e609ac1a290f10226423a004c02f00220014873901724361eb43f080cb0abe45140c3916f271a4d5c35c870f0f5e223c3d3814f01420d140b890f3001243c419e828100ee11245eb4009805e004400290e709aa211c865800921bd005e0088005202e00540658f5503de021a00ac02f0022004c00a8017012500560178011002605fc00290e7202e3d5490d87af243e3824035855f002a01a40cc81dd01860a1c847818702be09ac8e8812f013a08cc15b850b310d00560178011000a439c2af901700263d5490d87ad0fc21eac3cf87a7007a028409a9145030e060c06190df00ae5acc04085f7047a2c0c8474013802200147aa8011000a405c90d87a7226a004c049856b03de437c00a802f0022439c5028177036e556c82c4015a9e6032a009c02f00220014873901724361eb48b787e10f561f043d3913511ca0f149ab855f292e1c3c82c8013019645140c38345072a45a40b54013805e00441e2800511ca439c90d87ad22de4d5c38787a7226a525c82c80a1119200bc008852b000a439c98a80d321e25c94879401187a600bc00880130b461cfc36091d7002a032c34383db048a006400e89e7183d00760178013002a00443a085a3238e4dd406599070e7e1b041ed806b181e1a243188449003a2d240c2802301ea00b200ccb8b172217845c24013802609f401780190026004400f86cd004d007e017802b004a00640098011002a54d4a9798cb03a2072c1c2820f003e00c401b8021194e574c1a28439017a05ca01bc02f002a004400c801331960e1401581cb0412014c224911d0ba100c600891df032a468a015c02f0032004c00886c9004f632c39d40258032014c008801307060e1c0028025085254d410498c50191009600a801106e20e1c00980bd24f90066009801117f6006400982830022142c0128205176e004431684d3003a00540658005005e276c2ad80110e1e1a1c0138c6b1b92109421181ab1e96389486b40278d0e091464640258a1610e400982830032007400a80110e6a18dc5af8449004a08241c78b48804b004c1418019003a004439a8b5f002a142c21c86370892032c035872f004a094c4a4802731ce00ac016c04f0dde073c0b24027802a032c035802103ea5652012c0150a1610e400982830c6e1124008873516be006400e962331ce5814010401d802a032c03580110dc2477c8d1802d00e64a3494e401980260a0c00887350e5e1a242e7860322be01acac9899b0445004e00c8013043a00440098051320e0914012801d07220f4c569401d8022004c012802f0032004c0088015026605e4380837d08920e145a440198026057400980510022641c00e8019004b0e1c1b88132803b004c008849300ce009c0724019855a0e441be81328027005406582450d0e00941e982bd0ff61ea4927801300320914343801d002200941e98037057a1fec3d4803100aa001402681371e9d00c600291ef084a3d4a012c02f0d0e0914018801300320054002801d004a011402a8f4f1ec2158c02f844905e1017e2128b9e80ab00542b08054809b00bc79980b11e690116008870f002a09ac022804d00ab1d240518bcc809b00bc84d8e2509a6142a022c02f0ac2158c84d4025803a0044387802504d601142b090a4804b00bc1e98267002600940358005003a00443878f651ea63ce47b58563094e3c640c68f290316070442f9278808b00bc13590a50156427a01bcb85070e2dd2018c02f0d16001400885ab0026560c01780110d825342010c02f02fe2d2200ec02f003a001400885ab00261a2c3438245177201142b18154803b07bc00880310c66004c00c80250e5e01ac31487bf09de091439a86b10af218b40108687003a2f34198856b011e0ac2018c0110e6a1cbc0098019004a008417c801500620cac19881ef0ad6170c0268037072218c4156404d80d602f41f68d66806f00bc12282a507a6158c5be8b9517162e045c68b730c92078484f40318502004439a80130032009401082f9002a01ac1228031006e1124312962304c60dc46ea40378c6e4fc4c0084ad082d00c6009802500420be42e185330026009401082f90b86004439a872f00d618942e99714804b001437186930d3e1b7c2d48bba804300448d8801100420d5400c82810061008600c8021004e00dc02680250061014e01791c9002101368d88010806f0084008872f0e6a01ac0f99164804301ac00c8011004200dc39787350a16182427786b1236201b400e4037805e))) (q (ReplayFast.packedGroup 6 0x9ac05487af0f5a487c3f08051008204bc119809c8027061c006400f850e002a006c0050012030a005c0030331002600180ca800b01a4001c009000a000c00d95b5007900260028003000a00240d585af027a006a004c683000b002400d803523de1eac3cf800b257e0012005c009003601648f787ad0fc201540f780110abe0234041806708d2015c0c3818b032e010c1438033005a008a004c00b048a109400e93f7001a004c0049907004a017c344800f00ca22c456f40098026067c25281ef0016007427f802b0012099c03d80290d12588c01d4029833e12940d5844b014a12e4172807100de15d401786388013004c0cf801d084a002c57d80090b0219cc2ed844b0972560c5f4806100e60a0c93b4013801a002c00e84ff084a4fdc01b80470099003600e84ff084a4fdc33e800900f6004c018800d006d004e00e867d001201ec13384250c7e002c27f93f7033e07bcb1184a50a16004c014403b8a1618246538029918e018a00ec03b0016005c02e959900a601ac014801d2eaa19f401e81ab0b5e22740408026805301ac02e959900a61094122803b00161a242e7860322be058437f826706aa00a401e92bf06d61e8c2c7921f004e0104027952f050e01fc03c866b23e20832014c1ef0312017c03e8029320d01ae00b8425048a00ec005858106d60fec01e88350356067c0f7921f0f2616bc2ba84a50be200bc339867d003a180c0ef8d7b03b6099c4468287008100ce11e826b2c9e45f4020402d833e12ac03a8953277601dcb11400d801a5664019402980d600b2001c00300510216035817a8107000c33b40118022024a017c06b04ad001e0178006810301ac108407f805e303a03ec02f01b901ee008890080f300bc8e3407780d60a5a038c06b27e101be03593f280db00bc0bf406780060702031c02f09f101860018c2080bf000c5c2405d805e00447b3405b802200bc88940058022001486f4059800a00bc00890e680af0014008901680ab00440028e0880a7004478d4051800606ea026c011220d011600890428087004400290588083000c15a403d80223d7a01bc011213100ce00890208063004401790fa8057004408d402780223cea012c0112159008e0028011211d00860088ffc803f000c4ff401d80223dca00dc00500223d5200bc0111a51002e00595e70022441400e80030016005c21293f7003619f4976826725d200bc008911121560b140e89033282a06aa00ec02f0022000c005801700ea4444aa487ad0fc207bc0d98093030e52da00dc0112235005e0178003000a002c8718245002e436c03a81ef21d247bc2af87af0f5a4abc90f87e10382061c11381b30cfa43ba00bc005001636cc9df90ef020605f2005c0111ee100269768003805e0044004801911ca002c00b804f05c6006cc7781ab033e07bc25280d90126007401a801f222203a405390750abe11a4001401f805e01ac00f87350175007e1418d7b02990076008802f003607bc04988e5002e00240cf80d909361294171800b1ece3dc4795855f0506007443597691ee6180c4428d7a803b13542af83c524ca1f3c28482c70e1e1b5a00dc0110012239400b8019000a006c7aa8f5f00764afc3ce882f2eca086a00dc00911ca005c0058019006a006c05387ab0f3e4afc006c011003200d405387ad0fc21eac3cf87a7226a0b8c027806b0236441400682830126080c100401b805e00440048019006a002c00290e7222243ec03c97552225005e00880090032007401a800b11ca001400b80a70f561e7c00d92bf21bd006e008801d0012006401a80a70f561e7c00588e5002e006c95f90988037007400d8008803b004400580090032239400280171eaa3cec1f58f5e802f0044017806b31de06ac0f780171ee202142858281031a06c4c1b85be802f00440f78093033e126c00c8005002e007484790f104d6007c04290f2803f004401a80a70f4e211c2af976920b205d410a401d802200640f78093002e157c26a8e250e1e00d405387a7108e067c24d840b003642ac00790ad2ed2410c1408012801f05840078d7a803704ac00c4017802200bc00c800521ce04ac850400d805e004487d855f0bd211a44b596f720c5002e008800900320014341800b1eaa56d40ac813c801700bc0088683001200641228005078e0f4401a827322b65ad491287af0f4e1eac3d68287242e211c3cf883122de016c8bc90e71c0e380c86f819f03de065c24d8093030e157c26a85e9021634fc006800b0a721ae421580170e964d6445b88b90b0621bc3f2821901a900660658146802f0f1c1e8805d0229003600882730d0646041228035014e1eac3cf805b0f5a1f843d78793243e1ec43d380a1078e0f4405785f9001a09e4045871d0e26160c037880f10de073445083e709ae0354b9287f10c9601f2005c7132f81002600580090032005601780111a52032c03480c3033201ac002817b00960162004c01100163c6c004800b005e0044acc8f668017004400483c707960f4402080150126005caa487ab0f3e1f0400c800b0022024c0f792bf2041006603480cb03420182005c471026a002c06082af2989002e00895490f561f043cf80411bfa11c48fb81352fee010c06091210016034435e808105ae08dc402880f03de389a00bc02f002201ac00290291c7e15ac0f790fb2fee) (q (ReplayFast.packedGroup 2 0x6c02595490f5a1f84028812f00010036004800b000600340078027002e012c042400f80060014004816d001e012400e8015034201b400f40078006001c02d400f801600340018009001e004c04280990002005c119812f04d60104b8d80508037006c0018055003a00e4011401d8026003c0048003007e) (ReplayFast.packedGroup 1 0x180190016004c0028009001a003c0ae80070036000401094c1058200440d080448003004c0018009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42166 : (runProg 6 (evenMask 217) (s42166,get4 s42166 0) p42166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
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
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  intro h8 h14 h16 h24 h38 h52 h70 h80 h85 h88 h100 h102 h103 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,Z7239,(R u1 Z3 1)⟩,⟨Z926,(R (R (R Z4758 u8 8) u14 14) u100 100),Z926,Z926⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5532 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u37 Z2714 37),Z6564,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z162 u8 8),Z3816,Z7519,(R Z162 u8 8)⟩,⟨(R u85 Z1130 85),(R Z4917 u14 14),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u108 Z2147 108),Z5849,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u52 Z2870 52),Z6746,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z498,(R Z4128 u14 14),(R Z7790 u128 128),Z498⟩,⟨(R u91 Z1384 91),(R Z5124 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2335,(R Z6038 u70 70),Z2335,Z2335⟩,⟨(R u121 Z3138 121),(R Z6896 u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4532,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1538,Z5341,Z1538,Z1538⟩,⟨Z2541,Z6224,Z2541,Z2541⟩,⟨Z3283,Z7048,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3599,(R Z7264 u128 128),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),(R Z4790 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1822,(R Z5714 u100 100),Z1822,Z1822⟩,⟨(R Z2779 u38 38),Z6596,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3858,(R Z7556 u128 128),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1194,Z5005,Z1194,Z1194⟩,⟨(R Z2195 u44 44),Z5874,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2937 121),Z6773,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4255,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1402 27),(R (R Z5151 u14 14) u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2376 u102 102),(R Z6096 u70 70),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3178,(R Z6923 u70 70),Z3178,Z3178⟩⟩,⟨⟨Z765,(R Z4588 u100 100),Z765,Z765⟩,⟨(R u27 Z1559 27),(R Z5379 u100 100),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2587,Z6272,Z2587,Z2587⟩,⟨Z3355,Z7090,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,Z7318,(R u1 Z42 1)⟩,⟨(R u52 Z1005 52),(R Z4812 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1971 37),Z5748,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2810,Z6678,Z2810,Z2810⟩⟩,⟨⟨(R Z347 u69 69),Z3890,Z7703,(R Z347 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5065 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),Z5968,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2973 121),Z6834,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4328,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u85 Z1475 85),(R Z5187 u14 14),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2412,Z6127,Z2412,Z2412⟩,⟨(R Z3208 u128 128),(R Z6986 u70 70),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4656,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u91 Z1598 91),Z5408,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2644 u116 116),Z6381,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3415,(R Z7136 u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3745,Z7368,(R u1 Z99 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4887 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2102 121),(R Z5776 u100 100),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2839,(R Z6721 u70 70),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z447 65),(R Z4032 u8 8),Z7754,(R u65 Z447 65)⟩,⟨Z1347,(R Z5086 u14 14),Z1347,Z1347⟩,⟨(R u37 Z2291 37),Z6010,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6871,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z651,Z4444,Z651,Z651⟩,⟨Z1515,Z5264,Z1515,Z1515⟩,⟨(R u16 Z2445 16),Z6164,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3267,(R Z7022 u70 70),Z3267,Z3267⟩⟩,⟨⟨Z901,Z4717,Z901,Z901⟩,⟨Z1659,Z5460,Z1659,Z1659⟩,⟨(R u52 Z2661 52),Z6522,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3472,Z7174,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3568,Z7246,(R u1 Z7 1)⟩,⟨Z931,(R (R Z4763 u8 8) u14 14),Z931,Z931⟩,⟨(R Z1763 u102 102),Z5552,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6568 u128 128),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z166 u8 8),Z3821,Z7526,(R Z166 u8 8)⟩,⟨(R u24 Z1154 24),Z4940,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u108 Z2155 108),Z5853,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u104 Z2888 104),Z6753,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z506,(R (R Z4152 u14 14) u100 100),Z7834,Z506⟩,⟨(R u91 Z1389 91),(R (R Z5138 u14 14) u100 100),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z6064 u70 70),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z3149 121),(R Z6901 u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4548,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1542,Z5366,Z1542,Z1542⟩,⟨(R u52 Z2553 52),Z6228,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3289,Z7054,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7282 u128 128),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),(R Z4795 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),Z5721,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2784,(R Z6600 u128 128),Z2784,Z2784⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3868,Z7564,(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1206 24),(R Z5020 u100 100),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2203 108),Z5946,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2941 121),(R Z6778 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4276 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1423 91),(R (R Z5155 u14 14) u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2381 u102 102),(R (R Z6100 u70 70) u128 128),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3183,(R Z6930 u70 70),Z3183,Z3183⟩⟩,⟨⟨(R Z771 u80 80),Z4604,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1566 27),Z5386,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2591 u116 116),Z6286,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3373,Z7118,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,Z7350,(R u65 Z63 65)⟩,⟨Z1029,(R Z4852 u8 8),Z1029,Z1029⟩,⟨(R u104 Z2057 104),Z5752,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2824,Z6684,Z2824,Z2824⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z3979 u8 8) u14 14),(R Z7722 u128 128),(R (R Z352 u69 69) u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5072 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z5985,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u121 Z2977 121),Z6839,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4356,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1483,(R Z5191 u14 14),Z1483,Z1483⟩,⟨Z2420,Z6136,Z2420,Z2420⟩,⟨Z3219,(R (R Z6991 u70 70) u128 128),Z3219,Z3219⟩⟩,⟨⟨(R u1 Z833 1),Z4672,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u24 Z1617 24),Z5412,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u52 Z2649 52),Z6393,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3434,Z7143,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3750,Z7386,(R u65 Z115 65)⟩,⟨(R u24 Z1106 24),(R Z4899 u8 8),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2117,(R Z5782 u100 100),Z2117,Z2117⟩,⟨(R Z2853 u103 103),(R Z6728 u70 70),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z475,(R Z4048 u8 8),Z7760,Z475⟩,⟨Z1353,(R Z5091 u14 14),Z1353,Z1353⟩,⟨(R u101 Z2307 101),Z6019,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3075 u44 44),Z6876,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z663,Z4464,Z663,Z663⟩,⟨(R Z1526 u14 14),(R Z5276 u100 100),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u104 Z2463 104),Z6177,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3271,(R Z7028 u70 70),Z3271,Z3271⟩⟩,⟨⟨Z907,Z4732,Z907,Z907⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5467 u100 100),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2665 52),(R Z6532 u128 128),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3489,Z7183,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z7252,(R u1 Z12 1)⟩,⟨Z935,(R Z4768 u8 8),Z935,Z935⟩,⟨Z1787,Z5571,Z1787,Z1787⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6580,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z179,Z3825,Z7533,Z179⟩,⟨(R u24 Z1158 24),Z4948,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2159 108),Z5860,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2929 57),Z6759,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z510,(R Z4172 u14 14),(R Z7841 u128 128),Z510⟩,⟨(R u91 Z1393 91),(R Z5142 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2358,(R Z6078 u70 70),Z2358,Z2358⟩,⟨Z3161,(R Z6908 u70 70),Z3161,Z3161⟩⟩,⟨⟨(R u16 Z732 16),(R Z4564 u100 100),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1546,Z5370,Z1546,Z1546⟩,⟨Z2558,(R Z6232 u128 128),Z2558,Z2558⟩,⟨Z3322,Z7063,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3635,Z7290,(R (R u65 Z34 65) u69 69)⟩,⟨Z985,(R Z4801 u8 8),Z985,Z985⟩,⟨(R u37 Z1885 37),Z5733,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,Z6664,Z2794,Z2794⟩⟩,⟨⟨(R Z321 u8 8),Z3879,Z7691,(R Z321 u8 8)⟩,⟨(R u24 Z1216 24),Z5044,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2222,(R Z5956 u70 70),Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z6800,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z567,Z4293,Z567,Z567⟩,⟨(R u91 Z1427 91),(R Z5171 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,Z6104,Z2392,Z2392⟩,⟨Z3194,(R Z6950 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R Z775 u80 80),Z4620,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1584 91),Z5400,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2600 52),Z6357,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3380,Z7125,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,Z7356,(R u65 Z70 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4856 u8 8),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u104 (R (R Z2061 u102 102) u103 103) 104),(R Z5767 u100 100),(R u104 (R (R Z2061 u102 102) u103 103) 104),(R u104 (R (R Z2061 u102 102) u103 103) 104)⟩,⟨Z2828,(R Z6706 u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z408 1),(R Z3991 u8 8),Z7730,(R u1 Z408 1)⟩,⟨Z1307,(R Z5076 u14 14),Z1307,Z1307⟩,⟨(R u108 (R Z2275 u100 100) 108),Z5993,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 Z2981 121),Z6846,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z639 u14 14),Z4396,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1500,Z5216,Z1500,Z1500⟩,⟨(R Z2429 u103 103),Z6148,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3257,(R Z6998 u70 70),Z3257,Z3257⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4688,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5416,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u52 Z2653 52),Z6494,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3445,Z7161,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3757,(R Z7391 u128 128),(R u65 Z125 65)⟩,⟨(R u24 Z1110 24),(R Z4903 u8 8),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2135,(R Z5786 u100 100),Z2135,Z2135⟩,⟨(R Z2858 u103 103),Z6732,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z484 u14 14),Z4088,(R Z7767 u128 128),(R Z484 u14 14)⟩,⟨Z1358,(R Z5104 u14 14),Z1358,Z1358⟩,⟨(R u101 Z2316 101),Z6024,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),(R Z6883 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4480,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1530,Z5302,Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z6197,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3275,(R (R Z7035 u70 70) u128 128),Z3275,Z3275⟩⟩,⟨⟨Z911,(R Z4740 u8 8),Z911,Z911⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5488,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2670 52),Z6549,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3505,Z7205,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,Z7259,(R u1 Z17 1)⟩,⟨(R u27 Z947 27),(R Z4778 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5635,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2771,Z6584,Z2771,Z2771⟩⟩,⟨⟨(R Z190 u100 100),Z3837,(R Z7538 u128 128),(R Z190 u100 100)⟩,⟨(R u85 Z1188 85),Z4977,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2168,Z5869,Z2168,Z2168⟩,⟨(R u121 Z2933 121),Z6765,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4188 u14 14),(R Z7848 u128 128),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),(R Z5146 u14 14),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,(R Z6090 u70 70),Z2367,Z2367⟩,⟨Z3173,(R Z6915 u70 70),Z3173,Z3173⟩⟩,⟨⟨Z750,(R Z4580 u100 100),Z750,Z750⟩,⟨Z1551,(R Z5375 u100 100),Z1551,Z1551⟩,⟨Z2577,Z6257,Z2577,Z2577⟩,⟨Z3341,Z7084,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z7311,(R u1 Z38 1)⟩,⟨(R u52 (R u24 Z996 24) 52),(R Z4807 u8 8),(R u52 (R u24 Z996 24) 52),(R u52 (R u24 Z996 24) 52)⟩,⟨(R u101 Z1901 101),Z5737,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2803 u102 102),(R Z6669 u128 128),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z331,Z3883,(R Z7696 u128 128),Z331⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5056,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u108 Z2255 108),Z5964,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2952 57),(R Z6805 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z579,Z4308,Z579,Z579⟩,⟨Z1447,(R Z5176 u14 14),Z1447,Z1447⟩,⟨Z2405,Z6114,Z2405,Z2405⟩,⟨Z3204,(R Z6957 u70 70),Z3204,Z3204⟩⟩,⟨⟨(R u16 Z796 16),Z4636,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1591 91),Z5404,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2636,Z6368,Z2636,Z2636⟩,⟨Z3386,Z7131,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R Z7361 u128 128),(R u1 Z89 1)⟩,⟨(R u85 Z1077 85),(R (R Z4865 u8 8) u100 100),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2086,(R Z5772 u100 100),Z2086,Z2086⟩,⟨Z2833,(R Z6714 u70 70),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z434 65),(R Z4016 u8 8),Z7736,(R u65 Z434 65)⟩,⟨Z1330,(R Z5082 u14 14),Z1330,Z1330⟩,⟨(R u37 Z2284 37),Z6006,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6853,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z644,Z4424,Z644,Z644⟩,⟨Z1505,(R Z5258 u100 100),Z1505,Z1505⟩,⟨(R Z2434 u103 103),Z6158,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3262 u128 128),(R Z7004 u70 70),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z883,Z4704,Z883,Z883⟩,⟨(R (R Z1655 u80 80) u128 128),Z5455,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u52 Z2657 52),Z6513,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3463,(R Z7166 u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,Z7512,(R u65 Z130 65)⟩,⟨Z1114,(R Z4910 u14 14),Z1114,Z1114⟩,⟨(R Z2141 u44 44),Z5840,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u24 Z2863 24),Z6739,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z489,Z4108,Z7785,Z489⟩,⟨(R u91 Z1380 91),(R Z5116 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2325,(R Z6028 u128 128),Z2325,Z2325⟩,⟨(R u57 Z3123 57),(R Z6890 u70 70),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z707,(R Z4516 u100 100),Z707,Z707⟩,⟨Z1534,Z5323,Z1534,Z1534⟩,⟨(R u121 Z2523 121),Z6210,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3279,Z7042,Z3279,Z3279⟩⟩,⟨⟨Z921,(R (R Z4753 u8 8) u14 14),Z921,Z921⟩,⟨(R Z1734 u38 38),Z5495,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2703 37),Z6558,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3545,Z7212,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,Z7242,(R u1 Z4 1)⟩,⟨Z927,(R (R Z4759 u8 8) u14 14),Z927,Z927⟩,⟨(R (R Z1760 u100 100) u102 102),Z5533,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u101 Z2729 101),(R Z6565 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z163 u8 8),Z3817,(R Z7521 u128 128),(R Z163 u8 8)⟩,⟨Z1139,(R Z4918 u14 14),Z1139,Z1139⟩,⟨Z2148,Z5850,Z2148,Z2148⟩,⟨(R u52 (R u24 Z2872 24) 52),(R Z6747 u128 128),(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨Z499,(R Z4140 u14 14),Z7794,Z499⟩,⟨(R u91 Z1385 91),(R Z5125 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,(R Z6040 u70 70),Z2341,Z2341⟩,⟨(R u121 Z3142 121),(R Z6898 u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4536,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1539,Z5345,Z1539,Z1539⟩,⟨(R u52 Z2542 52),Z6225,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3284,Z7050,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3602,Z7278,(R u65 Z23 65)⟩,⟨(R u91 Z970 91),(R Z4792 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u52 Z1828 52),(R Z5715 u100 100),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2780,(R Z6597 u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3861,Z7558,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1199 u88 88),Z5008,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2197 108),Z5890,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2938 121),Z6774,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4256,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1404 27),(R (R Z5152 u14 14) u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2377 u102 102),(R (R Z6097 u70 70) u128 128),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3180,(R Z6926 u70 70),Z3180,Z3180⟩⟩,⟨⟨Z766,Z4592,Z766,Z766⟩,⟨(R u27 Z1560 27),(R Z5380 u100 100),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2588 u116 116),Z6273,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3357,Z7092,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R Z7319 u128 128),(R u1 Z43 1)⟩,⟨(R u52 (R u24 Z1007 24) 52),(R Z4817 u8 8),(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R u37 Z1972 37),Z5749,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2811,Z6680,Z2811,Z2811⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3891,(R Z7704 u128 128),(R (R Z348 u69 69) u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5066 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2265 108),Z5973,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2974 121),Z6836,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4332 u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1476,(R Z5188 u14 14),Z1476,Z1476⟩,⟨Z2414,Z6129,Z2414,Z2414⟩,⟨Z3209,(R Z6987 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4660,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1603,Z5409,Z1603,Z1603⟩,⟨(R Z2645 u116 116),Z6390,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3417,Z7139,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3746,(R Z7369 u128 128),(R u1 Z100 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4888 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2106 121),(R Z5778 u100 100),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2841,(R Z6722 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z450 65),(R Z4036 u8 8),Z7756,(R u65 Z450 65)⟩,⟨Z1350,(R Z5087 u14 14),Z1350,Z1350⟩,⟨(R u37 Z2294 37),Z6012,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6872,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z654,Z4448,Z654,Z654⟩,⟨Z1518,Z5265,Z1518,Z1518⟩,⟨(R u16 Z2451 16),(R Z6166 u128 128),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3268,(R Z7024 u70 70),Z3268,Z3268⟩⟩,⟨⟨Z904,Z4720,Z904,Z904⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5461,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2662 52),Z6524,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3475,Z7178,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R Z7247 u128 128),(R u1 Z9 1)⟩,⟨Z932,(R (R Z4765 u8 8) u14 14),Z932,Z932⟩,⟨Z1765,Z5555,Z1765,Z1765⟩,⟨(R u101 Z2738 101),Z6577,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z167 u8 8),Z3822,Z7528,(R Z167 u8 8)⟩,⟨(R u24 Z1155 24),(R Z4942 u100 100),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u108 Z2156 108),Z5854,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z6754,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z507,(R Z4156 u14 14),Z7835,Z507⟩,⟨(R u91 Z1390 91),(R Z5139 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z6066 u70 70),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z3150 121),(R Z6903 u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4552,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1543,Z5367,Z1543,Z1543⟩,⟨(R u52 Z2554 52),(R Z6229 u128 128),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3290,Z7058,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7284,(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R Z4796 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1880 37),Z5724,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2788,Z6654,Z2788,Z2788⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3873,(R Z7565 u128 128),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u24 Z1208 24),Z5039,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u108 Z2205 108),(R Z5953 u70 70),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2942 121),Z6795,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4280,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),(R (R Z5156 u14 14) u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,Z6101,Z2382,Z2382⟩,⟨Z3184,(R (R Z6931 u70 70) u128 128),Z3184,Z3184⟩⟩,⟨⟨(R Z772 u80 80),Z4608,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1570 27),Z5397,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2592,Z6288,Z2592,Z2592⟩,⟨Z3375,Z7119,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,Z7351,(R u65 Z64 65)⟩,⟨(R Z1036 u88 88),(R Z4853 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104),(R Z5756 u100 100),(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104)⟩,⟨Z2825,(R Z6686 u128 128),Z2825,Z2825⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z3980 u8 8) u14 14),Z7724,(R u104 Z386 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5073 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2272 108),Z5986,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2978 121),Z6842,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4360,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u85 Z1487 85),(R Z5192 u14 14),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2421,Z6145,Z2421,Z2421⟩,⟨Z3233,(R Z6992 u70 70),Z3233,Z3233⟩⟩,⟨⟨(R u1 Z840 1),Z4676,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5413,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u52 Z2650 52),(R Z6397 u128 128),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3439,(R Z7144 u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3752,(R Z7387 u128 128),(R u65 Z116 65)⟩,⟨(R u24 Z1107 24),(R Z4900 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2122,(R Z5783 u100 100),Z2122,Z2122⟩,⟨(R Z2855 u103 103),(R Z6729 u70 70),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4052 u14 14),Z7761,(R Z480 u14 14)⟩,⟨Z1355,(R Z5095 u14 14),Z1355,Z1355⟩,⟨(R u101 Z2310 101),Z6020,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u108 Z3094 108),(R Z6877 u128 128),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z665 u69 69),Z4468,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1527,Z5279,Z1527,Z1527⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6189,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3272,(R Z7029 u70 70),Z3272,Z3272⟩⟩,⟨⟨Z908,(R (R Z4733 u8 8) u14 14),Z908,Z908⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5469 u100 100),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2666 52),Z6534,(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3491,Z7185,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,Z7254,(R u1 Z13 1)⟩,⟨Z936,(R Z4773 u8 8),Z936,Z936⟩,⟨Z1788,Z5604,Z1788,Z1788⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6581,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z184,Z3830,Z7534,Z184⟩,⟨(R Z1174 u21 21),Z4949,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2160,Z5861,Z2160,Z2160⟩,⟨(R u121 Z2930 121),Z6761,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z511,(R Z4176 u14 14),(R Z7842 u128 128),Z511⟩,⟨Z1394,(R Z5143 u14 14),Z1394,Z1394⟩,⟨Z2361,(R Z6080 u70 70),Z2361,Z2361⟩,⟨Z3166,(R Z6911 u70 70),Z3166,Z3166⟩⟩,⟨⟨(R u16 Z733 16),(R Z4568 u100 100),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1548,Z5371,Z1548,Z1548⟩,⟨Z2560,Z6237,Z2560,Z2560⟩,⟨Z3326,Z7065,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z7291 u128 128),Z35⟩,⟨Z989,(R Z4802 u8 8),Z989,Z989⟩,⟨(R (R u37 Z1888 37) u38 38),Z5734,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2797,Z6665,Z2797,Z2797⟩⟩,⟨⟨(R Z322 u8 8),Z3880,Z7692,(R Z322 u8 8)⟩,⟨(R u24 Z1219 24),Z5051,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u108 Z2250 108),Z5958,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2946,Z6801,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z570 16),Z4296,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1428 91),(R Z5172 u14 14),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z6105,Z2401,Z2401⟩,⟨Z3201,(R Z6953 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z783 16),Z4624,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1585 91),Z5401,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2613,Z6362,Z2613,Z2613⟩,⟨Z3382,Z7126,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,Z7357,(R u65 Z71 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4857 u8 8),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u104 (R (R Z2063 u100 100) u102 102) 104),(R Z5768 u100 100),(R u104 (R (R Z2063 u100 100) u102 102) 104),(R u104 (R (R Z2063 u100 100) u102 102) 104)⟩,⟨Z2829,(R Z6710 u128 128),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z411 1),(R Z3992 u8 8),(R Z7731 u128 128),(R u1 Z411 1)⟩,⟨Z1319,(R Z5077 u14 14),Z1319,Z1319⟩,⟨Z2276,Z5994,Z2276,Z2276⟩,⟨(R u121 Z2982 121),(R Z6847 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z640 u14 14),Z4400,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1501,Z5224,Z1501,Z1501⟩,⟨(R Z2430 u103 103),Z6149,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R Z3258 u128 128),(R Z6999 u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z866 65),Z4692,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5417,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u52 Z2654 52),Z6497,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3446,(R Z7162 u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,Z7395,(R u65 Z126 65)⟩,⟨(R u24 Z1111 24),(R Z4904 u14 14),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2137,(R Z5787 u100 100),Z2137,Z2137⟩,⟨Z2859,Z6734,Z2859,Z2859⟩⟩,⟨⟨(R Z485 u14 14),Z4096,(R Z7768 u128 128),(R Z485 u14 14)⟩,⟨(R u27 Z1377 27),(R Z5108 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),(R Z6025 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3110 57),(R Z6884 u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4488,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1531,Z5316,Z1531,Z1531⟩,⟨(R u57 Z2493 57),Z6198,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3276,(R (R Z7036 u70 70) u128 128),Z3276,Z3276⟩⟩,⟨⟨Z913,(R Z4748 u8 8),Z913,Z913⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨(R u52 Z2672 52),Z6550,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3538,Z7206,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7260,(R u1 Z18 1)⟩,⟨(R u27 Z954 27),(R Z4784 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5671 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2774 u38 38),Z6590,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z191 u100 100),Z3840,Z7552,(R Z191 u100 100)⟩,⟨(R u85 Z1189 85),Z4978,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2170,Z5870,Z2170,Z2170⟩,⟨(R u121 Z2934 121),Z6768,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4216 u100 100),(R Z7852 u128 128),(R u91 Z541 91)⟩,⟨(R u27 Z1399 27),(R Z5147 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,(R Z6092 u70 70),Z2368,Z2368⟩,⟨Z3174,(R (R Z6916 u70 70) u128 128),Z3174,Z3174⟩⟩,⟨⟨Z761,(R Z4584 u100 100),Z761,Z761⟩,⟨Z1552,(R Z5376 u100 100),Z1552,Z1552⟩,⟨Z2584,Z6258,Z2584,Z2584⟩,⟨Z3351,Z7085,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z7314,(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),(R Z4808 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5739,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R Z2804 u102 102),(R Z6670 u128 128),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z332,Z3886,Z7699,Z332⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5057 u14 14),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u108 Z2256 108),Z5965,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2953 57),Z6829,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4312,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1469 u21 21),(R Z5177 u14 14),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2406,Z6115,Z2406,Z2406⟩,⟨(R Z3205 u128 128),(R (R Z6958 u70 70) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4644,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u91 Z1592 91),Z5405,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,Z6377,Z2639,Z2639⟩,⟨Z3388,Z7132,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,Z7364,(R u1 Z90 1)⟩,⟨(R u85 Z1083 85),(R (R Z4866 u8 8) u100 100),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u121 Z2093 121),(R Z5773 u100 100),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2834,(R Z6715 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z437 65),(R Z4020 u8 8),Z7738,(R u65 Z437 65)⟩,⟨Z1331,(R Z5083 u14 14),Z1331,Z1331⟩,⟨(R u37 Z2285 37),Z6007,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6854,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z645,Z4428,Z645,Z645⟩,⟨Z1507,Z5259,Z1507,Z1507⟩,⟨Z2435,Z6159,Z2435,Z2435⟩,⟨Z3263,(R Z7006 u70 70),Z3263,Z3263⟩⟩,⟨⟨Z894,Z4708,Z894,Z894⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5457,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u52 Z2658 52),Z6514,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3469,Z7170,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z7513,Z141⟩,⟨Z1115,(R (R Z4911 u14 14) u100 100),Z1115,Z1115⟩,⟨(R Z2143 u44 44),Z5842,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u52 Z2864 52),Z6742,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z491,Z4116,(R Z7786 u128 128),Z491⟩,⟨(R u91 Z1381 91),(R (R Z5117 u14 14) u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,(R Z6030 u70 70),Z2329,Z2329⟩,⟨(R u121 Z3132 121),(R Z6891 u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z716,Z4520,Z716,Z716⟩,⟨Z1535,Z5326,Z1535,Z1535⟩,⟨(R u121 Z2525 121),Z6213,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3280,Z7043,Z3280,Z3280⟩⟩,⟨⟨Z922,(R (R Z4755 u8 8) u14 14),Z922,Z922⟩,⟨(R Z1735 u38 38),Z5504,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2706 37),Z6560,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3546,Z7213,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,Z7243,(R u1 Z5 1)⟩,⟨Z929,(R (R Z4761 u8 8) u14 14),Z929,Z929⟩,⟨(R (R Z1761 u100 100) u102 102),Z5535,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u101 Z2732 101),(R Z6566 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z164 u8 8),Z3818,Z7522,(R Z164 u8 8)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4938,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2150,Z5851,Z2150,Z2150⟩,⟨(R u24 Z2874 24),Z6748,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z500,(R Z4144 u14 14),(R Z7795 u128 128),Z500⟩,⟨(R u91 Z1387 91),(R Z5127 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),(R Z6046 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3143 121),(R Z6899 u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4540,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1540,(R Z5363 u100 100),Z1540,Z1540⟩,⟨(R u52 Z2544 52),Z6226,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3286,Z7051,Z3286,Z3286⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3603,Z7280,(R u65 Z25 65)⟩,⟨(R u91 Z971 91),(R Z4793 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1834 52),(R Z5716 u100 100),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2781,(R Z6598 u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3864,Z7559,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u24 Z1202 24),Z5010,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2198 108),Z5910,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2939 121),Z6776,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4264,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1421 91),(R (R Z5153 u14 14) u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2379 u102 102),(R (R Z6098 u70 70) u128 128),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3181,(R Z6927 u70 70),Z3181,Z3181⟩⟩,⟨⟨Z768,Z4596,Z768,Z768⟩,⟨(R u27 Z1564 27),(R Z5381 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2589 u116 116),Z6282,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3359,Z7093,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,Z7343,(R u1 Z44 1)⟩,⟨(R u52 (R u24 Z1008 24) 52),(R (R Z4849 u8 8) u100 100),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u37 Z1973 37),Z5750,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2817,Z6682,Z2817,Z2817⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3938,Z7718,(R (R Z349 u69 69) u103 103)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5067 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2268 108),Z5974,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2975 121),Z6837,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z605,Z4348,Z605,Z605⟩,⟨(R u85 Z1481 85),(R Z5189 u14 14),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2415,Z6130,Z2415,Z2415⟩,⟨(R Z3210 u128 128),(R Z6989 u70 70),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4664,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1606,Z5410,Z1606,Z1606⟩,⟨Z2646,Z6391,Z2646,Z2646⟩,⟨Z3432,Z7140,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3747,Z7383,(R u1 Z101 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4897 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2109 121),(R Z5779 u100 100),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2845,(R Z6725 u70 70),Z2845,Z2845⟩⟩,⟨⟨Z455,(R Z4040 u8 8),Z7757,Z455⟩,⟨Z1351,(R Z5089 u14 14),Z1351,Z1351⟩,⟨(R u37 Z2296 37),Z6017,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6873 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z657,Z4452,Z657,Z657⟩,⟨(R Z1521 u14 14),(R Z5270 u100 100),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6168 u128 128),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3269,(R Z7025 u70 70),Z3269,Z3269⟩⟩,⟨⟨Z905,Z4724,Z905,Z905⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5462,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2663 52),Z6526,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3479,Z7179,Z3479,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,Z7248,(R u1 Z10 1)⟩,⟨Z933,(R (R Z4766 u8 8) u14 14),Z933,Z933⟩,⟨Z1773,Z5569,Z1773,Z1773⟩,⟨(R u101 Z2740 101),Z6578,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z173,Z3823,Z7529,Z173⟩,⟨(R u24 Z1156 24),Z4945,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u108 Z2157 108),Z5857,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2915 57),Z6755,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z508,(R Z4164 u14 14),(R Z7836 u128 128),Z508⟩,⟨(R u91 Z1391 91),(R Z5140 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z6068 u70 70),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3155,(R Z6906 u70 70),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z729 16),(R Z4556 u100 100),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1544,Z5368,Z1544,Z1544⟩,⟨(R u52 Z2555 52),(R Z6230 u128 128),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3317,Z7059,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7285,(R u65 Z32 65)⟩,⟨(R u91 Z980 91),(R Z4797 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1881 37),Z5728,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2790,Z6656,Z2790,Z2790⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3874,(R Z7566 u128 128),(R (R Z272 u14 14) u38 38)⟩,⟨(R u24 Z1210 24),Z5040,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2207,(R Z5954 u70 70),Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z6796,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z560,Z4288,Z560,Z560⟩,⟨(R u91 Z1425 91),(R Z5158 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,Z6102,Z2388,Z2388⟩,⟨Z3192,(R Z6948 u70 70),Z3192,Z3192⟩⟩,⟨⟨(R Z773 u80 80),Z4612,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1571 27),Z5398,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2593 u116 116),(R Z6290 u128 128),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3376,Z7122,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R Z7352 u128 128),(R u65 Z65 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4854 u8 8),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104),(R Z5757 u100 100),(R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104)⟩,⟨Z2826,(R Z6688 u128 128),Z2826,Z2826⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z3984 u8 8),Z7725,(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5074 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5990,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 Z2979 121),Z6843,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4380,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u85 Z1493 85),(R Z5198 u100 100),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2424,Z6146,Z2424,Z2424⟩,⟨Z3234,(R Z6995 u70 70),Z3234,Z3234⟩⟩,⟨⟨(R Z852 u21 21),Z4680,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u24 Z1621 24),Z5414,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u52 Z2651 52),(R Z6398 u128 128),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3441,Z7158,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3754,Z7389,(R u65 Z117 65)⟩,⟨(R u24 Z1108 24),(R Z4901 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2126,(R Z5784 u100 100),Z2126,Z2126⟩,⟨(R Z2856 u103 103),(R (R Z6730 u70 70) u128 128),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z481 u14 14),Z4080,(R Z7762 u128 128),(R Z481 u14 14)⟩,⟨Z1356,(R Z5096 u14 14),Z1356,Z1356⟩,⟨(R u101 Z2311 101),Z6021,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3100 u116 116) u128 128),Z6881,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R Z666 u69 69),Z4472,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1528,Z5292,Z1528,Z1528⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6194,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3273,(R (R Z7030 u70 70) u128 128),Z3273,Z3273⟩⟩,⟨⟨Z909,(R Z4735 u8 8),Z909,Z909⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5470 u100 100),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2667 52),Z6536,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3495,Z7186,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3578,Z7255,(R u1 Z15 1)⟩,⟨(R u27 Z941 27),(R (R Z4774 u8 8) u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1791,(R Z5616 u100 100),Z1791,Z1791⟩,⟨Z2753,Z6582,Z2753,Z2753⟩⟩,⟨⟨Z188,Z3833,Z7536,Z188⟩,⟨(R u85 Z1186 85),Z4950,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2161,Z5863,Z2161,Z2161⟩,⟨(R u121 Z2931 121),Z6762,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4180 u14 14),Z7846,(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),(R Z5144 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,(R Z6082 u70 70),Z2362,Z2362⟩,⟨Z3170,(R Z6912 u70 70),Z3170,Z3170⟩⟩,⟨⟨(R u16 Z734 16),(R Z4572 u100 100),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1549,Z5372,Z1549,Z1549⟩,⟨Z2573,Z6249,Z2573,Z2573⟩,⟨Z3327,Z7066,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z7292 u128 128),(R u1 Z36 1)⟩,⟨Z992,(R (R Z4803 u8 8) u100 100),Z992,Z992⟩,⟨(R u101 Z1898 101),Z5735,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2800 u102 102),Z6666,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z323 u8 8),Z3881,Z7694,(R Z323 u8 8)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5052,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u108 Z2252 108),Z5960,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2947 57),Z6803,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z576 16),Z4300,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1429 91),(R Z5174 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,Z6107,Z2403,Z2403⟩,⟨Z3202,(R Z6954 u70 70),Z3202,Z3202⟩⟩,⟨⟨(R u16 Z784 16),Z4628,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1586 91),Z5402,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z6364,Z2632,Z2632⟩,⟨Z3384,(R Z7127 u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3716,Z7359,(R Z87 u70 70)⟩,⟨(R u85 Z1070 85),(R Z4858 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u57 Z2067 57),(R Z5770 u100 100),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2830,(R Z6712 u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z417 1),(R Z4008 u8 8),(R Z7732 u128 128),(R u1 Z417 1)⟩,⟨Z1324,(R (R Z5078 u14 14) u100 100),Z1324,Z1324⟩,⟨(R u37 Z2278 37),Z5996,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2998,Z6850,Z2998,Z2998⟩⟩,⟨⟨(R Z642 u14 14),Z4408,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1502,Z5234,Z1502,Z1502⟩,⟨(R Z2432 u103 103),Z6150,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R Z3259 u128 128),(R (R Z7000 u70 70) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4696,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5424,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u52 Z2655 52),Z6498,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3447,Z7164,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R Z7396 u128 128),(R u65 Z127 65)⟩,⟨Z1112,(R Z4905 u14 14),Z1112,Z1112⟩,⟨(R Z2138 u44 44),(R Z5788 u100 100),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u52 Z2860 52),Z6737,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z486,Z4100,Z7782,Z486⟩,⟨(R u91 Z1378 91),(R Z5111 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),(R Z6026 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3112 57),(R Z6885 u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z703,Z4492,Z703,Z703⟩,⟨Z1532,(R Z5317 u100 100),Z1532,Z1532⟩,⟨(R u121 Z2516 121),Z6200,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3277,Z7037,Z3277,Z3277⟩⟩,⟨⟨Z914,(R (R Z4751 u8 8) u14 14),Z914,Z914⟩,⟨Z1726,Z5490,Z1726,Z1726⟩,⟨(R u52 Z2673 52),Z6551,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3539,Z7209,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z7262,(R u65 Z19 65)⟩,⟨Z959,(R Z4788 u8 8),Z959,Z959⟩,⟨(R Z1817 u103 103),(R Z5710 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2776 u38 38),Z6593,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z192 u100 100),Z3841,Z7554,(R Z192 u100 100)⟩,⟨(R u85 Z1190 85),Z4985,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2193 u44 44),Z5871,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2935 121),Z6769,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4220,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),(R (R Z5148 u14 14) u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,(R Z6093 u70 70),Z2371,Z2371⟩,⟨Z3175,(R Z6918 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z763,(R Z4585 u100 100),Z763,Z763⟩,⟨(R u27 Z1554 27),(R Z5377 u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,Z6260,Z2585,Z2585⟩,⟨Z3352,Z7086,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,Z7315,(R u1 Z40 1)⟩,⟨(R u24 Z1001 24),(R Z4810 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1969 37),Z5743,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2805 u102 102),(R Z6671 u128 128),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z334,Z3887,Z7700,Z334⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z5062 u14 14),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u108 Z2259 108),Z5966,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2955 57),Z6830,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4320,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1470,(R Z5180 u14 14),Z1470,Z1470⟩,⟨Z2409,Z6125,Z2409,Z2409⟩,⟨(R Z3206 u128 128),(R Z6982 u70 70),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4648,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u91 Z1596 91),Z5406,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2641 u116 116),Z6379,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3390,Z7134,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,Z7365,(R u1 Z91 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4867 u8 8) u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2096 121),(R Z5774 u100 100),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2836,(R Z6717 u70 70),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z441 65),(R Z4024 u8 8),Z7739,(R u65 Z441 65)⟩,⟨Z1344,(R Z5084 u14 14),Z1344,Z1344⟩,⟨(R u37 Z2287 37),Z6008,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6855 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z647,(R Z4432 u100 100),Z647,Z647⟩,⟨Z1511,Z5261,Z1511,Z1511⟩,⟨Z2438,Z6160,Z2438,Z2438⟩,⟨Z3265,(R Z7007 u70 70),Z3265,Z3265⟩⟩,⟨⟨Z896,Z4712,Z896,Z896⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5458,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u52 Z2659 52),Z6515,(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3470,(R Z7171 u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z150,Z3813,Z7516,Z150⟩,⟨(R u85 Z1126 85),(R Z4914 u14 14),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z2144 108),Z5847,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u52 (R u24 Z2866 24) 52),Z6743,(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩⟩,⟨⟨Z495,Z4120,Z7788,Z495⟩,⟨(R u91 Z1382 91),(R Z5121 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2330,(R Z6032 u70 70),Z2330,Z2330⟩,⟨(R u121 Z3136 121),(R Z6892 u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4524,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1536,Z5329,Z1536,Z1536⟩,⟨(R u121 Z2529 121),Z6214,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3281,Z7044,Z3281,Z3281⟩⟩,⟨⟨Z924,(R (R Z4756 u8 8) u14 14),Z924,Z924⟩,⟨(R Z1737 u38 38),Z5505,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2708 37),Z6561,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3547,(R Z7214 u128 128),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,Z7245,(R u1 Z6 1)⟩,⟨Z930,(R (R Z4762 u8 8) u14 14),Z930,Z930⟩,⟨(R Z1762 u100 100),(R Z5550 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u101 Z2734 101),(R Z6567 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z165,Z3820,Z7525,Z165⟩,⟨Z1148,Z4939,Z1148,Z1148⟩,⟨(R u108 Z2154 108),Z5852,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u52 (R u24 Z2877 24) 52),Z6750,(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩⟩,⟨⟨Z501,(R Z4148 u14 14),(R Z7796 u128 128),Z501⟩,⟨(R u91 Z1388 91),(R Z5136 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z6062 u70 70),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 Z3144 121),(R (R Z6900 u70 70) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,Z4544,Z724,Z724⟩,⟨Z1541,Z5364,Z1541,Z1541⟩,⟨Z2547,Z6227,Z2547,Z2547⟩,⟨Z3288,(R Z7052 u128 128),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3604,Z7281,(R u65 Z26 65)⟩,⟨(R u91 Z973 91),(R Z4794 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5718,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2783,(R Z6599 u128 128),Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3866,(R Z7560 u128 128),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u24 Z1203 24),Z5011,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u108 Z2201 108),Z5930,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2940 121),Z6777,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4272,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1422 91),(R (R Z5154 u14 14) u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2380 u102 102),(R (R Z6099 u70 70) u128 128),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3182,(R Z6929 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z770,Z4600,Z770,Z770⟩,⟨(R u27 Z1565 27),Z5385,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2590 u116 116),Z6285,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3372,(R Z7094 u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,Z7348,(R u1 Z45 1)⟩,⟨Z1018,(R Z4850 u8 8),Z1018,Z1018⟩,⟨(R u37 Z1974 37),Z5751,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2821,Z6683,Z2821,Z2821⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z3976 u8 8),Z7720,(R (R Z350 u69 69) u103 103)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5070 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5976,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u121 Z2976 121),(R Z6838 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4352,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u85 Z1482 85),(R Z5190 u14 14),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2418,Z6132,Z2418,Z2418⟩,⟨Z3211,(R Z6990 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z830,Z4668,Z830,Z830⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5411,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u52 Z2648 52),Z6392,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3433,Z7142,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3749,Z7385,(R u1 Z103 1)⟩,⟨Z1095,(R Z4898 u8 8),Z1095,Z1095⟩,⟨Z2112,(R Z5780 u100 100),Z2112,Z2112⟩,⟨Z2847,(R Z6726 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z459,(R Z4044 u8 8),(R Z7758 u128 128),Z459⟩,⟨Z1352,(R Z5090 u14 14),Z1352,Z1352⟩,⟨(R u101 Z2304 101),Z6018,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3052,Z6875,Z3052,Z3052⟩⟩,⟨⟨Z660,Z4456,Z660,Z660⟩,⟨(R Z1524 u14 14),(R Z5273 u100 100),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u108 Z2462 108),Z6169,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3270,(R (R Z7026 u70 70) u128 128),Z3270,Z3270⟩⟩,⟨⟨Z906,Z4728,Z906,Z906⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5463,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2664 52),(R Z6530 u128 128),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3488,Z7182,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,Z7251,(R u1 Z11 1)⟩,⟨Z934,(R (R Z4767 u8 8) u14 14),Z934,Z934⟩,⟨Z1786,Z5570,Z1786,Z1786⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6579,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z178,Z3824,(R Z7530 u128 128),Z178⟩,⟨(R u24 Z1157 24),Z4946,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u108 Z2158 108),Z5859,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2924 57),Z6758,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z509,(R Z4168 u14 14),Z7840,Z509⟩,⟨(R u91 Z1392 91),(R Z5141 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,(R Z6077 u70 70),Z2356,Z2356⟩,⟨Z3158,(R Z6907 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z731 16),(R Z4560 u100 100),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1545,Z5369,Z1545,Z1545⟩,⟨(R u52 Z2557 52),(R Z6231 u128 128),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3321,Z7062,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R Z7286 u128 128),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),(R Z4798 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1883 37),Z5732,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2792,Z6662,Z2792,Z2792⟩⟩,⟨⟨Z300,Z3875,Z7688,Z300⟩,⟨(R u24 Z1212 24),Z5041,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2214,(R Z5955 u70 70),Z2214,Z2214⟩,⟨(R u121 Z2944 121),Z6797,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z565,Z4292,Z565,Z565⟩,⟨(R u91 Z1426 91),(R Z5165 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,Z6103,Z2389,Z2389⟩,⟨Z3193,(R Z6949 u70 70),Z3193,Z3193⟩⟩,⟨⟨(R Z774 u80 80),Z4616,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1580 91),Z5399,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,(R Z6292 u128 128),Z2594,Z2594⟩,⟨Z3378,Z7123,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,Z7353,(R u65 Z69 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4855 u8 8),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u104 (R (R (R Z2060 u100 100) u102 102) u103 103) 104),(R Z5760 u100 100),(R u104 (R (R (R Z2060 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u100 100) u102 102) u103 103) 104)⟩,⟨Z2827,Z6702,Z2827,Z2827⟩⟩,⟨⟨Z406,(R Z3988 u8 8),(R Z7726 u128 128),Z406⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5075 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z5992,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 Z2980 121),Z6845,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z618,(R Z4384 u100 100),Z618,Z618⟩,⟨Z1496,Z5207,Z1496,Z1496⟩,⟨Z2427,Z6147,Z2427,Z2427⟩,⟨Z3251,(R Z6996 u70 70),Z3251,Z3251⟩⟩,⟨⟨(R u65 Z859 65),Z4684,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1622 16),Z5415,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2652 52),(R Z6399 u128 128),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3443,Z7160,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7390,(R u65 Z118 65)⟩,⟨(R u24 Z1109 24),(R Z4902 u8 8),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2134,(R Z5785 u100 100),Z2134,Z2134⟩,⟨(R Z2857 u103 103),Z6731,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4084 u100 100),Z7766,(R Z482 u14 14)⟩,⟨Z1357,(R Z5098 u14 14),Z1357,Z1357⟩,⟨(R u101 Z2313 101),Z6022,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,(R Z6882 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z668 u69 69),(R Z4476 u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1529,Z5299,Z1529,Z1529⟩,⟨Z2488,Z6196,Z2488,Z2488⟩,⟨Z3274,(R Z7034 u70 70),Z3274,Z3274⟩⟩,⟨⟨Z910,(R Z4736 u8 8),Z910,Z910⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5472 u100 100),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2669 52),Z6546,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3496,Z7204,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R Z7256 u128 128),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),(R Z4777 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5632,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2758,Z6583,Z2758,Z2758⟩⟩,⟨⟨(R Z189 u100 100),Z3835,Z7537,(R Z189 u100 100)⟩,⟨(R u85 Z1187 85),Z4976,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2162,Z5865,Z2162,Z2162⟩,⟨(R u121 Z2932 121),(R Z6763 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4184 u14 14),(R Z7847 u128 128),(R u27 Z522 27)⟩,⟨(R u27 Z1396 27),(R Z5145 u14 14),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,(R Z6084 u70 70),Z2365,Z2365⟩,⟨Z3172,(R Z6914 u70 70),Z3172,Z3172⟩⟩,⟨⟨Z739,(R Z4576 u100 100),Z739,Z739⟩,⟨Z1550,(R Z5373 u100 100),Z1550,Z1550⟩,⟨Z2574,Z6254,Z2574,Z2574⟩,⟨Z3339,(R Z7067 u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z7310,(R u1 Z37 1)⟩,⟨(R u24 Z995 24),(R Z4806 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1899 101),Z5736,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2802 u102 102),Z6668,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z324 u8 8),Z3882,Z7695,(R Z324 u8 8)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5053,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u108 Z2253 108),Z5961,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2951 57),Z6804,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z577 16),Z4304,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1430 91),(R Z5175 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,Z6113,Z2404,Z2404⟩,⟨Z3203,(R Z6956 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u16 Z787 16),Z4632,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1590 91),Z5403,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2633,Z6365,Z2633,Z2633⟩,⟨Z3385,Z7128,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7360,Z88⟩,⟨(R u85 Z1072 85),(R (R Z4863 u8 8) u100 100),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u57 Z2074 57),(R Z5771 u100 100),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2831,(R Z6713 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4012 u8 8) u100 100),Z7735,(R u1 Z424 1)⟩,⟨Z1329,(R Z5081 u14 14),Z1329,Z1329⟩,⟨(R u37 Z2281 37),Z6005,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6851,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z643 u14 14),Z4412,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1504,Z5241,Z1504,Z1504⟩,⟨(R Z2433 u103 103),Z6157,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3260 u128 128),(R Z7003 u70 70),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4700,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5447,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u52 Z2656 52),Z6509,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3449,Z7165,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R Z7397 u128 128),(R u65 Z129 65)⟩,⟨Z1113,(R Z4906 u14 14),Z1113,Z1113⟩,⟨(R Z2140 u44 44),Z5811,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2861,Z6738,Z2861,Z2861⟩⟩,⟨⟨Z488,Z4104,Z7784,Z488⟩,⟨(R u91 Z1379 91),(R Z5115 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),(R Z6027 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),(R Z6887 u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z704,Z4500,Z704,Z704⟩,⟨Z1533,Z5320,Z1533,Z1533⟩,⟨(R u121 Z2519 121),Z6209,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3278,Z7039,Z3278,Z3278⟩⟩,⟨⟨Z920,(R (R Z4752 u8 8) u14 14),Z920,Z920⟩,⟨(R Z1733 u38 38),Z5493,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2700,Z6552,Z2700,Z2700⟩,⟨Z3540,Z7210,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7263,(R u65 Z21 65)⟩,⟨(R u91 Z964 91),(R (R Z4789 u8 8) u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u52 Z1821 52),(R Z5713 u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2777 u38 38),Z6594,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z193 u100 100),Z3854,Z7555,(R Z193 u100 100)⟩,⟨Z1193,Z4988,Z1193,Z1193⟩,⟨(R Z2194 u44 44),Z5872,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2936 121),Z6770,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4232,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),(R (R Z5150 u14 14) u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,(R Z6094 u70 70),Z2374,Z2374⟩,⟨Z3176,(R Z6922 u70 70),Z3176,Z3176⟩⟩,⟨⟨Z764,(R Z4587 u100 100),Z764,Z764⟩,⟨(R u27 Z1558 27),(R Z5378 u100 100),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2586,Z6269,Z2586,Z2586⟩,⟨Z3353,Z7089,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,Z7317,(R u1 Z41 1)⟩,⟨(R u52 (R u24 Z1002 24) 52),(R Z4811 u8 8),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u37 Z1970 37),Z5747,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,(R Z6672 u128 128),Z2806,Z2806⟩⟩,⟨⟨Z343,Z3888,Z7702,Z343⟩,⟨Z1254,(R (R Z5063 u14 14) u100 100),Z1254,Z1254⟩,⟨(R u108 Z2261 108),Z5967,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2956 57),Z6833,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z593,Z4324,Z593,Z593⟩,⟨(R Z1473 u21 21),(R Z5184 u14 14),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2411,Z6126,Z2411,Z2411⟩,⟨(R Z3207 u128 128),(R Z6983 u70 70),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4652,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨(R u91 Z1597 91),Z5407,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2642 u116 116),Z6380,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3412,Z7135,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3743,Z7367,(R u1 Z92 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4886 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2100 121),(R Z5775 u100 100),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2837,(R Z6720 u70 70),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z443 65),(R Z4028 u8 8),(R Z7740 u128 128),(R u65 Z443 65)⟩,⟨Z1345,(R Z5085 u14 14),Z1345,Z1345⟩,⟨(R u37 Z2290 37),Z6009,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6869,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z648,Z4436,Z648,Z648⟩,⟨Z1513,Z5262,Z1513,Z1513⟩,⟨(R u16 Z2439 16),Z6162,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3266,(R (R Z7008 u70 70) u128 128),Z3266,Z3266⟩⟩,⟨⟨Z898,Z4716,Z898,Z898⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5459,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u52 Z2660 52),Z6516,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3471,(R Z7172 u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z161,Z3814,Z7517,Z161⟩,⟨(R u85 Z1128 85),(R Z4915 u14 14),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 Z2145 108),Z5848,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u24 Z2868 24),Z6745,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨Z496,(R Z4124 u14 14),Z7789,Z496⟩,⟨(R u91 Z1383 91),(R Z5122 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2332,(R Z6034 u70 70),Z2332,Z2332⟩,⟨(R u121 Z3137 121),(R Z6895 u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4528,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1537,Z5333,Z1537,Z1537⟩,⟨Z2537,Z6222,Z2537,Z2537⟩,⟨Z3282,Z7047,Z3282,Z3282⟩⟩,⟨⟨Z925,(R (R Z4757 u8 8) u14 14),Z925,Z925⟩,⟨Z1758,Z5508,Z1758,Z1758⟩,⟨(R u37 Z2712 37),Z6562,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3548,Z7238,Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42166 ok42166)
