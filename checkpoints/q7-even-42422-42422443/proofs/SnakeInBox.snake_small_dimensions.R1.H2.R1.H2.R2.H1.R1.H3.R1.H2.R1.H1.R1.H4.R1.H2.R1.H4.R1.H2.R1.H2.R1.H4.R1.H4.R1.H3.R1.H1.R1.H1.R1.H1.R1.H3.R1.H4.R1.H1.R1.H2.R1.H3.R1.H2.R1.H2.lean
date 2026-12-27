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
private def s36560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 1369129474381430824) (lf 16107962540) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5839167513) (lf 8781541966586139164680) (lf 5839167513) (lf 5839167513)) (lf 16712114389)) (node (node (lf 95668115996806) (lf 126458870759526) (lf 95668115996806) (lf 95668115996806)) (node (lf 12953526425) (lf 1117024664285020260) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 8707854071681992327180) (lf 123710025162911) (lf 123710025162911)) (lf 139104664527069)) (node (node (lf 87421711769747) (lf 8486258964412544385052) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114341567) (lf 1071933685114978316) (lf 17114341567) (lf 17114341567)) (node (lf 57731273498665) (lf 990888681219424304) (lf 57731273498665) (lf 57731273498665)) (lf 3260681)) (node (node (lf 6912598055) (lf 1035922483570327592) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 135804584968272) (lf 1695949) (lf 1695949)) (node (lf 9298240007367613317292) (lf 999920069864292432) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342663))) (node (node (node (lf 2617319431) (lf 756688309945958424) (lf 2617319431) (lf 2617319431)) (node (lf 106114751766673) (lf 131956429193268) (lf 106114751766673) (lf 106114751766673)) (node (lf 16846135515) (lf 9445732839631948070920) (lf 16846135515) (lf 16846135515)) (lf 2039929)) (node (node (lf 1728659) (lf 1080950782188306456) (lf 1728659) (lf 1728659)) (node (lf 1548349) (lf 846751504722788360) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 8191147086930162090010) (lf 140752589668572) (lf 140752589668572)) (lf 141304358985967)) (node (node (lf 51131384569883) (lf 1080959578549895196) (lf 51131384569883) (lf 51131384569883)) (node (lf 96718788228421268288241712) (lf 1112497971423395888) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132506789388457) (lf 8781695110963702595632) (lf 132506789388457) (lf 132506789388457)) (lf 3211553)) (node (node (lf 3825541129) (lf 7896071247040891846696) (lf 3825541129) (lf 3825541129)) (node (lf 7449747535) (lf 1071978769118249054) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735727) (lf 8707863122861712195676) (lf 140203907735727) (lf 140203907735727)) (lf 3195229))) (node (node (node (lf 1188972292462395396) (lf 864783497096069160) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1482805) (lf 1117015865776078912) (lf 1482805) (lf 1482805)) (node (lf 1567320846287667228) (lf 6936768482219049484300) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 17114833147)) (node (node (lf 116560313385106) (lf 1135001674298916888) (lf 116560313385106) (lf 116560313385106)) (node (lf 106115557187765) (lf 1044909888327450632) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315726437) (lf 8707755000186771390490) (lf 7315726437) (lf 7315726437)) (lf 70927023808577)) (node (node (lf 1302559) (lf 123158725361692) (lf 1302559) (lf 1302559)) (node (lf 15369609417) (lf 103359462211635) (lf 15369609417) (lf 15369609417)) (node (lf 909419) (lf 1071960072789819452) (lf 909419) (lf 909419)) (lf 3359023)) (node (node (lf 1044936280432255112) (lf 1144037461929738280) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14430150867) (lf 6493947543058389352456) (lf 14430150867) (lf 14430150867)) (lf 141303419347177) (lf 3228009))) (node (node (node (lf 17985282052) (lf 864793392700719162) (lf 17985282052) (lf 17985282052)) (node (lf 1564823) (lf 1026943874704900182) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344028) (lf 9445579719443640451084) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 68727329366109)) (node (node (lf 1677910025) (lf 1008923974476415000) (lf 1677910025) (lf 1677910025)) (node (lf 9298023808194401697964) (lf 135799081926668) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 108203214782563847118798886) (lf 8781713113267584204826) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9482770506747171700928)) (node (node (lf 158331687895064) (lf 1080962877219045406) (lf 158331687895064) (lf 158331687895064)) (node (lf 963883583378350214) (lf 999907980940656710) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 132507057873125) (lf 1044943972181082182) (lf 132507057873125) (lf 132507057873125)) (lf 3359035)) (node (node (lf 1062952877965025420) (lf 123158188621888) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1761367) (lf 8707655911099364409352) (lf 1761367) (lf 1761367)) (lf 2023651) (lf 3252619)))) (node (node (node (node (lf 548871) (lf 16107307075) (lf 548871) (lf 548871)) (node (lf 97318524526761) (lf 1035953270164340836) (lf 97318524526761) (lf 97318524526761)) (node (lf 189121772027928) (lf 1044909887320621064) (lf 189121772027928) (lf 189121772027928)) (lf 16980549813)) (node (node (lf 113261375897734) (lf 139653010292862) (lf 113261375897734) (lf 113261375897734)) (node (lf 16711622809) (lf 1144050660901109880) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 8707863078881247084556) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345131228)) (node (node (lf 120409073901723) (lf 810742501396086812) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 1112497969947000858) (lf 12819226783) (lf 12819226783)) (node (lf 1621353597059760168) (lf 1071953475720052784) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3195149)) (node (node (lf 15503532199) (lf 8412499016312405999656) (lf 15503532199) (lf 15503532199)) (node (lf 1925327) (lf 135805256138832) (lf 1925327) (lf 1925327)) (node (lf 69826438324271) (lf 1153042459476590672) (lf 69826438324271) (lf 69826438324271)) (lf 3260747))) (node (node (node (lf 1122439) (lf 864774701003046936) (lf 1122439) (lf 1122439)) (node (lf 8855301943827497320616) (lf 1080969476167958586) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967070875) (lf 8781713103371979554824) (lf 14967070875) (lf 14967070875)) (lf 141303956185273)) (node (node (lf 10537345171) (lf 7895963151853741735960) (lf 10537345171) (lf 10537345171)) (node (lf 33539064504349) (lf 891787500996575240) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181492323) (lf 9445525683944693301274) (lf 7181492323) (lf 7181492323)) (lf 141304358756543)) (node (node (lf 51131384569869) (lf 1080966175619760156) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197728441) (lf 135801497845808) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803273) (lf 9445804919216218685488) (lf 136905372803273) (lf 136905372803273)) (lf 3326241)) (node (node (lf 57728185999369) (lf 963880282695057448) (lf 57728185999369) (lf 57728185999369)) (node (lf 14966972615) (lf 1071986465699643500) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017742) (lf 8707908159957497610334) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342685))) (node (node (node (lf 84122371432583) (lf 1134999474738790440) (lf 84122371432583) (lf 84122371432583)) (node (lf 16443220149) (lf 1117024661869101120) (lf 16443220149) (lf 16443220149)) (node (lf 139103053766869) (lf 8191147079233580695564) (lf 139103053766869) (lf 139103053766869)) (lf 17114816747)) (node (node (lf 5838659603) (lf 6862999526919656341528) (lf 5838659603) (lf 5838659603)) (node (lf 139100906021045) (lf 1071955126732570632) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241507) (lf 999883785980477466) (lf 15638241507) (lf 15638241507)) (lf 141304359002337)) (node (node (lf 10551960982613777399830) (lf 1035951070067343388) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15302492360) (lf 1062952873400696883) (lf 15302492360) (lf 15302492360)) (node (lf 15906726115) (lf 8781641074365243818044) (lf 15906726115) (lf 15906726115)) (lf 3244337)) (node (node (lf 163834346553390) (lf 1135039058768003112) (lf 163834346553390) (lf 163834346553390)) (node (lf 14698569875) (lf 8117261021547782684680) (lf 14698569875) (lf 14698569875)) (lf 1153054011731837160) (lf 3244397))) (node (node (node (lf 112711552868493) (lf 963875883037933632) (lf 112711552868493) (lf 112711552868493)) (node (lf 2023575) (lf 1144037465016746070) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 8560181039900245147660) (lf 1826911) (lf 1826911)) (lf 114852675792886373586534460)) (node (node (lf 466969) (lf 131956428963864) (lf 466969) (lf 466969)) (node (lf 9298023808193998979228) (lf 999876091076919308) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131407277777095) (lf 8191201142220318539824) (lf 131407277777095) (lf 131407277777095)) (lf 9482761497348356702400)) (node (node (lf 158333969596440) (lf 9150539910550412492830) (lf 158333969596440) (lf 158333969596440)) (node (lf 15638012103) (lf 1112518863621029958) (lf 15638012103) (lf 15638012103)) (node (lf 130307900350637) (lf 8191345269503022563398) (lf 130307900350637) (lf 130307900350637)) (lf 3195197)) (node (node (lf 7449485359) (lf 1135012670757371968) (lf 7449485359) (lf 7449485359)) (node (lf 5839052823) (lf 846751502105542664) (lf 5839052823) (lf 5839052823)) (lf 2056371) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 131951864864796) (lf 1335431) (lf 1335431)) (node (lf 97318524493969) (lf 139654084264062) (lf 97318524493969) (lf 97318524493969)) (node (lf 6376104027) (lf 8191345235418162102280) (lf 6376104027) (lf 6376104027)) (lf 991351)) (node (node (lf 97316510998665) (lf 7084252369413516525592) (lf 97316510998665) (lf 97316510998665)) (node (lf 105016045559963) (lf 630578722608611336) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 8781695091172493295628) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9335178535360133824700)) (node (node (lf 981886983818403986) (lf 954857689472204828) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1581121) (lf 135800021450778) (lf 1581121) (lf 1581121)) (node (lf 136904835916005) (lf 8707854091473201627184) (lf 136904835916005) (lf 136904835916005)) (lf 3326221)) (node (node (lf 15503581351) (lf 9371729708147047514152) (lf 15503581351) (lf 15503581351)) (node (lf 1941709) (lf 130849870561360) (lf 1941709) (lf 1941709)) (node (lf 13503584176538449985582) (lf 1153043558988234832) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3211601))) (node (node (node (lf 1237127) (lf 864776900026302492) (lf 1237127) (lf 1237127)) (node (lf 8855301943827363070096) (lf 7896161332227578953792) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1810525) (lf 7305604284502109274124) (lf 1810525) (lf 1810525)) (lf 1121531563521933496)) (node (node (lf 14295670931) (lf 837764098891923480) (lf 14295670931) (lf 14295670931)) (node (lf 68723839311925) (lf 990866690986631176) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772475619) (lf 8191201130125690634266) (lf 15772475619) (lf 15772475619)) (lf 9445881521099734106334)) (node (node (lf 103914386186381) (lf 1008911880116764700) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 1112518862144634928) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9150666052579047833768) (lf 8560181066288524214332) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309861)) (node (node (lf 101716705222793) (lf 1080980470076440616) (lf 101716705222793) (lf 101716705222793)) (node (lf 1827023) (lf 7305541231908302716936) (lf 1827023) (lf 1827023)) (node (lf 9372026984762097385646) (lf 9445795942803289505896) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3277151))) (node (node (node (lf 110512261177481) (lf 117659288076374) (lf 110512261177481) (lf 110512261177481)) (node (lf 1564857) (lf 16107962568) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 9445525676248111906828) (lf 123709890928797) (lf 123709890928797)) (lf 16846119099)) (node (node (lf 14429659287) (lf 1008911879848329240) (lf 14429659287) (lf 14429659287)) (node (lf 106115557138605) (lf 1112473779751305228) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443580645) (lf 1153006175592775706) (lf 16443580645) (lf 16443580645)) (lf 141304224751809)) (node (node (lf 14966579351) (lf 8486529180390187106332) (lf 14966579351) (lf 14966579351)) (node (lf 56630687948871) (lf 1153024870713393212) (lf 56630687948871) (lf 56630687948871)) (node (lf 1126030764565946594) (lf 8781650081564498575420) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3391797)) (node (node (lf 130304812916909) (lf 109963243782196) (lf 130304812916909) (lf 130304812916909)) (node (lf 7852499029) (lf 8781343808202534502408) (lf 7852499029) (lf 7852499029)) (lf 1153054011597586608) (lf 3211631))) (node (node (node (lf 112161729937549) (lf 1116998270368809024) (lf 112161729937549) (lf 112161729937549)) (node (lf 3825639449) (lf 1117019166458445926) (lf 3825639449) (lf 3825639449)) (node (lf 12913148743045081579550) (lf 990868890010124300) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 139105067180221)) (node (node (lf 1269787) (lf 9372062965723380514840) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 1044912087350706188) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526567) (lf 9445579739234849751088) (lf 131407143526567) (lf 131407143526567)) (lf 3318163)) (node (node (lf 160532187643908) (lf 1135039058096914462) (lf 160532187643908) (lf 160532187643908)) (node (lf 127556839325832) (lf 1112519963132674118) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104396091565) (lf 8560289158177139441734) (lf 139104396091565) (lf 139104396091565)) (lf 3350935)) (node (node (lf 12819243183) (lf 16107765932) (lf 12819243183) (lf 12819243183)) (node (lf 118211661586583) (lf 8707709954294892953608) (lf 118211661586583) (lf 118211661586583)) (lf 9224480056518695862450) (lf 3416479)))) (node (node (node (node (lf 73733) (lf 131954280783936) (lf 73733) (lf 73733)) (node (lf 132503030849681) (lf 7084387492795500675124) (lf 132503030849681) (lf 132503030849681)) (node (lf 6376087635) (lf 9445723832432693313544) (lf 6376087635) (lf 6376087635)) (lf 2040055)) (node (node (lf 5570256915) (lf 1080949682676662296) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029082) (lf 806241099449761800) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371950412022486253726) (lf 6936768489915630878746) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711704186634747998)) (node (node (lf 4093878299) (lf 1116987276057837596) (lf 4093878299) (lf 4093878299)) (node (lf 8657575997) (lf 1112492473865175088) (lf 8657575997) (lf 8657575997)) (node (lf 136904835915945) (lf 8707863098672456384560) (lf 136904835915945) (lf 136904835915945)) (lf 3277083)) (node (node (lf 2751782921) (lf 900822191330246696) (lf 2751782921) (lf 2751782921)) (node (lf 15906480269) (lf 1112516666074136668) (lf 15906480269) (lf 15906480269)) (node (lf 132507192090799) (lf 1071986461069115472) (lf 132507192090799) (lf 132507192090799)) (lf 3342673))) (node (node (node (lf 13356032135) (lf 131951865495580) (lf 13356032135) (lf 13356032135)) (node (lf 1482931) (lf 1080981571198697536) (lf 1482931) (lf 1482931)) (node (lf 1567303803656110108) (lf 8559982881516640485388) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 8389615723)) (node (node (lf 14295670941) (lf 963864888458526744) (lf 14295670941) (lf 14295670941)) (node (lf 11658900736126696767540) (lf 999897532694511624) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1876069) (lf 891797393983979546) (lf 1876069) (lf 1876069)) (lf 9408965512754617893054)) (node (node (lf 14832345229) (lf 9150449837458353291292) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 1153057306105086000) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 990895278289190972) (lf 8255283307) (lf 8255283307)) (lf 3244331)) (node (node (lf 828759099802173576) (lf 1035951070872649768) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 22549241934) (lf 8559919828922833928200) (lf 22549241934) (lf 22549241934)) (lf 132507192107185) (lf 3408231))) (node (node (node (lf 900812294115631238) (lf 123156980432942) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1564851) (lf 1008923978502946900) (lf 1564851) (lf 1564851)) (node (lf 121510330736797) (lf 8191201122429109239820) (lf 121510330736797) (lf 121510330736797)) (lf 68727732019293)) (node (node (lf 14429708439) (lf 1008922874964770840) (lf 14429708439) (lf 14429708439)) (node (lf 103915996946589) (lf 891811141905858572) (lf 103915996946589) (lf 103915996946589)) (node (lf 57731273482311) (lf 8560289133987883630618) (lf 57731273482311) (lf 57731273482311)) (lf 141303956250817)) (node (node (lf 4362330141) (lf 1117024659453181980) (lf 4362330141) (lf 4362330141)) (node (lf 12027736550504384708614) (lf 108863664291910) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 200118431989860) (lf 9445795918614033694780) (lf 200118431989860) (lf 200118431989860)) (lf 3408183)) (node (node (lf 129754989985965) (lf 123157785968698) (lf 129754989985965) (lf 129754989985965)) (node (lf 16443482325) (lf 792708306576998408) (lf 16443482325) (lf 16443482325)) (lf 2007267) (lf 3359091))) (node (node (node (lf 11745353873) (lf 16107765904) (lf 11745353873) (lf 11745353873)) (node (lf 12416622761) (lf 1135043460572610680) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195735) (lf 1071933684510752780) (lf 123710025195735) (lf 123710025195735)) (lf 141304224719037)) (node (node (lf 50031738740763) (lf 7084306414808068325404) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 1062926485860220940) (lf 8523341855) (lf 8523341855)) (node (lf 9076843046387410583718) (lf 8560181059691454447664) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3383707)) (node (node (lf 160535408967684) (lf 864785697729937448) (lf 160535408967684) (lf 160535408967684)) (node (lf 745539) (lf 135804450734160) (lf 745539) (lf 745539)) (node (lf 9298240007368016167084) (lf 8781695123058330501190) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211591)) (node (node (lf 16040583343) (lf 123159665016918) (lf 16040583343) (lf 16040583343)) (node (lf 1108003719927611542) (lf 8117459179931387346952) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389566517) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3211649) (lf 155653) (lf 155653)) (node (lf 167129056133160) (lf 136354475638904) (lf 167129056133160) (lf 167129056133160)) (node (lf 8120885273) (lf 9445624753240890982408) (lf 8120885273) (lf 8120885273)) (lf 16712114357)) (node (node (lf 113260302041222) (lf 16107962512) (lf 113260302041222) (lf 113260302041222)) (node (lf 16711688377) (lf 1135039062794535012) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 8781641047976964751372) (lf 140202833862863) (lf 140202833862863)) (lf 139104664527037)) (node (node (lf 102815008792731) (lf 1080956280014962716) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 1112519959240359948) (lf 12819325103) (lf 12819325103)) (node (lf 66527500754985) (lf 999895880608383024) (lf 66527500754985) (lf 66527500754985)) (lf 3293449)) (node (node (lf 11342766243) (lf 131952939434024) (lf 11342766243) (lf 11342766243)) (node (lf 1794253) (lf 127550328799283) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 1044956066809086032) (lf 1957999) (lf 1957999)) (lf 3162443))) (node (node (node (lf 4764803079) (lf 94568201715736) (lf 4764803079) (lf 4764803079)) (node (lf 132503030833297) (lf 1135030263480287284) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832853147) (lf 8707908112678497615880) (lf 14832853147) (lf 14832853147)) (lf 8658034793)) (node (node (lf 10403111059) (lf 9150296712871999160344) (lf 10403111059) (lf 10403111059)) (node (lf 35738222026805) (lf 1112492471180820488) (lf 35738222026805) (lf 35738222026805)) (node (lf 17181712606) (lf 8560081968405024210970) (lf 17181712606) (lf 17181712606)) (lf 141304358985919)) (node (node (lf 4093878285) (lf 1008905283046899740) (lf 4093878285) (lf 4093878285)) (node (lf 106115691421873) (lf 96762392371248) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835899593) (lf 9445777897618454413360) (lf 136904835899593) (lf 136904835899593)) (lf 3244321)) (node (node (lf 7046897705) (lf 1008911880922071080) (lf 7046897705) (lf 7046897705)) (node (lf 6375989319) (lf 1112518865902731368) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 8781650099156684619868) (lf 131407411994799) (lf 131407411994799)) (lf 3244381))) (node (node (node (lf 9740061028098481635332) (lf 109962438246440) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11363716799950966136882) (lf 1135030264285593664) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123709890978005) (lf 7305703363693911605260) (lf 123709890978005) (lf 123709890978005)) (lf 16980599019)) (node (node (lf 116560313417874) (lf 7822203197156533583896) (lf 116560313417874) (lf 116560313417874)) (node (lf 106115557187741) (lf 1112516660436992008) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852597349) (lf 8781541976481743814682) (lf 7852597349) (lf 7852597349)) (lf 70926889590849)) (node (node (lf 2080595991) (lf 1117002669220626460) (lf 2080595991) (lf 2080595991)) (node (lf 15369674953) (lf 103366106153020) (lf 15369674953) (lf 15369674953)) (node (lf 876643) (lf 1153024867290447932) (lf 876643) (lf 876643)) (lf 3440943)) (node (node (lf 7181131823) (lf 1080989266169593896) (lf 7181131823) (lf 7181131823)) (node (lf 14698586323) (lf 6936669400828223897608) (lf 14698586323) (lf 14698586323)) (lf 132507057856689) (lf 3309929))) (node (node (node (lf 17985404941) (lf 123157785739322) (lf 17985404941) (lf 17985404941)) (node (lf 2023615) (lf 1035951073959657558) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811278492) (lf 891789697402585100) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 68726792364093)) (node (node (lf 204823) (lf 1080981568514342936) (lf 204823) (lf 204823)) (node (lf 9298023808194401697948) (lf 990890333708189708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 108203214782563847118569510) (lf 7305757426680649449520) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 9482770506747171569856)) (node (node (lf 1297071879068287000) (lf 7896071241543333707806) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1035941177416278150) (lf 1112511167039520838) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 139104396091627) (lf 1062958370958999622) (lf 139104396091627) (lf 139104396091627)) (lf 3440955)) (node (node (lf 1433647) (lf 1026926279700283456) (lf 1433647) (lf 1433647)) (node (lf 5839151175) (lf 8781442887394336833544) (lf 5839151175) (lf 5839151175)) (lf 2023603) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 123155503407128) (lf 548883) (lf 548883)) (node (lf 106114751783085) (lf 1117018063457157220) (lf 106114751783085) (lf 106114751783085)) (node (lf 189124053745688) (lf 1062924286098538504) (lf 189124053745688) (lf 189124053745688)) (lf 16443547861)) (node (node (lf 9731940489) (lf 136355549151352) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 1144052859924365436) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 8781650055176219508748) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345131196)) (node (node (lf 837756402579759250) (lf 837764099160358940) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325167) (lf 84667764465690) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843598311464) (lf 1153018270220681264) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3244301)) (node (node (lf 11745419427) (lf 8486285992607378423848) (lf 11745419427) (lf 11745419427)) (node (lf 1925339) (lf 129754385449040) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 1044957166320730192) (lf 69826438291503) (lf 69826438291503)) (lf 3293515))) (node (node (node (lf 10134560903) (lf 109961364504600) (lf 10134560903) (lf 10134560903)) (node (lf 8855234388183685070992) (lf 131956429242426) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569883) (lf 9445795890026731372552) (lf 14698569883) (lf 14698569883)) (lf 1153058410315284712)) (node (node (lf 14295441555) (lf 1008898685708599320) (lf 14295441555) (lf 14295441555)) (node (lf 68723570860085) (lf 1112497968739041288) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504023779) (lf 7305757414586021543962) (lf 15504023779) (lf 15504023779)) (lf 140204578824415)) (node (node (lf 10537361549) (lf 9297996768450533867548) (lf 10537361549) (lf 10537361549)) (node (lf 141300197728433) (lf 1112510066051481648) (lf 141300197728433) (lf 141300197728433)) (node (lf 9150666052579048063176) (lf 891816085681651772) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178789)) (node (node (lf 97318121824393) (lf 123158725460008) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714439) (lf 5682227753418909384712) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017710) (lf 8781695136252470034526) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3162463))) (node (node (node (lf 110510650499207) (lf 102266125287482) (lf 110510650499207) (lf 110510650499207)) (node (lf 1098981675520925874) (lf 1135039060378615872) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 121510733455517) (lf 8560081960708442816524) (lf 121510733455517) (lf 121510733455517)) (lf 17114816731)) (node (node (lf 10268893331) (lf 8412553050711841521688) (lf 10268893331) (lf 10268893331)) (node (lf 103916399599773) (lf 1112519958971924488) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906676963) (lf 1044919782925271066) (lf 15906676963) (lf 15906676963)) (lf 141304359002305)) (node (node (lf 10671579287) (lf 131956428996636) (lf 10671579287) (lf 10671579287)) (node (lf 15302557896) (lf 1062952874139287612) (lf 15302557896) (lf 15302557896)) (node (lf 16846266603) (lf 9445723861019995635772) (lf 16846266603) (lf 16846266603)) (lf 3260721)) (node (node (lf 19999309882) (lf 864786797510000686) (lf 19999309882) (lf 19999309882)) (node (lf 981902380739747986) (lf 8191047997842755108872) (lf 981902380739747986) (lf 981902380739747986)) (lf 1085498367919587504) (lf 3260781))) (node (node (node (lf 112711552966797) (lf 123158188392512) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361316282518) (lf 1080990368768245846) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364451415) (lf 8707754992490189996044) (lf 69825364451415) (lf 69825364451415)) (lf 141304224768237)) (node (node (lf 10268893321) (lf 1117015863091724312) (lf 10268893321) (lf 10268893321)) (node (lf 4362592315) (lf 1112511163147206668) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777063) (lf 8560136023695180660784) (lf 131407277777063) (lf 131407277777063)) (lf 3162371)) (node (node (lf 15235080355) (lf 9150548917749667250206) (lf 15235080355) (lf 15235080355)) (node (lf 13490512009) (lf 1071965570347876403) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639725) (lf 8560280150977884684358) (lf 139104127639725) (lf 139104127639725)) (lf 3277117)) (node (node (lf 7449600047) (lf 1144019870012129344) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470535) (lf 8117414143935113560072) (lf 52232641470535) (lf 52232641470535)) (lf 1859795) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 123156577148968) (lf 1335443) (lf 1335443)) (node (lf 132503030849705) (lf 131954818531374) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241869907) (lf 8560280116893024223240) (lf 6241869907) (lf 6241869907)) (lf 1040503)) (node (node (lf 96766755176584) (lf 900805697581842456) (lf 96766755176584) (lf 96766755176584)) (node (lf 138001394393243) (lf 1112466082901360648) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194654) (lf 9445777877827245113356) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872510601273245884)) (node (node (lf 981886983952621714) (lf 963864888726962204) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362592305) (lf 1071955127940530202) (lf 4362592305) (lf 4362592305)) (node (lf 128108608659657) (lf 8781641067768174051376) (lf 128108608659657) (lf 128108608659657)) (lf 3522835)) (node (node (lf 15503515783) (lf 7084360464600666636328) (lf 15503515783) (lf 15503515783)) (node (lf 1679501) (lf 135805658841168) (lf 1679501) (lf 1679501)) (node (lf 13503584176538181550126) (lf 1062977062656868432) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3244369))) (node (node (node (lf 1368199) (lf 954848892573876252) (lf 1368199) (lf 1368199)) (node (lf 434227) (lf 1008922877649125440) (lf 434227) (lf 434227)) (node (lf 51133398294557) (lf 693631313797922828) (lf 51133398294557) (lf 51133398294557)) (lf 1153058410315186360)) (node (node (lf 12147990681) (lf 864785696656195608) (lf 12147990681) (lf 12147990681)) (node (lf 68723839311901) (lf 990890333439754248) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504007331) (lf 8560136011600552755226) (lf 15504007331) (lf 15504007331)) (lf 9445881521099734106302)) (node (node (lf 121506572230797) (lf 8412580074508629049372) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151792) (lf 1153018270220443696) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925227) (lf 8707755018878469062716) (lf 1925227) (lf 1925227)) (lf 3326245)) (node (node (lf 128105521225897) (lf 1008923975550156840) (lf 128105521225897) (lf 128105521225897)) (node (lf 1958095) (lf 630578719991365640) (lf 1958095) (lf 1958095)) (lf 9372022478413690945710) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 15033794704) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515687) (lf 136354475868280) (lf 1515687) (lf 1515687)) (node (lf 139103322218701) (lf 7305757406889440149516) (lf 139103322218701) (lf 139103322218701)) (lf 9372081034554964132026)) (node (node (lf 10671546515) (lf 1080969473886257176) (lf 10671546515) (lf 10671546515)) (node (lf 106115557073053) (lf 1112485874379390988) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 8191345245313766752282) (lf 16443613413) (lf 16443613413)) (lf 141304224686305)) (node (node (lf 14966841503) (lf 9150611967044938924060) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504854511682) (lf 1153024867290767420) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 8707908141265799938108) (lf 1941613) (lf 1941613)) (lf 3424565)) (node (node (lf 130304007577741) (lf 123157383315508) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804051) (lf 9445426594857286320136) (lf 14832804051) (lf 14832804051)) (lf 111830139851395718072385586) (lf 3285391))) (node (node (node (lf 112161730035853) (lf 1135012668878323776) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120639541) (lf 136355549806712) (lf 8120639541) (lf 8120639541)) (node (lf 12913288357382577635358) (lf 999876089399083020) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 139105067049149)) (node (node (lf 32437539397651) (lf 1008893188418813980) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228341791) (lf 1112516660705427468) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 891809488611885104) (lf 131407143297191) (lf 131407143297191)) (lf 3326211)) (node (node (lf 160535408967720) (lf 1144046257351671838) (lf 160535408967720) (lf 160535408967720)) (node (lf 647235) (lf 1153030368271532102) (lf 647235) (lf 647235)) (node (lf 139104127590605) (lf 8707863110767084290118) (lf 139104127590605) (lf 139104127590605)) (lf 3375425)) (node (node (lf 131404458762415) (lf 963886880033259604) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976533143) (lf 8781496930589865377800) (lf 122609976533143) (lf 122609976533143)) (lf 8121131061) (lf 3441021)))) (node (node (node (node (lf 106501) (lf 15034024003) (lf 106501) (lf 106501)) (node (lf 106114751766697) (lf 1008908583192444980) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376087579) (lf 8560289124092278980616) (lf 6376087579) (lf 6376087579)) (lf 2089207)) (node (node (lf 10109185075051814371347) (lf 7822131139562495524888) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1126004373065261210) (lf 1112485874110955528) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 141302345490653) (lf 7305703371390492999706) (lf 141302345490653) (lf 141302345490653)) (lf 115457138711704186634747966)) (node (node (lf 6241361947) (lf 1135001674567352348) (lf 6241361947) (lf 6241361947)) (node (lf 4362543153) (lf 891809487940640816) (lf 4362543153) (lf 4362543153)) (node (lf 128108608430249) (lf 8781650074967428808752) (lf 128108608430249) (lf 128108608430249)) (lf 3293467)) (node (node (lf 57727112241161) (lf 1008908582387138600) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1071977669606621276) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 1153051255569743952) (lf 140203907735783) (lf 140203907735783)) (lf 3227993))) (node (node (node (lf 1122313) (lf 94569275457576) (lf 1122313) (lf 1122313)) (node (lf 1532083) (lf 9150548936441364922432) (lf 1532083) (lf 1532083)) (node (lf 12839492372788973043740) (lf 8707556834106585333772) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389615707)) (node (node (lf 98966516727954) (lf 123156846280728) (lf 98966516727954) (lf 98966516727954)) (node (lf 11658900736126696767516) (lf 1112511162878771208) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 59930430972003) (lf 8117459189826991996954) (lf 59930430972003) (lf 59930430972003)) (lf 2105473)) (node (node (lf 14832607389) (lf 9298023790048298139676) (lf 14832607389) (lf 14832607389)) (node (lf 680003) (lf 891816092325429308) (lf 680003) (lf 680003)) (node (lf 893035) (lf 999902477678149692) (lf 893035) (lf 893035)) (lf 3260715)) (node (node (lf 1044936280432255142) (lf 131956429094952) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 22549241934) (lf 8707493781512778776584) (lf 22549241934) (lf 22549241934)) (lf 141303419363561) (lf 3424615))) (node (node (node (lf 900812294652502150) (lf 131953073455150) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466535) (lf 1080981572540874836) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 8560136003903971360780) (lf 139103053717661) (lf 139103053717661)) (lf 70926889492573)) (node (node (lf 14429642887) (lf 1080980469002698776) (lf 14429642887) (lf 14429642887)) (node (lf 139100905971885) (lf 891789700019830796) (lf 139100905971885) (lf 139100905971885)) (node (lf 61029942616135) (lf 8707863086577828479002) (lf 61029942616135) (lf 61029942616135)) (lf 141303956119745)) (node (node (lf 4362330137) (lf 864785697058848798) (lf 4362330137) (lf 4362330137)) (node (lf 127008023060679) (lf 108859637760070) (lf 127008023060679) (lf 127008023060679)) (node (lf 200119438647402) (lf 9445804925813288452156) (lf 200119438647402) (lf 200119438647402)) (lf 3424567)) (node (node (lf 129754184654988) (lf 131953878990906) (lf 129754184654988) (lf 129754184654988)) (node (lf 1810645) (lf 8117360100739585015816) (lf 1810645) (lf 1810645)) (lf 2007251) (lf 3391859))) (node (node (node (lf 13892837521) (lf 123159664787542) (lf 13892837521) (lf 13892837521)) (node (lf 12416622745) (lf 1144050659827368056) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 1152998479011381260) (lf 140202833862875) (lf 140202833862875)) (lf 141304224653533)) (node (node (lf 10404368998033204142098) (lf 900812294920142876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953575611) (lf 1112518859728715788) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266164902) (lf 8707755012281399296048) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178761)) (node (node (lf 1368103) (lf 109962706878504) (lf 1368103) (lf 1368103)) (node (lf 876611) (lf 122052099571763) (lf 876611) (lf 876611)) (node (lf 8855504637150434525356) (lf 8781713137456840015942) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3227975)) (node (node (lf 1071961176731410598) (lf 1117010366875762774) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108007568553853078) (lf 8191246156226359771144) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 7852564533) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 3277185) (lf 548869) (lf 548869)) (node (lf 167130062790702) (lf 138553498894460) (lf 167130062790702) (lf 167130062790702)) (node (lf 8120868889) (lf 990866690986868744) (lf 8120868889) (lf 8120868889)) (lf 16980549861)) (node (node (lf 113261375783046) (lf 136354475409528) (lf 113261375783046) (lf 113261375783046)) (node (lf 12416524441) (lf 1117024664419237990) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 9445723834631716569100) (lf 140202833862815) (lf 140202833862815)) (lf 139104664395965)) (node (node (lf 120407194837147) (lf 9150341751067296202780) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 1153019920293822476) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738601) (lf 1044931877553176624) (lf 66527500738601) (lf 66527500738601)) (lf 3326217)) (node (node (lf 11745435815) (lf 1116987276863143976) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 127555362160720) (lf 1925325) (lf 1925325)) (node (lf 69826438324327) (lf 1062970465587003472) (lf 69826438324327) (lf 69826438324327)) (lf 3195211))) (node (node (node (lf 4764917767) (lf 810731505474502680) (lf 4764917767) (lf 4764917767)) (node (lf 132504104607889) (lf 1008911882130030650) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967070931) (lf 8781695088973470040072) (lf 14967070931) (lf 14967070931)) (lf 113643749955258445950943288)) (node (node (lf 14161207443) (lf 774711505085333528) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026781) (lf 891787497708085256) (lf 35738222026781) (lf 35738222026781)) (node (lf 17181712604) (lf 8707655920994969059354) (lf 17181712604) (lf 17181712604)) (lf 141304358887647)) (node (node (lf 6241361933) (lf 7084387479601361141788) (lf 6241361933) (lf 6241361933)) (node (lf 141300197744817) (lf 98418102501424) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835899561) (lf 8781713125362212110384) (lf 136904835899561) (lf 136904835899561)) (lf 3277089)) (node (node (lf 7046766601) (lf 9150449844055423057960) (lf 7046766601) (lf 7046766601)) (node (lf 7449731143) (lf 1112519965414375528) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 8781695135152958406748) (lf 140203773485231) (lf 140203773485231)) (lf 3277149))) (node (node (node (lf 1188972293469052934) (lf 123156577779752) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12685090997) (lf 1144037463540351040) (lf 12685090997) (lf 12685090997)) (node (lf 139103322218715) (lf 792710505600253964) (lf 139103322218715) (lf 139103322218715)) (lf 16980599003)) (node (node (lf 116560313417880) (lf 7895990173451506008088) (lf 116560313417880) (lf 116560313417880)) (node (lf 139101174472891) (lf 1062947927477813256) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 9445624763136495632410) (lf 7852630117) (lf 7852630117)) (lf 1729453183866994752)) (node (node (lf 4228112411) (lf 1008923974744850460) (lf 4228112411) (lf 4228112411)) (node (lf 125358554317000) (lf 103362079621180) (lf 125358554317000) (lf 125358554317000)) (node (lf 1007723) (lf 8560280145480326545468) (lf 1007723) (lf 1007723)) (lf 3178801)) (node (node (lf 19998916654) (lf 1080990365681238056) (lf 19998916654) (lf 19998916654)) (node (lf 14698602707) (lf 7305604282303086018568) (lf 14698602707) (lf 14698602707)) (lf 141303419347121) (lf 3178861))) (node (node (node (lf 147336437276676) (lf 131953878761530) (lf 147336437276676) (lf 147336437276676)) (node (lf 1368215) (lf 131956429471830) (lf 1368215) (lf 1368215)) (node (lf 9298154428528259072156) (lf 8117459182130410602508) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 114852675792889672658419772)) (node (node (lf 3825410057) (lf 9298122867041077215256) (lf 3825410057) (lf 3825410057)) (node (lf 9298023808194401632412) (lf 999876089398845452) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407277777123) (lf 846773492338098224) (lf 131407277777123) (lf 131407277777123)) (lf 9482770506746634698944)) (node (node (lf 158333969612828) (lf 1008911880250982430) (lf 158333969612828) (lf 158333969612828)) (node (lf 1035945575462789254) (lf 1112516664597741638) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132507057873069) (lf 1071965570347958342) (lf 132507057873069) (lf 132507057873069)) (lf 3522875)) (node (node (lf 3288719399) (lf 1035933478955040832) (lf 3288719399) (lf 3288719399)) (node (lf 6376054855) (lf 9445525674049088651272) (lf 6376054855) (lf 6376054855)) (lf 2056419) (lf 3449251)))) (node (node (node (node (lf 1161964988953313284) (lf 131951596429336) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 97318524526737) (lf 136355549380728) (lf 97318524526737) (lf 97318524526737)) (node (lf 189124053729304) (lf 1071931485487497224) (lf 189124053729304) (lf 189124053729304)) (lf 16443547829)) (node (node (lf 11879456909) (lf 138554572406908) (lf 11879456909) (lf 11879456909)) (node (lf 4094124059) (lf 630578718045208584) (lf 4094124059) (lf 4094124059)) (node (lf 140202699579551) (lf 9445732841830971326476) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345000124)) (node (node (lf 981871590655615122) (lf 864785696924631068) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325151) (lf 98416626106394) (lf 17114325151) (lf 17114325151)) (node (lf 1621361843598295080) (lf 8191345257408394657840) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3260685)) (node (node (lf 15503515811) (lf 9150368779262130241576) (lf 15503515811) (lf 15503515811)) (node (lf 128657491869900) (lf 135805524607056) (lf 128657491869900) (lf 128657491869900)) (node (lf 13503584176538450182222) (lf 1062971565098647632) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3342667))) (node (node (node (lf 11208302727) (lf 123155504037912) (lf 11208302727) (lf 11208302727)) (node (lf 8855301943827497320592) (lf 1135030263882940474) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16846119067) (lf 6493947545257412608012) (lf 16846119067) (lf 16846119067)) (lf 9445854497302812360888)) (node (node (lf 12147990675) (lf 1080956279746527256) (lf 12147990675) (lf 12147990675)) (node (lf 68723570860061) (lf 98415418146824) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772459235) (lf 846761397710192666) (lf 15772459235) (lf 15772459235)) (lf 140204578824383)) (node (node (lf 12684861595) (lf 7822284264148849655836) (lf 12684861595) (lf 12684861595)) (node (lf 141300197695665) (lf 1112511165563125808) (lf 141300197695665) (lf 141300197695665)) (node (lf 9150666052579048063144) (lf 8117459208518689669180) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195173)) (node (node (lf 128104984289447) (lf 131954818482216) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695943) (lf 6493884492663606050824) (lf 1695943) (lf 1695943)) (node (lf 8855513644349823500462) (lf 8781713150650979549278) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211615))) (node (node (node (lf 92919001391241) (lf 105564660170816) (lf 92919001391241) (lf 92919001391241)) (node (lf 93696104730989123072213014) (lf 1144046259633373248) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766813) (lf 8707655913298387664908) (lf 139103053766813) (lf 139103053766813)) (lf 17114816699)) (node (node (lf 10671562903) (lf 1080966175351324696) (lf 10671562903) (lf 10671562903)) (node (lf 139100906021037) (lf 693631311851765772) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081112293) (lf 1062934181703188506) (lf 134706081112293) (lf 134706081112293)) (lf 141304358772929)) (node (node (lf 12819095707) (lf 1117015863360159772) (lf 12819095707) (lf 12819095707)) (node (lf 15302557900) (lf 1071960077420576828) (lf 15302557900) (lf 15302557900)) (node (lf 16040943843) (lf 8560289152679581302844) (lf 16040943843) (lf 16040943843)) (lf 3309873)) (node (node (lf 163834346553390) (lf 837768498280611892) (lf 163834346553390) (lf 163834346553390)) (node (lf 1744981) (lf 8559982879317617229832) (lf 1744981) (lf 1744981)) (lf 1153054011731837104) (lf 3309933))) (node (node (node (lf 94568470151309) (lf 1026926277821235264) (lf 94568470151309) (lf 94568470151309)) (node (lf 1515577) (lf 1117024663345496150) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 8781541968785162420236) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768221)) (node (node (lf 12416393353) (lf 1117024659184746520) (lf 12416393353) (lf 12416393353)) (node (lf 4362592303) (lf 1044912086343639052) (lf 4362592303) (lf 4362592303)) (node (lf 128108608413863) (lf 8707709976285125509168) (lf 128108608413863) (lf 128108608413863)) (lf 3195139)) (node (node (lf 124256760676515) (lf 131956429013022) (lf 124256760676515) (lf 124256760676515)) (node (lf 128106595147913) (lf 1071965574978715718) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823917) (lf 8707854103567829532742) (lf 132507057823917) (lf 132507057823917)) (lf 3309885)) (node (node (lf 11142328850567662002214) (lf 15034024108) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 122609976631495) (lf 8191201120230085984264) (lf 122609976631495) (lf 122609976631495)) (lf 1859763) (lf 3375485)))) (node (node (node (node (lf 10872832134) (lf 15033794627) (lf 10872832134) (lf 10872832134)) (node (lf 106114751783057) (lf 1035951071275302958) (lf 106114751783057) (lf 106114751783057)) (node (lf 8255152219) (lf 8707854069482969071624) (lf 8255152219) (lf 8255152219)) (lf 974951)) (node (node (lf 1204243) (lf 7822122132363240767512) (lf 1204243) (lf 1204243)) (node (lf 855787295844221082) (lf 806229004821676040) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161129118) (lf 8781713105571002810380) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2089087)) (node (node (lf 1286173) (lf 123156846313500) (lf 1286173) (lf 1286173)) (node (lf 4362575921) (lf 1112519960179884058) (lf 4362575921) (lf 4362575921)) (node (lf 128108608659625) (lf 9445723854422925869104) (lf 128108608659625) (lf 128108608659625)) (lf 3162395)) (node (node (lf 8486285992611741450374) (lf 1008905283852206120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611405) (lf 140749501890640) (lf 15906611405) (lf 15906611405)) (node (lf 132507192090855) (lf 1071984262045827152) (lf 132507192090855) (lf 132507192090855)) (lf 3260753))) (node (node (node (lf 1630343) (lf 963856091828633628) (lf 1630343) (lf 1630343)) (node (lf 483379) (lf 1080980471687053376) (lf 483379) (lf 483379)) (node (lf 68725718605853) (lf 8117261023746805940236) (lf 68725718605853) (lf 68725718605853)) (lf 2056315)) (node (node (lf 14295474329) (lf 109962706747416) (lf 14295474329) (lf 14295474329)) (node (lf 68723570810909) (lf 990866692798906376) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772442787) (lf 8707709964190497603610) (lf 15772442787) (lf 15772442787)) (lf 9445881521099733975230)) (node (node (lf 121508719730843) (lf 8486367050803601473564) (lf 121508719730843) (lf 121508719730843)) (node (lf 1153027620231119024) (lf 1153019922709741616) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449976939) (lf 8781541995173441486908) (lf 7449976939) (lf 7449976939)) (lf 3162411)) (node (node (lf 128104984289417) (lf 1080981569588084776) (lf 128104984289417) (lf 128104984289417)) (node (lf 22549241934) (lf 8117197971152999383048) (lf 22549241934) (lf 22549241934)) (lf 132507192107241) (lf 3342687))) (node (node (node (lf 756688309946753158) (lf 16107536528) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1515671) (lf 1035953272043389028) (lf 1515671) (lf 1515671)) (node (lf 123709890863261) (lf 846753701128798220) (lf 123709890863261) (lf 123709890863261)) (lf 2072701)) (node (node (lf 14429642899) (lf 123158725328920) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472877) (lf 846775145632071692) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008067021611234) (lf 8560280126788628873242) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304224555201)) (node (node (lf 999903581552459926) (lf 1080990364875931676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027664488512300269574) (lf 1153057306910392380) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68726792478821) (lf 8781695117560772362300) (lf 68726792478821) (lf 68726792478821)) (lf 3522869)) (node (node (lf 130304812884109) (lf 1135006073687605300) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832804051) (lf 6936768480020026228744) (lf 14832804051) (lf 14832804051)) (lf 2023669) (lf 3309935))) (node (node (node (lf 10671497351) (lf 117661167124566) (lf 10671497351) (lf 10671497351)) (node (lf 4362543145) (lf 138554573062268) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357382577569822) (lf 1044912086343876620) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 141304224719085)) (node (node (lf 50031738724379) (lf 1080950782456741916) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 1062926485121556492) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 8117459201921619902512) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3416479)) (node (node (lf 160535408869380) (lf 783720904437121064) (lf 160535408869380) (lf 160535408869380)) (node (lf 745551) (lf 1153057307581481030) (lf 745551) (lf 745551)) (node (lf 139104127590573) (lf 8781650087062056714310) (lf 139104127590573) (lf 139104127590573)) (lf 3547567)) (node (node (lf 16040468655) (lf 123159530799188) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951430) (lf 9445579717244617195528) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389566565) (lf 3539325)))) (node (node (node (node (lf 1105927) (lf 126458870415427) (lf 1105927) (lf 1105927)) (node (lf 97318390276241) (lf 1008911881727377460) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967087323) (lf 8707863076682223829000) (lf 14967087323) (lf 14967087323)) (lf 2023655)) (node (node (lf 1237139) (lf 7895918115857467949080) (lf 1237139) (lf 1237139)) (node (lf 1126003273486450842) (lf 846751500763291656) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752589668572) (lf 792718202181648410) (lf 140752589668572) (lf 140752589668572)) (lf 115457138711704186634616894)) (node (node (lf 33537051025421) (lf 1144008873822109724) (lf 33537051025421) (lf 33537051025421)) (node (lf 8657575993) (lf 891811144321777712) (lf 8657575993) (lf 8657575993)) (node (lf 136905372803301) (lf 9445732861622180626480) (lf 136905372803301) (lf 136905372803301)) (lf 3490079)) (node (node (lf 3288670217) (lf 900825489865179176) (lf 3288670217) (lf 3288670217)) (node (lf 5436465223) (lf 1153042462899437660) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 1153052355081388112) (lf 132507192058031) (lf 132507192058031)) (lf 3277145))) (node (node (node (lf 9740061028098481635332) (lf 810740301567524904) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466531) (lf 1026943873228505152) (lf 1466531) (lf 1466531)) (node (lf 1567320846287716380) (lf 8781343810401557757964) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 8389615675)) (node (node (lf 116558702772370) (lf 131952939302936) (lf 116558702772370) (lf 116558702772370)) (node (lf 11658900734477227950108) (lf 1044909887320383496) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7047258211) (lf 8191246166121964421146) (lf 7047258211) (lf 7047258211)) (lf 70927023841401)) (node (node (lf 121508719730829) (lf 9371810766343270563868) (lf 121508719730829) (lf 121508719730829)) (node (lf 811075) (lf 891816088298897468) (lf 811075) (lf 811075)) (node (lf 7449960547) (lf 1044938474622943292) (lf 7449960547) (lf 7449960547)) (lf 3309867)) (node (node (lf 1044931881915957384) (lf 1117015864165466152) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 22549241934) (lf 8781280757807751200776) (lf 22549241934) (lf 22549241934)) (lf 132507192074417) (lf 3178857))) (node (node (node (lf 1155085) (lf 864790094165835828) (lf 1155085) (lf 1155085)) (node (lf 1466519) (lf 1117015867118256212) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344076) (lf 8707709956493916209164) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889492541)) (node (node (lf 7895918115861830975622) (lf 9298113859841822457880) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100905906333) (lf 1112497969007476748) (lf 139100905906333) (lf 139100905906333)) (node (lf 57731273252903) (lf 8707908122574102265882) (lf 57731273252903) (lf 57731273252903)) (lf 141303419248833)) (node (node (lf 4362313753) (lf 123156846329886) (lf 4362313753) (lf 4362313753)) (node (lf 127008023044231) (lf 135802974240838) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639378441399517284) (lf 990900775847329862) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506487)) (node (node (lf 1062952877965025420) (lf 1135009372222488634) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16443482325) (lf 8191147077034557440008) (lf 16443482325) (lf 16443482325)) (lf 2007219) (lf 3424627))) (node (node (node (lf 13892968593) (lf 1035945571703898198) (lf 13892968593) (lf 13892968593)) (node (lf 16711622837) (lf 1144052858850623612) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 8191345237617185357836) (lf 123710025195679) (lf 123710025195679)) (lf 141304224653501)) (node (node (lf 10404369013426501156891) (lf 1008898685977034780) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953575599) (lf 1071933684510515212) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 8781541988576371720240) (lf 1908841) (lf 1908841)) (lf 3211529)) (node (node (lf 3154452519) (lf 123156846411816) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 122057803939920) (lf 876635) (lf 876635)) (node (lf 9298240007368015970476) (lf 9445795924111591833670) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3260743)) (node (node (lf 1450033) (lf 125359359361124) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 8560181037701221892104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980582645) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 15033565251) (lf 155655) (lf 155655)) (node (lf 167130062790696) (lf 139653010522238) (lf 167130062790696) (lf 167130062790696)) (node (lf 189124053745748) (lf 999873890375827464) (lf 189124053745748) (lf 189124053745748)) (lf 16980549845)) (node (node (lf 113261375897744) (lf 138553498665084) (lf 113261375897744) (lf 113261375897744)) (node (lf 16711622825) (lf 1135043461646352504) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 8560289126291302236172) (lf 140202699612375) (lf 140202699612375)) (lf 139104127525053)) (node (node (lf 102815008776339) (lf 9297915703657241051164) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 891811142845382682) (lf 17114325179) (lf 17114325179)) (node (lf 1621361843598311524) (lf 1062946276331094064) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3178765)) (node (node (lf 11342766215) (lf 1144008874627416104) (lf 11342766215) (lf 11342766215)) (node (lf 1794255) (lf 127551335628880) (lf 1794255) (lf 1794255)) (node (lf 61030076833839) (lf 1071977664975962192) (lf 61030076833839) (lf 61030076833839)) (lf 3244363))) (node (node (node (lf 4765048839) (lf 837753103238774808) (lf 4765048839) (lf 4765048839)) (node (lf 7084346957107568115856) (lf 8412580091001303466042) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16846151899) (lf 9445777875628221857800) (lf 16846151899) (lf 16846151899)) (lf 141303956283625)) (node (node (lf 14161240211) (lf 7822176175558769311768) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 891811141637423112) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040483) (lf 8781442897289941483546) (lf 6913040483) (lf 6913040483)) (lf 141304358887615)) (node (node (lf 6241624093) (lf 1008908581581832220) (lf 6241624093) (lf 6241624093)) (node (lf 106115557171377) (lf 96765009854512) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474212521) (lf 9445795912016963928112) (lf 128108474212521) (lf 128108474212521)) (lf 3293473)) (node (node (lf 57727649128457) (lf 9298023796645367906344) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 1153049059969204328) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 8781713149551467921500) (lf 140203773452463) (lf 140203773452463)) (lf 3293533))) (node (node (node (lf 1188972293469052932) (lf 131952670801960) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16443187381) (lf 1080990367291850816) (lf 16443187381) (lf 16443187381)) (node (lf 123709890977949) (lf 8117360102938608271372) (lf 123709890977949) (lf 123709890977949)) (lf 16980598971)) (node (node (lf 1237015) (lf 9150368770466037219352) (lf 1237015) (lf 1237015)) (node (lf 103916399665325) (lf 1112518859460280328) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132963) (lf 990876586591518746) (lf 130307766132963) (lf 130307766132963)) (lf 1729453183732744256)) (node (node (lf 6375596059) (lf 1080981568782778396) (lf 6375596059) (lf 6375596059)) (node (lf 14228750536) (lf 135802303152188) (lf 14228750536) (lf 14228750536)) (node (lf 16040960235) (lf 8707854098070271393852) (lf 16040960235) (lf 16040960235)) (lf 3211569)) (node (node (lf 19999309870) (lf 1117024660258488360) (lf 19999309870) (lf 19999309870)) (node (lf 14430134419) (lf 693629114774667272) (lf 14430134419) (lf 14430134419)) (lf 141303419314353) (lf 3195245))) (node (node (node (lf 95118293082253) (lf 954868683783176256) (lf 95118293082253) (lf 95118293082253)) (node (lf 2023591) (lf 1117015867252473942) (lf 2023591) (lf 2023591)) (node (lf 9298167940976408625308) (lf 8191246158425383026700) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 114852675792889672658288700)) (node (node (lf 204809) (lf 9371909843336049639448) (lf 204809) (lf 204809)) (node (lf 9298010295745849426076) (lf 999897532962947084) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108608643271) (lf 8117414165925346115632) (lf 128108608643271) (lf 128108608643271)) (lf 9482770504547611443392)) (node (node (lf 158333969612824) (lf 7896161313535881281566) (lf 158333969612824) (lf 158333969612824)) (node (lf 1035945575865442438) (lf 1062958375723958342) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 139104127639781) (lf 1153030364848586822) (lf 139104127639781) (lf 139104127639781)) (lf 3178813)) (node (node (lf 4228259887) (lf 131954281644096) (lf 4228259887) (lf 4228259887)) (node (lf 6376054807) (lf 7305757404690416893960) (lf 6376054807) (lf 6376054807)) (lf 2056403) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 123155771842588) (lf 1204359) (lf 1204359)) (node (lf 132503030849709) (lf 138554572636284) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 1152996279988125704) (lf 1794139) (lf 1794139)) (lf 16443416757)) (node (node (lf 11879456905) (lf 6198808653873847435288) (lf 11879456905) (lf 11879456905)) (node (lf 94905178124558541550665754) (lf 806221308240166920) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194702) (lf 8707908114877520871436) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872513899808129212)) (node (node (lf 981886983952629915) (lf 109962706780188) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9371810785588751483038) (lf 84670381948954) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 132506789404901) (lf 8560280138883256778800) (lf 132506789404901) (lf 132506789404901)) (lf 3293453)) (node (node (lf 11745419399) (lf 9297942731852075089960) (lf 11745419399) (lf 11745419399)) (node (lf 1810637) (lf 130853897093200) (lf 1810637) (lf 1810637)) (node (lf 13503516619794991923246) (lf 1071978764487606352) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3178833))) (node (node (node (lf 13355786375) (lf 1134990678645768216) (lf 13355786375) (lf 13355786375)) (node (lf 8855301943827497287824) (lf 123158725656640) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9224371956933029675162) (lf 6936669403027247153164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153058410315284664)) (node (node (lf 14295474323) (lf 9150341748868272947224) (lf 14295474323) (lf 14295474323)) (node (lf 35738221977629) (lf 135798813491208) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789603) (lf 8117414153830718210074) (lf 15369789603) (lf 15369789603)) (lf 140203773386943)) (node (node (lf 14832345243) (lf 7896071240443822080028) (lf 14832345243) (lf 14832345243)) (node (lf 869299194305118384) (lf 1112516663121346608) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8855486620552901755048) (lf 8191246184813662093372) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227941)) (node (node (lf 128104447402121) (lf 1008922876038512680) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040845519) (lf 6936606350433440595976) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762365821102) (lf 8781713156148537688168) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3244383))) (node (node (node (lf 110511187435657) (lf 13423181968) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515699) (lf 123159665246294) (lf 1515699) (lf 1515699)) (node (lf 123709890928845) (lf 8781442889593360089100) (lf 123709890928845) (lf 123709890928845)) (lf 16846250171)) (node (node (lf 10268893319) (lf 7896071238244798824472) (lf 10268893319) (lf 10268893319)) (node (lf 139100906021021) (lf 806229005090111500) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906709733) (lf 1071941381092147226) (lf 15906709733) (lf 15906709733)) (lf 141304224751857)) (node (node (lf 14966579355) (lf 1144037461124431900) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 1153024867290284083) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 8707863105269526151228) (lf 16846282987) (lf 16846282987)) (lf 3375413)) (node (node (lf 103915728511117) (lf 864790096044884020) (lf 103915728511117) (lf 103915728511117)) (node (lf 6241820755) (lf 8707556831907562078216) (lf 6241820755) (lf 6241820755)) (lf 1153054011731804336) (lf 3342701))) (node (node (node (lf 112160656195725) (lf 131954281414720) (lf 112160656195725) (lf 112160656195725)) (node (lf 4362543157) (lf 131956697989220) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357382577635406) (lf 9445624755439914237964) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 141304224768189)) (node (node (lf 101165338640520) (lf 9298275989428408090648) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362592287) (lf 1044933529236733964) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526599) (lf 8781496952580097933360) (lf 131407143526599) (lf 131407143526599)) (lf 3293443)) (node (node (lf 6778429481) (lf 1117024659587399710) (lf 6778429481) (lf 6778429481)) (node (lf 15638012041) (lf 1071965570952183878) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091597) (lf 8781641079862801956934) (lf 139104396091597) (lf 139104396091597)) (lf 3326269)) (node (node (lf 11879702695) (lf 125357748748388) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631447) (lf 8560136001704948105224) (lf 122609976631447) (lf 122609976631447)) (lf 1728691) (lf 3391869)))) (node (node (node (node (lf 872488965) (lf 123156979802158) (lf 872488965) (lf 872488965)) (node (lf 132504104607919) (lf 131956429144110) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241869851) (lf 8781641045777941495816) (lf 6241869851) (lf 6241869851)) (lf 974935)) (node (node (lf 1812127763) (lf 1008892088638734360) (lf 1812127763) (lf 1812127763)) (node (lf 1126004373065261234) (lf 1112473779482869768) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918370892693662) (lf 9445795892225754628108) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023726687)) (node (node (lf 1946378253) (lf 131952939335708) (lf 1946378253) (lf 1946378253)) (node (lf 70922862567473) (lf 846775148047990832) (lf 70922862567473) (lf 70922862567473)) (node (lf 132506789404841) (lf 8560289146082511536176) (lf 132506789404841) (lf 132506789404841)) (lf 3195163)) (node (node (lf 1384489) (lf 7084387486198430908456) (lf 1384489) (lf 1384489)) (node (lf 14832738445) (lf 140754065293392) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735787) (lf 1153049056546455632) (lf 140203907735787) (lf 140203907735787)) (lf 3293521))) (node (node (node (lf 13355901063) (lf 123155772473372) (lf 13355901063) (lf 13355901063)) (node (lf 417811) (lf 1008923977160769600) (lf 417811) (lf 417811)) (node (lf 1567320846287716436) (lf 8191048000041778364428) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 8523849851)) (node (node (lf 14295670937) (lf 954857689203769368) (lf 14295670937) (lf 14295670937)) (node (lf 11658630518499585720348) (lf 1112510063367127048) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1053968771944571042) (lf 9445579727140221845530) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 9445881518900173848766)) (node (node (lf 12684861581) (lf 1080969474154692636) (lf 12684861581) (lf 12684861581)) (node (lf 1153027620096901296) (lf 1153018270221000752) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315742819) (lf 9445624781828193304636) (lf 7315742819) (lf 7315742819)) (lf 3195179)) (node (node (lf 128105521160329) (lf 1026943871617892392) (lf 128105521160329) (lf 128105521160329)) (node (lf 22549241934) (lf 8190984947447971807240) (lf 22549241934) (lf 22549241934)) (lf 141303419363565) (lf 3514795))) (node (node (node (lf 900803498022609030) (lf 136350985748600) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 2023609) (lf 131956832010342) (lf 2023609) (lf 2023609)) (node (lf 139103322218653) (lf 8117414146134136815628) (lf 139103322218653) (lf 139103322218653)) (lf 70926889607277)) (node (node (lf 10671546503) (lf 7896161310237346398232) (lf 10671546503) (lf 10671546503)) (node (lf 139101174472861) (lf 891789696731340812) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 8781641055673546145818) (lf 1892455) (lf 1892455)) (lf 141303956250849)) (node (node (lf 2080612377) (lf 9150620974244193681436) (lf 2080612377) (lf 2080612377)) (node (lf 12027736546106338197510) (lf 108857020432435) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441399517284) (lf 9445777904215524180028) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359031)) (node (node (lf 103365905588364) (lf 864793394579767354) (lf 103365905588364) (lf 103365905588364)) (node (lf 1745107) (lf 7305703361494888349704) (lf 1745107) (lf 1745107)) (lf 2056437) (lf 3342703))) (node (node (node (lf 11745239175) (lf 15034024080) (lf 11745239175) (lf 11745239175)) (node (lf 12953526453) (lf 139654084690046) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357382309134366) (lf 1062926485121794060) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 141304224719069)) (node (node (lf 32437673615379) (lf 6862945485923151052828) (lf 32437673615379) (lf 32437673615379)) (node (lf 8523341871) (lf 1062947927746248716) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 8191246178216592326704) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3547567)) (node (node (lf 1315106070263562244) (lf 837764099965665320) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 876623) (lf 120958292295760) (lf 876623) (lf 876623)) (node (lf 9298240007368016167116) (lf 8707908146763358076998) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162439)) (node (node (lf 16040452263) (lf 1117009267364134996) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 891787498379329544) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389566549) (lf 3359103)))) (node (node (node (node (lf 1543577607) (lf 16107962435) (lf 1543577607) (lf 1543577607)) (node (lf 132503030833321) (lf 8412580087702768582708) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832853203) (lf 8781650052977196253192) (lf 14832853203) (lf 14832853203)) (lf 2023639)) (node (node (lf 1269907) (lf 1008893188150378520) (lf 1269907) (lf 1269907)) (node (lf 1126004372998078618) (lf 846775145363636232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101313244) (lf 8117360110635189665818) (lf 15101313244) (lf 15101313244)) (lf 115457101795695841518534718)) (node (node (lf 51129237069837) (lf 1008901984511967260) (lf 51129237069837) (lf 51129237069837)) (node (lf 8657575985) (lf 891809491229130800) (lf 8657575985) (lf 8657575985)) (node (lf 132506789388489) (lf 8707908134668730171440) (lf 132506789388489) (lf 132506789388489)) (lf 3178785)) (node (node (lf 7046832169) (lf 7822284270745919422504) (lf 7046832169) (lf 7046832169)) (node (lf 6376005711) (lf 1112516666208354398) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735759) (lf 8560289170271767347292) (lf 140203907735759) (lf 140203907735759)) (lf 3178845))) (node (node (node (lf 1188963496369373188) (lf 837761899331797032) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466515) (lf 131956429291584) (lf 1466515) (lf 1466515)) (node (lf 12839492372788973043740) (lf 9445426597056309575692) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8523833403)) (node (node (lf 954862087519273106) (lf 1116987275789402136) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11658900736126696718364) (lf 1044933528968298504) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7315693667) (lf 8560181047596826542106) (lf 7315693667) (lf 7315693667)) (lf 70927023841345)) (node (node (lf 990895282651873420) (lf 954873082634993692) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14295867593) (lf 1112497972228702268) (lf 14295867593) (lf 14295867593)) (node (lf 8255299691) (lf 1062952873400860732) (lf 8255299691) (lf 8255299691)) (lf 3326251)) (node (node (lf 1044936279962468488) (lf 1135030262674980904) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 2752593) (lf 9445363544462503018504) (lf 2752593) (lf 2752593)) (lf 141303419363505) (lf 3211625))) (node (node (node (lf 147336437276676) (lf 123157383086132) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564839) (lf 1117024663211278420) (lf 1564839) (lf 1564839)) (node (lf 8265136760400524181660) (lf 8781496932788888633356) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889361469)) (node (node (lf 1253401) (lf 9371900836136794882072) (lf 1253401) (lf 1253401)) (node (lf 7084401006900703232156) (lf 98415686582284) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61029808365639) (lf 8781695098869074690074) (lf 61029808365639) (lf 61029808365639)) (lf 9482770506747171700960)) (node (node (lf 1297071879068287000) (lf 1008901984646184990) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1035945575865450695) (lf 990900781685899334) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 200119438647396) (lf 999907975236288582) (lf 200119438647396) (lf 200119438647396)) (lf 3522871)) (node (node (lf 129754989961356) (lf 109964049088576) (lf 129754989961356) (lf 129754989961356)) (node (lf 2007253) (lf 8560081958509419560968) (lf 2007253) (lf 2007253)) (lf 2056439) (lf 3539315))) (node (node (node (lf 13892968607) (lf 131955757809750) (lf 13892968607) (lf 13892968607)) (node (lf 12953526441) (lf 1080990369707769956) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862871) (lf 8560280119092047478796) (lf 140202833862871) (lf 140202833862871)) (lf 141304224522429)) (node (node (lf 10404369013426366930962) (lf 8412471988117571960860) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953575583) (lf 1071955127001006092) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755045) (lf 9445624775231123537968) (lf 66527500755045) (lf 66527500755045)) (lf 3227913)) (node (node (lf 6912548903) (lf 1026915284315570216) (lf 6912548903) (lf 6912548903)) (node (lf 1486246157188972610) (lf 122053777408080) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9298226494919463764140) (lf 9445804931310846591046) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3293511)) (node (node (lf 35737416622121) (lf 126458870988902) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885333) (lf 8707754990291166740488) (lf 8120885333) (lf 8120885333)) (lf 16712114405) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p36560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c1024edd862a0e6c1bb8edd0ab62ffc014808b010a3b960f18ee5040a3bc639a87e90e893b7618a8ede9d170c5403481411d163a6e091811918613a2e1bb8e9b18623a2c6604e9b86ee3a6c2ad8c6b00c63b743844e9b86ea3a6c3e249db8fd61e8214dccc1040a081c0f181a71aee16ec2d7854f05360a34494886500ce276a776ceed0f8d3bbe1ea83f89ddb1fac3a383151dcd3b7e3e38edd8fd61c840b24ec9824210f2034c3a100d20e7c1cd83771d9234bc69b8d331a6a156c76d87cb1a5a1f4c3d2839f1a5e0dd421e811502363b3465547bb8f761f943fe4ed18c3e0fe2764c3a100d20e7c1cd837706ea3b4476c8ec917fe3b7c2ad8eed17f13b261cf8ec91d7e3ae2764cedd06ee3b4c7648d6c9ddb049c775c7cb1bfe10f276ec3a100d20ddc76e8ed31af93b761cd831506ee3b743528d7b1dd3156c3e387eb0e8e3b9e0ce82069dcb0ddc0f1828d03913b460fe839b062a3b443f58747040a078c771c08701123b8601480929da30ddc3e3855b1da13b7e5fd8c0118063b6e20e86a51db53b7620e8edb8936125276cc0290116020a76bc12708793b5604f869280d30ddc0348ed38ab63afe3e38eb78fd63aaa034cd33062e0e6c7698ebf073e35cc35d81fd06663b2443589e11ada01a420e8eb69da734cc1cd8ed10fd61d1c102820703c60224014819d17fd3b4663587091d9d3afe69986bb03fa3b2475f8d6c9d9f048c0314ec99a660e7c6b98ec9022a04846608ecd813e3b2e214810c9d930dd421e8ec78f4a1f4c3ca83be9d7f0ccc75f8c6b02463b160318ec38e223b063b88799077d3afe18b8ebb08ae3af64f4806710e53aee1cb839b00de022c5ff80e7077e1e5c3cc87b30ee21d34394820502d2078c08c80891982003c3494eb986ee156c6b94eb7892a28fc75ac5970b993ace00b80609d630efc757c2071d5b39f43cb4eab8f220efa754c61f0c361262753c25b0bda13da752c05f0e0e1c243f487eb0e2a1bf407d800700813a8e00b80409d4313046b547198fa61c6274fc5bf0b5d3a7603187071d371fa438a8e99851a03f274bc6a509293a5633786790be13a4e017836b06c53a460cf8e089cb31f143e687e90f661c543878e589d1f3a0c0304e8d8cc604a4745c55b1b96018a744c55b1d0f39c43d34e85847e08f400a4e839b96156a703c0171c0d3a06274836906c539fe030870f0f661cf40e34e07834e381a73ec7b30e9939ee3cc87a9076e0dd421c4e79873201ca73bc1b701da016a73ac38f07b60d1a739cdcb0ab139c63d987cc9cdf0e4c0394497850a03ba249c497070e124a2cfc389071612422cbc59f0b2e0e32736c0d507ed38de30d83071c6d1ad630d86b49cd70b34323868a849708ec163824a852b08ec14a478d8f1a0dfa734c0611ccf0edc732c7110ee21e6214ac305052918be30c862e9cc71f8437f46338c3218ca730c7eb0f8d379630c8de49cbf0a246f24e5d824a327a147c235051d1fde3fc87f69cb7098419a4e5980be000c07d4e579b9a1c1a72ac0d91ca70f041fc4e518f561fa43c747538fca1d4a3b0c7f90ec11d460c484f88deb1bd43a882429c9f131c2f847e38fc6090a71ac6191c69393617f83349c97179c3464e49861616b23aac56d03bd1bde37b8754848708cc1214e478c3619043584e458476193414f47e39c721f8a721c1611c831c2471fc7eb0e4138f666a811718fd1f6630c860304fa18b237cc6f90fb2174a71dc4ab09f138e63f887509c6f193435a47578df21d5c1264e358bfa18b2719c239049538c629d855a8d27108c086468f8d26175c3474e2f91f2264c15489969c5b08ec323829c9c57187c06883c107ed384630c85ff1c2138a630286911c4f179426a4e2584760a52711c6191c45374e3038690934309346e9877291e31864478499f8c3a063425984f6866f26944d083ff133d0cce19b82510665373e1bf80651b9e1e0a711c2870c0218c2710c25104be06fa544ca49150e1afc5444e1f813e04323e1c0b500dd0c96196832504d51bc637887c29c3b0e5c09c806e8eb70a0c319474383da09343a187e50eb5386630c8e189c370e4c0384e19850e18ca70bc3770982156428687c70fd61efa70ac2851c27034407741c1831213ea0dec1bd04a60702708c2870c61236646c88ea93670a2431948f1851218c2473c9bd11c326cc1ff89ae91b323841ff88d891bf23c447383ff11bd383e0c884ab09ed38362ff862a9c170364246830d07ee179c35a4e098036381e03082031c0b1c243f587469b83020c042805900ae036418482851b81380e3f487349c031c346ffc7d30f4937f60d281749bf7151c0b6818d031616b26fcc6050be137de00c81a5008137d6378873c9be7151c1c647318f661cc26f8c4250be137be3f587369bdb10a41c64dc9803637240304deb833a37a601180409bcf15040f481c69bcb17f43174de3836a01626f0c05900ae377e14281ba9bbb0a0419a4ddb8fe21f6a6ecc72b0eef1fa43bb4dd78fd61bf26eac53b0ab1374e3fc87569ba31cd46e7c7e90e0d37363f487149b971f343d9870e9b9305d4385872f8fc21cba6e3c4c10ab1371605480149b870ebc2d84dc18c3a06241354dbf860e193414c4dbd876602226ddc393069136e614080ee9b6f2a1428089c69b6b062427b4db381a20fda270c1b3035a09aa253c4a709c1) (ReplayFast.packedGroup 6 0x34ac1cf8d2f074234d469980690caa07f41cd8377083a138c1cb8657093634dc199831f0f760e342cb85991e862f9c1df80e70f221e4c3cc87eb0fc21dc43e3879b0e5215640b384b902820d3424c83cd07c210223ddc39713ce21bc033869f87b6119232bc397083a07f423186571a6e0ccc18f89e100ce21aa32bcedb02a23cc2271c29b1a560e7c697841d074234d459e8d3300d207f41cd8f2d093634dc1998657063e3c742e884fd071e0e342cb85990b2a07744e589e513d607940f384e30f761a7a796c29b1a560e7c69783a11a6a01a432a8f271e593cd600b8ec300c13a6e1c78e9a9e5b34dc0fe8333063e07744f04f2787363b6c0a8838f1e613c2e0d38749862a039c10387490dff1f8437f8047808e00040224f0984c20cba782c6ff0fc21d2274dcf3508b93a2e1ec83d31d7539560668db89afb1c3477a816896eb187c72a4b738dca1b7c141832e907306140fd483184760a5a14dc0690caa3a2c14d8d631e4e198c32e8d6716e63c8c1cb865506ee0c546be814116ea052c099842308c620c40458f0501ce059c39087270fd61ecc39b874d040e069c6b085bb10720ab40e54839913236e449b48319d3620e436e883096eb05041ba8f0b16ea32e2772c7150fd21c7a6becd7d01e204cc7844d7d9abe0dd47858cb9028e2dd25b9cd6709360e5c20e8f2e853701a41cf8b73053635a43318d72853701a45b98f2d07423a2c1cd8f3b0282054c0a78f3f1ada35ec6be8cc1062a049c3528ee51e2e3d0c3938bff0f661d3414d4f3f8cc63cfc65d4f438052022c0424f3b80d22dcc745839b1db23cec6b68bff1e7b0c540938f389e77198c5fc83151e7632ec2148f39022a387a5b9ce8b073e2dcc18a8f3d02823b040b380e717f63d060458e1c9e7f046478b8ec19d821ca279ec39f1e7a32f40998ed49e7b0e7c1cd8ed917f63cee18a81191e73039c1df81691aff1e64662c7710e512dce1d08e8b00d219541ba8cc50282053c0a88b730cba330408c8b759e2e1c843f587171d312dce20e8397073635fc7988b7316ea3cde09c84651e6b0f741ea8f339d760e32798c41d09361a9422e848f1ca7187c7294ebb8a9e15342f84cc59d1601a432a8cc50cba0c5c79881331d753cc603486551d160e84662865d1af62d9c0fe86bb06660c5c20e8397073633047728087071a153c14e8ebb051a019c4eb4cc5883a07f41cd8f311db60ccc18a8f33022a046470f8cc49e670e5c1cd8f330266043449b800f071a16640444f3396e60e6c6628ee5010e0e342a7829d051a275c03389249e630e846bfc41d072e35fc24d8f2f8272118a796c65d0cbe35b2793cd630cc63572745c0691d163c9c0fe839b1e570c54794c1231d9e1c3c38487b30fd61d34390820503c63b8c0a08f169e4f31ac3318c649e2f0c540b24f158e761c6407e4eff87b6119a75cc1e303913a2e1cd8eb91d16318c7678123062a1c3c38487b30fd61d34390820503c63c9c77f4e8b87360e7c63383151d9e048c38787090f661fac3a68721040a078c78a8085010e00a40a08e8b17f53c561cf8f1718cd3ae61c780690caa107475c8d630cba359c24d8f1387b6117277fc085010e00a40a08e8b17ed3ae60fe839b07423bfc75c8c6b1af60c5476787090fd61c8478980931da63ca2789c31518d63b3c38787b30e9a08140f187090fd61c8477f839b00523c4a75cc38f00d2197478a8eff074201a432a839b1d720c54767870f0e121ecc3f5874d0e4208140f18ed3010d3c56034865d07420e3c32a81fd0736024c0148f151d73107456e8c6f18da126c76d86a508ba054475c4f15862a3bfc1cd8f149e533b6c19981dd10993c9e6318f1782463c5a792c1e30282022278bc1fd012600a41cd8f251e2e318a792c02907360e7c78b8c669e473c846b283a71abd3c861d0839f1ae93c7e2d08f1d83ba279a78dc7b30e9a3c660f482049e2f0c5478acecf0e1e1c243d987eb0e9a1c8410281e31e273b4c0444dd79bae1f1a788c6a50b5d1136226838c9e1f17f43484f0d8c8e0a5a781c0e702d13a6e0938e9a8ed31fac3b44ee985020cba76fc7350fd21d9a74dce1d1ab90ae60ee885480d301a469580691d360c540938119022a0ddc6b18f0b1aba3c242ad809f05713a6e0348e9b02820c541bb8edf1ac53a6e18a80691d363c0c1bb8ee91ac53a6e0348e9b1a553bf60f181c69d370ddc77e8115062a3a6c091812718d631942ad809f0d260ae621187c70f96050408887eb0fa60a2c390876b0572090405d80df02cd3c2e08c8cb89e1332e476a8d5c9e0f0f3421f4f0581162fda781c39b1db22fda780c14f1da93bfe77f814f1d353bfe08a8ecd1d353bf60348c6300d20ddc031870f0f661f342ad8d629df71f4c3b54ef9851a0aea388c7710e213bde08e80629da705040b2406980d23b4c6994e5986ea045c72c4ed386ee3b4a777c31f02c93bb6352841d072e04e424d845f1d733bbc2474069873e0e6c0348eb9062a1f1c3e687eb0f661d1c387820503c63bb45fd8029010a022c7678c669ddb01a41cf8eed1d713b762dd86a10b5d3a2e073815e80d301a40a08377029e3a2c76e81191da6330276fcedf0ab53bd63e987249dbb0c540b287270f661d347734e8b80d205040a783151d163bd408c8edc9deb0e6c1bb8cc1178a156c014808b0f8e02143f581e31de7)) (q (ReplayFast.packedGroup 6 0x30a063c0c7073a053c14b86578232049c6634297818e053c0a0839d06ee0a5c2ad87c70f961fac3e987470ed6195a3ddc28d178d195e18a839d0736081410381e31e86067477c8bc6852f0c541ba8663198e0a5c078c0fd0e2a1fa438f8164818f0e7406381150232049c7668cc6818f0c541d2839d06ee03c421487bb018e156c3e387cb0fd61f4c3a3876b05760a2c089800f0cae36f2063c39d074a0e6c76c80f108521eec18a837706e6197433180c71b12301435280230932039c3a483e102d2065c0d387210e52360c3f587710b761f1c3c08f550ab20d6436d84b909ae14b23ddc31507360ddc6c386630ab61f1c3e587eb0fa61d1c3b5820505761ede0f1828b0c6b022422ac00f0225031e1cd8ed9073a198c602865d1b12195406340f1862a0e741bb837501e2156c3e587d30ed61e9415d843d052d0d461468cd0852f0a3466340f1873a0e6c76c86631da63012063c39d03fa0e6c3dd85bb1e16360a05fc15f00d20e8c1ce8377017e36046398e8d1b1902fe034839d062a07f41cd8f1f00d20e740af8455062a0ddc1ba80c70282053c09f80f10cc6156c3e287c70f961f343f487eb0fa61ecc38a87210ed61e943878f07017d03c66388e99198d031e034839d074a057c1a88455062a0e8c0fe839b1dc607e40ee892d018e0ccc34789e90cba198c6c440c78d761a94063890d0dba245a063c13f01e210a404f8ea90932044c11d82970bce18d41fc80c704aa0cbc4ad89eb05f2184c34c81490ffe1c763db871c925b07f41ce83a506a20e6c0ee8455122a04fc2148e971de51156091812718e10d461bb8d871d1a31e20afc15f125a128c034815f08aa0e7418a83511d6a045408c8f0119993ad61ce8eb51e82302a75ac02301ce05a439287d30e0224de0ce8044926b100c497435180d2057c22a8351022a0e5c0fe859583b201ca1a8c06902be115449681fd06660c5420e8397074a0e741cd8f2f1d6a120409c8937125e0e341a8859512693ad618a841d03fa0ccc1cb8ea9027224dc1c68eb50b32153c24c808900620fe42ed83c10d161192496c06902be11541d1839d06ee126c18a892d022a046466484231c3a027c04581110d26301c145814101ce059c39089478fd61cdc0e5492d873a0e8c24d831517020e946c781fd1dfe251c79b841f088e110c1fa8937125a24bc36b83ff1271251e24d86dd0db60bfc1978255050205541fd8133128e226420189589e6f126c5c08b7d073604e479486d3126d3ca61cb8f369dff0e8c1ce839b1db2301c769c19d0e9111561ce81fd07360c5422a8f2918ed11561ce83a51da6126c18a841d03fa0e6c1bb84550282053c77f865d0ab61f1c3e687eb0f661c843878ecf1e2e279e08c8c3288ab0ccc7718455022a048c08c8ed51865115679781dd13ce24342cc845507193cbe6ce85cd0cba24dc22b8a4a9da70e8c1ce81fd073631cc09183151da63d32795c1411dc5057e034815f1ea20e5c0fe833307460e741cd83771e5e36446c6865d062e156c3e287c70f961fa43f587d30e2a1d1c3b58f5302823d5c08a81191e563324211809f08be01cc08886071cd53d5e1d183a5073a363c1cd837505760afc1208f570846332407d80950272030c224893a9eaf0a2c5c08b7d072e0a3466481331276044422f838d014e181c75d4f2f883a3d441cb81fd06663cbc7ab811507b6117a7abc315072e07f41cd8f550b9a04e449d845f071a181c2a7868a9eab21bc7a7cf4f13cd3cbe1cb86551e5d3d467a883a3073a0ddc6c88d8d0cba3a0c7a64f51873a07f41cd841d062a3bcc78fcc771d9e1c3c3d9874d040a078c7718141029e3a646664ef3862a0e741bb8ef30282053c77f865d0ab61f2c3e687d30f661dac3878ecf18663c4e08c8ef89dff31ec74c8cd09de70c540fe83a5073a0e6c1bb8ee3092a078c77f865d0ab61f1c3f58ef29dff0ccc78f8d9c9d3b0dbc73a415f80d20e941d1839d0736057c5c68d8d1b323b6c0a0814f02a2333474c8eed18ed3a6608c83751d39057e0348f131d320ddc2ad87c70fd61d1c39083a3073a3d445be8eff0cda057c08a81191992108c04f81110d260c1414b415f862a0e6c7a98141040a057c0f18f4301ce301a7a9c3151db23b9c6034f5186ee156c3e387eb0e8e0e941ce839b083a3d443528edb091e054430f8eec9ea30c541cd8205040e078c7a1819d18193d3e03389369d330ddc789855b0f9a1ecc38780691d323d361d1839d1d9e31ca74cc06906ee3c4c2ad87cd0f661c3c7a687c50fd21c541ce839b06ea3b6c0a0814f1d9e30cc08c8e98817f0dd47678c33023203ec15f815f012a090406f80be9e9b0e941ce8ecf18f13c4e78986551dff0e5c09c8efe9e9712e42ac4f2b822a0464231842319913c4e034838f0caa0e8c1ce81fd07363c4c7958c729e2710747894ed38e1e1c243d987eb0e9a1c8410281e31da63b8a3ddc6a50f753d263e987009e8f069c7a2c0e7008d3ade08b8597828e0a6e073816080d30a6c6998d2b073e34bc0348d2d0b2e2cf41c98eb69e7f0efc79dc4391e63276c3c84eb79d6e3cb61bb83750f8e1e842ac843909723c761e6834c967b045408d8cab13cb053c76649cb8f8e1fac3c847bb8dca1b7c141832f02a607e424a838b0b5d165e14d8d2b00d2165a32bc1e30409165e6298d2d09c7049476240698536) (ReplayFast.packedGroup 6 0xce41ab435586720d523eec23b1e191f4e3d98ea48f830ec446647b3873a3c823c2c3ab1d011dd61d78eda81371dd404d47658eea1d923b8c7e50f091bce3b886f28edf1dc43b7473f8ee21cfa399c7710e651d763f5875c801b1fac006472d8fd61cb2078c7f101e11eae3f887ee8e831fe43a0476d8f661db23cec7d310091e6e3e9879c8f171f843e047898fc21e6a3bdc7e10ef51c4e3f487128dd71fa437547878fd21eaa2e9c7df0ba51e163ee85d286ff1e241bf47838f0e0dfa3aec78506fd1d663c5837e8e271e0c1bf424d8eba0932376c7590499026e389809a801b1bb400646f38de60032377c6ef00191bae375800c9cbf186472f47518c3a1d42736c3c71cd938ee30e8e3a9c17186c70549b38c3226ca706c6191c191d6e30c875a9c1f187470741c18c3a0702358c61b0d610a7e11d829e853b08ec14e46b98c361ae2359c61b0d6518c630c86308c5b1864316462b8c3218aa35bc61b0d6d13e630e84f889eb187427a4db58c3a36d227bc61d09ed13ee30e84fa82db08f40b64db38c3e36ca1fac61f07e90ff630f83fc87ef187c1fb43fb8c3e0fea753c3b31d99178e2f18ea69c23149470847b18fa61ec2384c7090df93d361d5838c9d6b108475a4f4987ca0dfc1aa87850fd61de279bc381070e117a797c1ef04d51f563d987d49e5b132426885f09e530dc41a44f278d2e1642791c3b303ea16b2016c02b00591c263f5870900c13c7e1b88e74805b00b41354f0f8caa3c1e25c855e9e03006c02f4eff8fd61c240314ef9802e3bba382c7710e093bce3118a529ddf399c02f4eed8c863bae302868a9dcf0dd4771c66308793a8e0118ea29da7008c34f4ddb849a174c6ed87589d9b00cc0fb80849d7b052c1354eb5883e17c2752cf2307460e946c74e999d0e157274bc1b704d5279e09189e68e3737d438d475f849a1dd43af4e3f8dca3c3c37347178fd61c5a6dfc0470e4b3d2439247a19c7e1e82466c429029e2332617ccaf185e046c62b4caf822e049465749eb834e011a4adc6fd128f1fac38447298e52017a496c23b1b7d23360868803801e020a3ffc64b0d691f6e331855a8f9b018470282068f8f005c75247a59c0a08123b5c02900a91d3635381f90b5d1cde01186c4853308ec18282988e6b0bec77447298e121fac362c6fd0d3f039c01f45f5824604640938c348b2b0ddc1ba86630be90fe62f2854f09f216ca063c241018102fe18a820481333a346024069878217c2022c09900d20e7405f83a51a8234fc1d18d3b168e0e6c1bb80450b2a34e406386550ab61f1c3f587210e8e200c1fc814102a23874776808b1a862fa418f80e702cd0fe632a8397083a35045a38edb1a860c7c10281e301121b140188695071a12642a783f90bb61a2a2cac1150236279465640c7822a0e741d18d3b083a0e5c34f4045813201a41ce80bf1a7e0e8c69d839b06ee031c0a981510b2a1ca4022855b0f8a1f1c3f487eb0e6a1d1c773876a808b1ca41ce8d3903fa1d341ce8d3f0cb6350c1d28d410046011401d81fd0b761cdc0ec88548e530e7469c8d3f06ee0dd439485f48ed72fa477e8f428e530e7469c8d3f03fa1ca43a6cbe90e93022c39ec1d91c351c562dd87148e5319541d2839d1a820e8c69d831f1a860c445a38b4300461cf439480459a7a039c02247298d4a16ec6e186e109d618a41354045834e1ca4022473d81ce1cf22cac09903fa12ee1cb81390b29031e04c8069073a02fc69f80c7097634e239ec1e3033a080c78280448e2b18a437044bb86ee0dd425d85f59dd6156a25dc39d07363b645f483a51a82196c6a185f50976021c04480310e6e16ec69e81a7040e1c543a3473797d23d546dc80e71132019c45e44bb86ee078c25d82048beb0e741cd8ed917d2008c2fa81ff07263cb43f586fd01ce0112394c6fd0e2b0e4c3f58f2c8beb0e741cd8ed917d20ddc0ce820309771d1c1acc7eb0e6e071a0afc71b0f661cf40e540c7873a0e6c76c8be9074a350469f83a31a762d1c5a18377083a3b6c6a1831f01ce05a439087eb0f8e156c32a8f28813301a41ce80bf074634ec62a8099022a045c0928cad1e0234e204cc069073a02fc62a8d3f074a35045a083a31a762d140fe837706ea018c38787070f661fa43e687150ab615642fa80c70282053c65680fb01fa026431e815f1a7204fc32d8d430d4a077448e89170d3216ec3fd8d3d0fe212ec078415f86ee018c38787b30f9a156c32a87090fd61c847938eef1a8503c63ed85d2818f0ddc39e81fd07363bf477140bf80d20e8c1ce837706ea057c05f80c71b0236343318127062a156c3e587d30ed61e9415f82bb087e09041e6828d052e3322063c069073a031c0af80bf06b2053c6668141062a3614093828d06ea03c21acc39d062a361409381fd07363b6460587ff08520d64199868f1b36197c393cebd12750d660118315073a0e946cc839b06e61a9424c83e101ce05a43a487270e52069c3d987711b261d343c085bb040a0d640f184d71b851ffe1ce8ccd051a0c5409383770ffe0aec3b587d30e76072a3ffc39d199a0a3418a81270cbe366c1ce83a51b321a941cd8ed918162e2c3ff8087011200c449681a71b2616ec2d78f4f0a9e36e414e80e7119924b61bb8207128e1d1a3ffc37703c608143a38def0391031e05f815f018e01a214bc12b013e))) (q (q (ReplayFast.packedGroup 6 0x406c41a83ad06d631548418d39003640fc02f870d1bfe04fc81a81e1121d420e80d883521030dac73a483598aa406c41a8115022e04946568d39013e4172831c029011e3cbc3f79082a0bb0f6c7a880bd018618340768e32923b103c389483598aa20d481f8ce5123a006c02f870d1dea027c82e8d390e1e37d43838d2b0672075c6f38d41210234fc0229062a10334ac1c88547071a37b42158d3b093e2d161fa8b4187ca27e248eccad1a5620d48448d39082e04fc62a801b207e339402f870d1bfe1c3c6fa870706722d045a281d71bce35048408469087210f448a83cf07a2129435d86a5123a18dc34c87fb0f5603c433285430aa60114389508998aa40fc672901b1cea3d441b784b9200a34f241ac3b31a820ec469d839b1a560ce462a88351a7210448444835876234ec1c38d2b211632b40978e1f029601ec1fd83e51069422e1d98d41076234ec1cd833918aa106c844c01b0a82373a843c14b029a1fbc842c26b210703b43b55081893e34ac69d83e5195a04fc0a3894511e641fe06c83faa07f315400d901b0052023c04280651ba240fa74bc1af1d2d41f630284d4a0f7052c1fb5079883641de1d38712a0eb045c20d814720e711c43d687af0e2e1dec07d9071800e0d52797c0831e5e0212837c089085a41b61818830a0d707dc0fc826aa0d30f547ff506788020582832c15102a609aa797c3091e5d418e814853b0e26103c2088113029e34ea830c3c71da1417e1e68fa8a0bb108c1ed812f013e387c05e80df20a1416e097809f0221406e62a8be9002e039c80d8d39024a017c387870b0e1a37d47318ef51da605846958141075a00d43f58089207e024a82cd0531da53df6769802307460f947be50118186052c808501ba03639d282bc38d022241563278830a0a305040b0501ba0a2315482a8115203541565f48c5501ce41441b48d3d034a011c829c6fd128e3d4a828cc5517d2005c6958ed30dfa251c7a98115022e32b4211809f1c3e0f6c0a5904f817a413680880c2a0970fbc1e5504981420fb41e55047812a030c822c24102f11d9614787650ba5410e1288154a083051c20d80faa07f078c0fa8d41207b15040e3503b806200cc1354f57874a3d5a75ec14d1d7940e604f90191c3d40de7ff838ca06b00bc5a18b4707220d241a384d3079a3ea421c8d3b081e0ea41b083ed20673ffc7f55031900a1262817c31104ea065c69c8d3f16822d140f1817d03fe1d5c6728773045e0c842e3865b0d1e40b62528886a05716bc28785b2a0530a2c813c53b03963744031502589321244811c6a50949256e4ad8ed29b8304bc6e05021807209aa80fc5350ab10f761ca868107ba119280ec5471bd9406e08b8cad0846027c80a8e1ea033119408883050fb9405e0d28de8a02b0dac1ed9013817a030c066901184f603ba807c4b91f211fe61d587f8a01b151c7a64fe38c063f8a805c391099e0d22804c3e52001401e13f81baa00b067c6e4500389ae142213cc2791c6540061d284db06a53ffe2a58ffd8a9217c27fdc0bb0c1e02f27fcc311040d3fde32a84369feb0f941aa4ff38c46299a7f8ceb50be2152c1c64fef899e3d427f6c75d0f593fae1c8838c9fd315043ae4fe78bd60fda7f2ce3b0b593b762a383ab0b6a3b727f1c27d0c5d3f8605083ca9fbf06747ea8ea29fbb0e4426584d306863ad4232856707193f6e21585f09fb30e542bb86811d6a0e327ebc3030fb93f564ad8eb29fa705047e8c3b31db13f3e1a48347071a132c26983c3084e17c27e6c3e513513f2e6f78de69f930e547e3c67b0aed3f1600d80651ba2379a7e1c6eb1f753f060e98e1a9f7f39f41014fbd8caa15da7ddc70700c93ee637486e70c821ae2326c3070c9a1ae2727c4cd1c9d3ede25584f69f6b0e041c4857a9f67078c1014fb18972133c0ba81a51a793ebe1e083f69f5b151c2dc857a9f57151c2da857a9f53104421c4fa78e22017a7d2c4710efb1ec43be4fa38722134c2bf860706993e86303868c9f3f1ddc37d4f9d8722170c267857a9f3707647374f9986d600bc02b4f978d4a123a14cc65105313e561358f9381a6035c00a4f918caa15727c7c72d02e93e3632d855e9f1713a41af4ded875e37b27c4c60b09a93e1e32d855a9f0b0d1c02b8f839c560d827c0c4b902e93dfe05e860d04f638ca7bec6fb0eee0d52379c78d0e7e1bcc0e3801d03c602027bccf79038d3dee01680549ef31cfc3c64f77872601ba7bac11f00c51ee607887b89ee71c1c0314f71838e3dbe1d6803503c602227b6c41701f93dae1eb85f09ed3156c7b3c37d08793d962ff8511095613527b1c36f06953d86017836b00b13d666e684171eb203ea307c60f1c653d7e2078f5d879a10e27adcdcd082e03fc7acc00b0e253d5e26d83569eab0a2c0e54f53802e017a7a8c38f07b60d327a7c4e1045d3c8629d87129e1b0da473a4edd89d216b276dc1f5010d3b361d58360941b17445064ea583c63a0629d81c69bf70eb401a8088941b188c5064dc1813e02f259ec01b00c1233624a88058c9a0c1c41847f989d20d8a3f8c0350f091fbe0d581b104d51fae1d6803501051fa61c38dfa8fcb00a46e043f98bbe0fe23f0c12716791f7e1ce83b88e9b0ecc3a646258a9e3b72253c615094d184630886248d3b184c34e46998c261a6234dc6130d350d4e19c835286af) (ReplayFast.packedGroup 6 0x1a7a87fce6721f93ec604b837121f2314c7d88f51069a34b41e6812521fa1c4473d4fb18972133c7d88d32a1fb005c87dc12500bd43e61ce83b70f26006487bce631da543d676990f382ee0eda878c073069a116c2c050ef88460442876c08d1c393e5e1d78f96a1d70edc874c791128e2cf27aacdef0a761d742078f550221439e4ed90e117e2133c7a8834d17d60f34872c11f21c7105c21c50e19bde251c29d875d00c603d40e5437f86fe37fc21b452d8c3214b27fec5810af6190c7fe4fab899e3eaa86fc1e3010d43763c883b6a1b7152c2a483d907a617c286cce710ab1435e7bb8e1b1c3a04ac0e98beb17862fc429d83b7082e1c4c3c750d58a7613042ac81750e671ccc3e750d38f1e0ed2868c019202e433e3ef81778e0a1e62063c72d001a05dc04a80c6a19b19ec22e50cb8fba044a864c77b0f253f962a385b903ea0ecc7538fe50af5431e732805ea18b3cc422044918762124285fc53b20df15644e587dea0ab14ec73085589f7b3f8475d4fb197ce14ec00b8f838ab238566e580609a83005c69ec7df1a7739940304d39882e1d72695c4af095600541b28363075239b25f4c49b08c52d0e276826a906b0ea41b1409796862fa441a8097022a33960458f76968720d41c98b42995b151c2d74b4788ca190c2a84b439a56025c08a83ad01ce00d45a18d39023632b44f2849f168e0da41a38f8311a92d1e01d8097022a38546958035075a2d0c69c811b195a2d1c0a089e5093e039c69e81a5008e1bf43808def1dea059c672831f1a8620d404b81151cde379c6a081bd03b216dc4dd4b47813e387c837810a968734ac0738835012e045470a83ad006a33945a18b471cea3d447768369097234f40d280470e0639f437882030a12078c26b808906ce39b480a4d2b812e04546958fb11a72046c65689e5217a34ea03dc38700f6387a7d8cd2b106a2d0c5a380191efa42fa792c60d1c65385641a8097022a23ee0468f76812f20d45a18b47012e23ec5f4808b00de01b41c083991db23d0c84f81d920c60824066876a9a7f001c34f48fb906a025c7bb808d19ca067469f83ad01ce00d401d8f251a7a0da41b088fb1c2a224a792c1a7008e1c0c3808e7d1dea080c79281609a7f20d404b8f77011a33941c9803b16862d1c6958023218a34fc82a8019033a010437e8f7d0e5a37bc4ed8d3b1f62379c1d88eed069a430c6a08d39079a16d42a38fbd0875431641a80971eee0234737855303b1430e1b88dbaa0ab20d404b8f770726103c8618cad013e387c088807b20a9430e41a839316862d1c20b841b1a7242fe69d83b11dd93e167f68470812f42fc04b88350726430c5f4808b1f09430e41a812b195a025c69d8147027234e4849c41701ce058439087230e2e398c07d80032125430606f80c0a17f025c69d8d2b074620d40958cad028e04e469c841720e70f9483950bd80323df285dc3e508e142e625c8dba812f2d1c5a18097106a42741d88ed902a2418c6728f43011600a41c990b904d603b402b805506de09fc1438d3d217634fc0fd85471fd6109c21290af08fa122c1a683df015e17c400a84b30b5216dc6a1831f0c46290285dcb47106a025c84e8b4307623b640a8808b20c6154c39e50b98052062c0c28dc50ed50bc61788742a16b0e947f4502f9e5e3f3e0a8808286b303dc0b0409797d2039c04b8d3f06b23f3c00c8835027234e40958cad082e019c0e987eb19ca05040ce81610e421c8c38b8e6301f6001c01e4fcf97d2025c69f835901ce20d41c983b116862d1c70d808d19ca067481783df07ae02d47ff88a51f9e0da40de502f869a12e485a4359812e34fc6958be9106a04e469c8393025632b420b80191da61bf439689db1f623c7421c409797d220d404b808d00ce33948178358a16f12ac2f850b5803242ce0238f8f9f1e1bf2817c0e7106a04e469c812b195a105c81783cd016a10e445a87a306d2398c69e90b1834a011a817c53b106a0e4c1a3834d06d212e469e8dd7834a375c02343598aa620d409c8d39025632b420b8d2b008a0ce4073853b06fe1e0c3ac8ef51cc637d4781804703fe071a04bcbe901ce0ec404b8035010a078c3f581410a760d643908160812f154c1d8853b1a560ce441a81391a722fa4073812b195a105c04b83cd08721e7c3d48713198a0e9402281611a8233940a08eda812f2fa46958023067220d41c9812b195a04e41a3834d06e212e400c869f0dfa1c043968def001a3bd40ba81c70396025c78182f1205d42be21384252035428e29d90a28fcf1d7c3f350ad831605b2855c77b0f053dfe04f8f7f052d42a629d875ca14f12ac0c6816ca0170dbc80550a58d4a16a2776ce7507b63d4420e813908be11947ee838d09363bb2851c71321431f142ac509f9db20c247a1509d8762054c76c509b87563cca3f2c3ad005e0d8c3f28360a1330e5c099806ea12f196c220461184e6184284ac26503f541561c6814d20a9424e003803ea1230c140884f8580520dac1d68f84a11f0ec40a78ed8a11b02440e9807093432684190508b885a10ac80d4dd79bae156281ac393011a053c2148083010e0e3400781f120aa044a80dc4cb09a617c276dc08d1db531561458110906b315480d8835206a04948408d38a06b20d41d6901b00520dac1b190352113027c841c015207f0634259816ca06b)) (q (ReplayFast.packedGroup 6 0xeb4806838d1ab60e847a885690ace119408a83bd0f22251c7a9910718c148be1b583468533042414c522d813e044a915c3c107e948a62089076a44f00a4047913aa44b05d47fac4b91ea116c61668fd68b5716c41c485aa9c67027c0854c2f87463fd23f9c39109a91d4e2fa8c2e8ccf199c3a987f28bf317e412146098c1238ca911c6d105063792910c5fd0c551d4e3a98242a43f0b8c90ec303053d486e18185aea43317fc47852158c7e1a72301c6032429485e17f8330a42b09f431852138b7618c2908c27d0c0638ca907c2db08c948362e2867d0af9482e343857c81af0c2402b805901ae03b40c2826a9c0b38140315209882e0a348e7871b2261481e142826aa327464c0315205863e0eec7568204a40704cc0395201802e47fe03089470f224462342c6850be147f601a8014a3f704ac03751f986220b828fbc417051a437a8fac14d013e415a8f9c315024e3c0a898c541226147c614281b88cdb19b42f851ef8f2647b67318f448deb00647694177804605dc3ef45fb812644a2189c019033a0efc3c887970f261cb473e8e63040e46e4020831b0626007c010817102ea1bb42fd86f4a3d7067c8f351e982da00528f3c2030e8e39f46f7879723cb071c1bb83b88faf15042c787d7038d164e01a87970b261f541be858ca3c707d40469128a3c30a342a08f5aa3bf0ed48eecf310879476e0e78137011a01b28ecc3e510f5475e0fa9128a27707d489d51d5a1d20efa8e9c011133e0d8a80bc019202d47461d291ac8faf1cfc3eb4f9f895613d20bbc177008137a6176874286f7008c6f48f9f1ead0de61bc800b06f6473c146815ea39f0a3409080fea39b049c78b51cb806a1fe28e4c12d13c9471e04e80eb018147167008062a3870ec40414593875a1e5c3c787d50f0e11d4237814107c202241b381e309ae164a86bc38321ad470633185351d0546fe16a868ea37b0ecc01a84ef06c546ee29d828d0eb237d489f51b9862a081a7d2c02307ca3e941aa51b7882e046c07d51b5824e104477151b38246019286fcdcd1c0603f40e2814121bd46c629d91af8776272c2ac44a786de0d220c0c181094d46b60118356a357067402051a9863e05a28d3c4cb09a63ad422e5059824a41628d2c0d907ed468e2878e0ea34310f48cfcfa70f51453e8a78064a30b039c8c2519d81ce208a72bce5700bd3ae61458eb8a3370c9c11451998cfa15e2866c41d093643328cbc7eb090221da810c1250d33453c03142f185e2072a31bc6370d3100de01b9020a32b0e4c1a351939cca1f7a8c8c14f0225249e1468926a31f004c060518d940610144fa518b806a0eb41b04f8b87563e2a8c4c2810661461e130825101dd461602391839cc61e4c1df403fa1e600fa8c0ce03038945fe0a08dbca2fb0884199517b871e0d3237fc6ff0e1545e609d80c4939b0e5c09e8072906b3b4441a83f6815702ac00a42a5939a0a9448482a312190a964e682a50552273a8bbc4e9006a275e1fb8366939b242c4e682af13ad456e8ad8c4293bb45dc4f489d5054627728bbd17713ae0aac4e75177854e0ac44e640cb819e032c00a5175847208fc06151738cfe11828b8c5b7224945be0cf8202a2db131c75a516b81aa00528b4c38b070e16ec8b3c4e50b5945962778366a2c70e2c1c3861d0c3616ca529c0d300291eae31b91270cce1eac3fd48d5949e23542018a528feb0e7c1de46f787160e0c2db85768c2317cc30846698bf20ad412186690dee1fd23b0c7610fd945861c5838722bf187430d85a894bb00dc1b148d991b2296652c8a670802297252cc405080629628aec5131c7500b6016805aa2b70f9462451598a6a0e8438951578a6a3a3274fc6a51d3d45560a083e108ed454e3ca83baa2a3047c20b80faa29f380421c514d873e4374233c411073e1d72230c4610706119a8a5c30903f545266f78e80a28f045c03140d781ae033402b4e839d0601923f2c36b0fc945161d88ed88edf1dbc3d4514387460f9483a514181da091405d513f8a76072a89ec02306a944ee1d98084a2733cc41dd508d873242322c0c3b31e8515e62bc83850b0144de2ce9135832213da292c525037544ce00a8e85031609aa321c6430c8a0e3234dc28901dd0bde17b869aa26307a40e4512f88221d62896c36d005e1fe2895c38f0719388e7088e2306953e0e00d84c11f0544a601a83ad0109449e31b869aa24b151c2be51238c821ad2890c4110879447e20e83af071944762dc83b30b59446e1dc83770ab144661d083b89b871a946e15115a22a3d5a88bc5090de21dfa88ad0c90fbd444e0928eeea2230c3435c510f8a6619542be459f8b3e123c18686b2830306040e35091a122387a886c41d0921435e1c5857a9eab0e2c22f4725812e0dc43928be717aa0ce41ce8f5521ae2eba885c0310649435e1ce8339011a435a873c49b1f2d3d561db8791128e439c5e18f5517d644260928f009eab027c7a8812f099e3d545f85107827201ca878c11508793ec61ef8f6a9ddb170c0e984cf21e11c967d88097220e338c00c8725076e1e443c98e630d3e00240468f771c36387409581d31a5a32ac69987e1882e42a2392c0e716762cfc1cd839f074234bc69a8eed1db607d40468d2d028202143f0801d02c21c9434f5107a1f2025a882c3b70f26398c00c869ea20704ac70f5101a1e6) (q (ReplayFast.packedGroup 6 0x16ec252533d82ba240a492c28d023224928bfc01d22fd2fa620e8be8a6770a2c15d5339985244643c88fcb18514cde2748366a66b0b6c06153338cc64cc629a855aa65f126c22e4f698cc6049c7b4532d8d56194a995c39702721192994cf6f02c94c9e2008352a64b0c5478c53238902128a990c1e323cd4c7e88c90f70f254c760b0931b812a430298cc6910dc14c5e2088d429fdb106c7f68470a62b105c8ac53139d4a160284ac26121294c463fa83e50f1e1e1c238530f873a0e7c67b530d847e08e4060530b827a0762984c3b91d5a080a036c13700d94c1e38b91b6a60b03ac04e80bca6073254980d11925ff3f2c3c852fd81da09148bc52fb8fea1e3c3c38d42a5f307940f386eca5ef04b408852f589723752979c3e508e1041e066826a81bb03ac04e80dc81a7034c0834f17828e3c5a978c13b08bd4bbe1d0911909ae4bb63cb87d525814bae82a87909687105c8dd436d86da39dc5a18362880f0f3420352e9860607ea973c49f14a14b062a092c09edf05047b752e590fe013c4714f1782323c5a971c15303f237ea955c3ad25554b867388dd490070ec40a7880302254b7e7368014a5bb105c96e520f8a7605d4399855ca0330a5c09583970846441c9079018a59b4b342af52dd823610e2099c00f072e04cc349807500dd480e1cb9202a5b707e40a98dbca5b3105c1db91590f1d4b5e1db8f590f1d028e0518112a5ab0e5c09992d388461192968c13103b14b3e08c828d22621c6c9484471828e106c23852cda592081a965d1b50cc63a22964ce610e8d4b1e18a828d040a46043a252c5813e04ac05e52c38266108c0874f8588223e12916c4292459452e3f5914b22514b060f4858e820f0c140838154a57f04ac71952bd863e081a95dc127236a1e8478b524b8246059288ec547223947d621191f4a0b7108c82d422d83e2021c17f822c995f00a492545f580ba17d465752b9a45a04fa7e7c0311f9d4ade20b811f08794ad681e8d86a567053c22ac4551b794ac61c1838b0af94abe0198f2ea55b07c404352ab8c3a187c01a83669797105c2088bca9b470e841cf8da2a5530e841ce8c00a54f0e741cf8bfaa54b1a1c2bc41b5836a023c89481f103de1fac1d6802924ca1dac74280ed20c649b4529c61d06cd06d60d881b5011e44a40f881ef0fd60eb491380291d0a49b41b3861d133e294a951c1d124153fc61ca8ff0a54304947d4529f872a15dc1c5845c87130e041c4529d874a44f294dc5c5076207d42a38f10a533106c3895297980e303483bc4110a8241da94ac0231ead4a4e20b8411199140be1d88029011e40ba948c41b028e03f2947c3bd08794a3611c823b05cd4a2e11f823b02214a26041814b1e5d4a1e1d8814f010608340445285885a3f6a941c7930fe94a060a78ed4a4ff0e0c1c5857ea4fb0ddc0e5527b8f221fd293cc06124ef0e7c73351f59daa04bc8fa52758e7e1e62939c3b1011149c69368366a4df1a5c53b526d8c3e0364135526b8cfa448a296c61d0a5949a60f181c4a23b13a488e5267845608b413f81be9e4f0e9c7934a538052294c3f7526581d61daa925c08f0109478609091e09a5717846954fc380363f0a83ac3a320e9405680a8e749f4b0e8c7d24f7f9efe4982897c39f225d40d61d89034a39f105c8e751b3802e46ca776c3991dd944760fa911c813708dc04d52158732492a17ac2f5242945961d591649db70ecc76d52638762054c1858088a20f0e5c883526187260d32736c61f1cd90e261c4857ca4bf15040e5520b872a482a92ed119012d496e18f8204a4b31a1c9275257882211c292ace5108e9392672485a8a4a712ac28a8db49dab04bc76a525186d60d2215bc2350466048c18a82b6a35b0e748d6524f884604d4232524b83aa01c28a2c13700dd350e1f283a308e12fd65fa8d429ccb0a243174de3876e352e73291089a6f0dbc6f14cb7801e02f2630c1251dfd2fd65fa91d518c12fd66a1924f06262fd465b839d06d634da65bd251196e38746a54cb7876e1e443cc8cc513b64944927924b196e0c4c5fa84310236105c21c83cd07260dbc1b5834d094a383444283ff080a21ec0b0882d01a205048a283faa4a30c4c0458bf4a49f0c4c5fa808b10ee3874252524d87520e32925c12b062633945fa52498e5e1ce2923c3b7248b42a43c85243872a117a222c445071948fe1f0840aa477069c8f6d1ed0e1540661cb8139013e108c80c910299e3023489d43bd86ea0eda189c3bd24760c4c0468cf09ab304ac4f24d57897246c21dec3bd1ab2025c91d8d571b7612e491f90bf1a6d48fe91d8d571b7612e41de8d590a7615643e28e032471355e1de8d59247e0da46ab90cf8032433a91fd23b1c360ef41c9803b247e0762920c019033a05da91fc1fd0e4948f6300862a9e670f4c2218f32a4772d446305239838e078c8945237867210441d18712a46b16b42d5830d0a9e121435a523386d21c92867c1a521a90ef686783bd0dea34da918c3910699433e1de8d37219e025a6adc6950b512d560118c2e96a710e41cf9138877b0ef41c8834d099e355c5a7c1a5230a025a1decb5118c20ef45a780b5094a039c416806711752d3e5a88c61072201cc0e98cf10627025c5a78b5306252d4679a8096877b3d441de839116aa2d4426984cb1ffe3ad41d6838c877b350c1e9841f0722) (ReplayFast.packedGroup 6 0x51c9eb847118b61eb43d787170ef630bc00391b718fe06ae1ed92fd1001068e0bd81a3011e00a469b822708d206d40149227093e07ac0d581c108d6027400a816d0bd60fd4a0d446b83d611a40da8029011e489c3f783fb03e211ac04041eb88d206d4014808f244e1dac932940503d611ae234849f02aa506c12f84fa844f05ec0d184db08d2023c0148d37036a489c1ed8f511f3e01fc0d888011e4a471c1fd887c80ff3d44014808f0ed649940768f2f100201fc0f5c08103de07c4842407f811e055417f807f14121d5411341a388d2023c0148d37074a0ce40da922703461fd43c8878f128e1ddc0f5875f036206ac400849f1372098404e801502da17ac2f283f50d7221ec444846b216926e6234808f07f64762400c029011e0f6c09d869d260a3cba3afc469011e00a40da876b24ca03b4a028f2f23b21a761ed906283d739a4031800102464f520d1c3a506724fe4665417b811e00a469b83a5067206d4913809f279600544cf93ef0ed649940768f2f27fe02040a0908702f65014a0e9421093e4fec6398c8715d22b9463e84db0a82298c4dc8a1522320fa40d181eb0f221e5c3af875d0faa200420a858d0d3a1aec31189b314e14feea0d83a506724fec63f54218052023c04f801527de1dac07692651e5e34dc913899f27960e94a0f941d2842136c24f8880a84343ac6c5541f811e00a49e581b527de1dac93280ed280a3cbca0e91d8a837136ca0d51d9893e4762a0ec38107b6418c9c95087811e421a9f7c1ab036200a4047809f1d7a4a24040838727de07c400a8e1f02da04b42f28830a8370f94531487d87ca21f27f3c99f02da3f9c1b35419895a15442eb84d4a82f025c9eb8ccaa82b188c53954138fca318aa08cccd0efb106c3be540fa5064022a06ce030f0e071ca05c58b08e939fe2a08e7e8efb0f946a1877d200150263bb9008a5071dec9415115874239a40009114a1b312e486c497f898225fa93ad2750769501e1f28a64a80b03441fd540383c640f2a00c3b51397272c80f406d839e01b29ffc1f122651e2e3c58792a7af0f940a38471083604643d687af0e2e1dec9eb80fa9f9f0ec47e74ad195a22b3c13553fd8bc205b29fdc54107ca3e129fcc54107ca3fb29fbc28311b14fd61d0839f1915282e08c8c5a941300a404781f101020bfc117497f941225fc2818a0aa7e715ac1c64e4b8bb6392a4ebc5ef0bc6275a842d26521094fc608b8125198d4f1e1b393c709ed4fbe1c3807f02254fb60668154a7d71a1c9ca4c5598aa497a9f4c48107ed4f9e0328dd19ba240f2342c6730d094f96158891a87ab0f5405080bca7c7049408b8bc8a7c303f41be81caa7bf045c0918cb4a7bb0c6415d42d985b203029edc123024a351a9ecc2c302254f5e0038c2e831f44cc0c7826aa7ab30bc6a653d3851a49f2222c3950ad611129e8c1d10af21a0c7fe53cf8cbe44828ccc1d123314e6e1c58464858b048c08b8bf1179e416c969828b059a0b149cd81c4a717197c22052a5822e1ca2164c2c901853ed62e18fb48ddb170c952402786aa009c376506382764e2a817d02f076209541289062a79b04b470f45318c3a186429853cb8762053c04153c9824604945f5422b89c208aa9e3c4b107194f166f2862f0c0211929e1c327045d4f06192822ea6fb08e49be53bf8bca0a7a9dec11502214c662e39318a777045c0b08e4100bd4ee638793b79bea3a929dac28d227d4c6619582288bbf17542ef861b26314ece217838ca76341dc0948fba962b19749984a5d89d23e2c52e85a91c920fdc2f386b496272c4c58a826aa75f196c99853ad805e0d929d5c5e70d114ea65618abf04d54e9e30d85aaa74b104421b53a38026030a9d0c37d086d4e7e32e888ca73b10445f647f98f22398499841f38b8e0eac27487f914ba07cc270539b83c608a23fcc5c70ff1470694281129b9f105c6e75181825247023fcc3ab09d21fe42988a5d007218a413581f383e61a9c2d5411d851a04748c08fbaa73300d41b05397824a4e0632d843ca63b4e040a3931ca72b108c09a8462a72704bc2119038a5a704bc96946ff81ce067437f8b3ca72304ec982538b87020e1c1d88f37271611929bcc141028e3b5465c4d3b9a764de2959c42925654e3e0978460a71b076c429538b8cfe128a8b9c13b22e54d0e04e9342a7130bec16287dca70f0e8c94c53859d7a37ea72bc1171cae4e029c1c42302254e0608b9040a6df0e849b7537fa1d21f7a9bec27704d5145e28b85caa6f743843c85379a2320ee49bbc39f1b5945868b08ea8a6eb00d41d6836326e744a40c8914aa6e30914062536f8a6a163a743ce870abd4db60a087eaa6d70f840a09256a6d30f843bd929ca6cf3b4424c5365a62a434e1d090d29fd33fa43c85245a48a1fd29b1c7f5219230ba9b0c9cb07694d7e0f485411ef14d7626d8508a6b7196c7184ec98cc63b229acc9cb0abd4d5e17e81faa5230a8425d474382861d0a78bc3c11b6602ea772c11925223b9478b53559bce3bc478c53538a6a0e9438953518a6a0e943ae474b9dea1d2a3b7c3010d6d0afe3b782bea69f104485451f7824247da9a6c64f05394d2e146925ea693051c20d8474a68f13cc1b3534582324a461469290a687027c0aa5341a6820efa709ce6d018602f413d8e12a6831e4c731819d1e894be607892f8a67f))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c26484d10d3a3ad45a3912a8f6f025c3db801712b51ede63b8097074a0ce47508c71024e198c3af8b4318e630cc1d8814f085248b43db88050e724da424c4ea18032025c1ed838f272630cc146925f21ee1ce23fcc6630ff20ed273fc53506721c1c73f92290762301a73fc53509b60e9419c870f0e0e1f543bb93532452163c7ab8417180e078c00e8bc71b9f053c0444d9f8d2a1b7a248c429029e124266ec6550881336e1ca93ea99b3190c2f84cd3a5062d5265ec41d265d084604482110105256e4ad91b2996344643c887970f1e1f543bb900107c20e9419c8541216a41dc2c6840f082e2edc34a8bab0762053c24c4caf8b8a129248ec91d0c6930de26783448ddb074426786ec8c6b0ec492f903d05160a340f18bc7029e18d25b8c417180e2f1c574c3b115cb053c3dbce810f6e44fa538c417051a1e3439f925e94c7150404b8c71074a0ce470190770e26478492f8c73081e30cc145814f142b4ae44f24a09874a0ce42a080650e1e1c1c6fa871324be103c20b828b103a2f1a1bdc37b18e926e6214814f021922260468fc09103053c916487d80320dea40ec09f25ed05e629a8e710e6237d42ae81790556497a400cbeb26962f223f7c41702364e021bdc1a506f51f4619c84110f7f42ac5aa47b5a30e46223aac0190ea91ebe26d81a50982445c8e8477d8cc611023b1c4ad0aa11d7e83b879f22411d563848ed288ef14d41d2858f22921f42047c763051d01fe03f808f244e1d545818b9325564dfc5b842278982407a047c755011e00a469b807f255611dc1d0822715ba2bcc26d875f15d60ec465781e30fad1d7e9558add011e00a469b940f15e51d5604780291a6e01fc2f085d504ce1d52113c477011e00a403f92ab0ebe006c0da8b6307624f2c657822716111d7e23b875f222a006c04780291a6e01fc5cf83b1195e078c73f475f836a11de04780291a6e01fc2f085d504ce11dc5708755a11a3ddc26a816d24c21bce057801488ef01fc014808f003611dc5c083b1279632bc1138b1088ef01fc9558b5d08d20e9419c808f005201fc2f0826704c6006c0b680150a8202549a1809f0de6106c588422783c6045c9f3407f80523a1403f8029011e489c113875508ee34dc3f28d7918da42346bd853b098215643e28e711c061e5c74081e3010a0ec43fa8d748eab1d54113807f011e489c3f281b5205e35d23aac22700fe11de04792270fca3592113c07f0052023c913834f1a6e40bc3e987550ebe089c6d581eb08ed089e913808f00fe40bc3aa875f069e1f4ca0f808f005234dc988922719be07ac113477b82563dda3afc34f0fa631e46c7806d1eee025c09593d7199d1d569bf902f00fe489c6c787552286333a3aad22700fe006c8178d8f0052023c04f93ef0ed64994076928927fe50740408d87028204942088d430e57019438887b488ef322c8468dac844f30f48468ce083d714ec26091ae836b006c93c407f80523a1403f417b874a1a5c1f2847680ff00a40479227036a40bc03f8e1d211a01b40bd87d31eee34dc08a812b03d6089c6b48d73197a34bc235c41706f246ea113c2271ada34cc66084fb0fe9089e3fa879113b6398480f84b924c20f347d48ea083d7357c6ae8d63012e06c629a92ca82f701fc846808f1c3a40bc0da8029093e0e4c7bb8d371c364514095817b0102050483f81b103d60e94113846b1b42353c88c84fba3c21e3a235c3a506720ed43c8878f1cc24c5480f84c11b3d089e66c8cdb043f446426089ca83d7023c0148393228a34dc1d2908d03d6106c10f940f27ae354a10fc3390fea4d4c3c741eb811e3ddc09580291a6e42340f5940f19b907ae0478e1b07261fd43c88e61203e12e493087c30ed6087ca0341b1874a0ce404b81b11b1a33245a18d8083630e94a0b9409282213042a090a083473ddc02b80b5232905ee04781ef03e20824842407f82f640bc0da922700fe319c00d87d31cd2357a03fc17b036a023c1d381a3282606c4618814700fe319408d87f50f1e15047ac407f811e05ec0d194130fea1e5c378878f02f606d40d18f51097206c4618841b028e023c0148d3718d20e9c817807f0a82065ca0685088363023c0bd81a3036a504c0148d37074e40bc913809f002a267c9f7876b24ca15040768f2f27fe50740408c65093e050420887f50f221e3c3ae8787102e502c40e41a383460e9c87541a382f6068c1d381b51972051c0bd801b036a32e408b8541044e35747ac8fba8357045c93b805e834740bc0da8029011e489c04f8d37002a267c9f7876b24ca037c0768f2f27fe0e1ca0e8081093e05040d183a711020edc42c87990b16331444481610c9a4ef20d1c3a71aba006c2a08125082201943839077281a20720bdc17b067240bc0d181ab18e630dc0d88c7d082e446485a87908363068c81781ab074a05ec04780291a6e07ac26d8f51097240bc61b807f032e06c428488010f7e31646f7934a835740bc1d2817b011e00a469b81a303d611ac88c87910f1e251c3bb8f570002017c08b81250246334c0d58cb088d740bc0bd81a31992045c0d1902f003605ec66483a5067215041138dcf1b01089e8178f5100fe12e40cb81b102ea200439580971c064d2a0f5cc871b1633640e0c01b022e3bba0d1c17b03460e940e0940f1866051c3be41c1811e00a469b8c3907ca) (ReplayFast.packedGroup 6 0xeb4955836906fe4e641b18c0507c2139c2768a1119622f1a04cc3ad255614d403f80971196375c6048099155a0f6c7a8838f083a412425c912b0ab212b43e58a710f3a303c18c865d0c461b1a6ebc07f06d2336473a8bc7180a198c95b87a90e223bda465c1230a6a01fc60388bd180a0f6c7a884b902f22f1c7ab90a0917b048c29a91b50f3e1ea49148711000a01920d8c535117a06c463a80e70982375a405c3db1ea20e3c09d841d209244ac23284ad0d091e0e04f812d002a267c1b383e11c260f34715840910161e243c14457806a0eb41ed8f510276384c1b3899f119506c60d888bd15be00d41d692ab0b060da41bf836318e2139c2768b71239230cc20b811b0a6a315401a816d08ae025400a4c558f8a1e7c2ac8439141312e41e6834a88af37347018a09236d06c645e8583012e3a2422b8c71024e198c0d88c7318aa00d40a79287245a37ec43e81f10fba283a22bc09715be0eb4955807f07b63d441c7817913ce115c7b8841d209244ac2568a709ee3025c03f83db02f2279c6198c7501ce31cc0a38a87834a25666df829a88af31d42a98c7b0b92383432e8623150e29cc22b89589eaf373483c800b20813a2645e83691cea31c4093866319b231566198417087a1e9c3cf8df527a64782508c1471fda11c400593070f590a4e04f829325ed1df6093877c917b14d400b8a1118aa3d5c9f8805f0e1a3bd47b880971d1212941958fb5002e4fc402f870d1dea00d4073816102821fac6fd81ef03e208347418655122e22f46e280b302da4efc1704e89802e28449f8805f0e1a3bd47448fb58d3a21f27b8c01727e24604663828d204d3d5e0a789e5245a04548144e89a7e2220c00b805f0e1a3bd407381611402050473fc20d1bf538560a08ea51bf5336601a83ad06d20d8c27384ed1963027c8f44c55802e28445b8801700c2005c29a8f830e16398c3838d831b1648a4004869e96e300d41d6836927320d8c73684ed09ce47a2538c41d0936117433b8cd8942338542e94a0982823dc24add2290e0d247633f80968d531ba437286290d5209aa43ec87d0fd5232e7db8e0f002a097c9a18dfa9193002423348a1800a4c5210cc035075a1dfc0b0880102821fac6fd8211043222b243ec2191bf5200626b8503247e0d9a3dbc7eb1bf6086410a88a102b2234a3bfd1190f2e1e6466287d502c23dbc9b7475f896213da377c16124ae1e1c38f469d82820a6a31ac4b90e4a36ea1bfcf2f0d390b161ed8179813e3b5409790111b81010e1d2833900fe010c0bc808d1c3a01b47e0877b06fe0b1431a83a506721fe41da8bc3262a1e3a31ac3a524ea20021bfcc05012e302c5a18bc6858b02347e0807f0a82387460a806d17e20b145388bce858b02347e0807f0a82387460a8d59013e04ac60e806f225e0e0c6fa8c5482f3010c03f8179058a0dfc43e83a5222a378c60945d39ea212e480f437f80fe2ee426d87b719622ed2162c3a521d60b121bdd0e922310b161d282c5067201fc5498a8f176a0dec5dd8391099e170c797834d175e0f341eb83df0a82049c7ff85770caa1d7c1bf8bb709bf103c220c3b11fd50dee03f83a5058a2ed41da879106f61fe45d7437b80fe0dea162c07f1cea0f6c7a8838f0a3e12e4267852708820edc3c889471cc237bc031901f05891106a008bba882b04ec232417980860d3c03f8bb302f230243db8c05024a105460583911e5201fc5d9801b180a11045048096888301fc5d98c05003601943878df50e0e0ce45568aaf0b064a5c8578634882b01fc73f910882f301fc0218bb3155a2abc1d2833902f23014092801b082a302c79780970a8201949d8870f0e0e301c6fa891c882b006c03f83390a6a019438787071bea4d4c91b840f16e105e603f80431ea2133c6058bb3003612e41c783db155a2abc2c1869d2726025c4f3806302f21c3a1bdc541067242d42338417176e47245d543579cce018a064c4cd22d9026e29a906e80870dec0468fc100da256c04b877b1c3a0e9419c8043199a36142a08a708087025c7bb81150ef6010c331801900460e9419c8b4316162c3c4648441087a0f341e783d1082a498425c81790efe1bbc94e83570192026c26f85d2919314d474440438a6a006404b877b0726387401183a50672331c8dd841b051a039c2078d8124be0ec439c8e03071a398c3e2934d00863d2c7bb839324c21f0c05c88cb02de23224adc019263d0dee87c837a90fb0d3c78f47b7869e01fc78f459f8142030a1bdc023074a0ce42a087b706f6005c4ad81d10b3e2844531887d1b060184092870f0e0e3f0c6fa8713012a497c207841705164bdc6654a6382761a1c9468ea0942321f45c4459f92b607441c88023074a160c26785c30dda3ed47ce91990af2435c32184a514c6380c3bb903d253a0d5c1f0858b0b3e391c5084a63802e1bec769495b802e256c04b437b8f6e2b8456f801914c60dec797c391099e170c1a683d727a13a861c8813b0d0e39d41ed8f511fba37661c3846494c701fc3db8adf15c20e441a780971bb23d44794834d18e2170c1e683d707be049c7ff85770caa31c4531879f0881376600c84b9099e31d494a8dd91bf92d1e1c88f288f6f1d543db80230b062b8456f8c770f5e006463a869d18e21cdc19c8def216a003492f840f082e025414592f718651a7609d83db1ea2)) (q (ReplayFast.packedGroup 6 0x31844658ba898c30e7c12c825d08d205542088b4d00fe39cc0a38dcb151e31843d68d429b970ce41a78411073e1fd487f87910f1e1d743bb853b1b9539ce56790ff15292ea61cf8aa721fe2b625a6c08d1db61fac7e0806d163a2c1c5b3846b16752c7612d8259049e097419c804317522d348dd8b12959301fc5648043154d2c563c18b1d162a1fd43c88947073e01fc7398e89158a44244448a8e9d13251c208807f215200146eb8061151d39ce3c18b1d162a1fd43c787770f2210441cf90ff119639cc6eb8ad9067242a2739cdcb1baf02343bd4dcb95b22bdc02191ad15fe336626b8cb183ea0ecc2a385b90b592c7611d905a962b1e0c58a8ae3011a04ac037838325152c5603f8ab315330e7c538c0171cd1284609c9174919700d474248bd805e3a12450c08b00dd200e2148802900304d426647b7849e09740774783881608f411f8a99002a007401a8b1d073a4412025c04b1d091dfe09d82e28b8f093c12e8239047e04dc2c8c0ef0175141e0ea8e78899b108c94544578126102e0148e8486ff0e547fe86810af105e601a83ad27320d8c73684ed23d102ce2668ff08133010c04c80b302f2102c03f8bb10742204463283b70f26398c3c7845718a647241bf8c3088af0e843fc440b874214d403f920110222fe40928e8d076e2f9c3c8878f2392251c5e288a100bd0c9608b8cba85eb372c80f417981660264021807f02f22ec463387f50f1e1e4c73182f50a0e319217ac7f50f26398c3c787911cc20e8429a83db1ea20e3c25c85570caa4b4c1928c3082f301fc90081b517f502ce04c83a10a6a01fc95583ad016611a40bc840b151a2a4488c87910f2e1e3c4ed8e611bde1f5422b8bb50b8e2eac98a841702360cf419d8439270210f47ad8f5907a219640a087711bf61ff40f182f50b21115e54783db1ea20e3c20e880b209212e48958baf0aae12b432e8a71177d102e0bc80b30816026422b91190f26398c3bf881922321e4c731878f18fe0dfe20b837e8eff1dfc88c87931cc6206461c477fa2321e446f785350b8f053c9168eb91bf5115e20580b3075a154c2c182279ea2107410cd419225505e61bd80988167102c04c83a10a6a160c03f837b01660ed45db87910f1e276c0bc849f176a46d45d782190f6e2eaa10cc411006a0eb403f809f0f0604b400a80df133e02f41b383cd0b8e3ea20bccbb70b060f6c22b8179175e2eac08c8f568167160c205809906f610cc01a83ad074244643c887970f1e1e4c4ed87d50f0e398c408849f044e1dfc05983cd07ae0cfc10c836709ae267c9b7801503c602746fd815504be13dc3af85e5276508661f085c708e23ea461a40b3a2321e4c731877f044e02cc10c477f9032321a10cd1190f2e1f5401a83ad0b0601fc1b384d7133e4dbc00a81e3013a37ec0aa825f04a2461c27b85d90c622362059c22722321e6466287930f121e3c3c383a100fe0f842e38e130efe11c40598c3901ce0862219c035075a10ca3bfc22722321e4c3c48e630f1e1e1c01a83ad07420f8473685c708e2030461c80df008e20043bf422780fe20442c18035075a027c00a899f06ce171c113812d1c26252c1eb907b10f9089e88c87931cc61e4473089db0742089c63e87f918b1089e1138c5b1033039c8584227a36a089c63f4811a2321e4473085d2864b106c19292988f6f046c7ab46c7a73a2faa2e3c11500fe384c1eb8e2b07ee036443e87b702ae25b2219d39923a64b7a205c035075a026403f83691cea0d8c26b837b0d8e33642058bb51756046c1d085350f7a4b643bf814102b61fac6fd887d042a2062205c035075a0d8c26b939907c20e8429a91190f2e1e4c3cc87d50f1233149b7858d03c637ec0a0848108661ef4073840b02ce294436085c719091ef608d92d6886744643cc8cc50f261e243c78c3501ce058440d840908664562363c099006a0eb41b4836309ae4e6473a91190f2e1f549b781e31bf6036424f83f707ae0d2c2878a50864b0c94002869e8a0f10441bfc3250d3e00148ac43258012456215ec3250dcd026629a80430132318c36385070762010c04c8c6300fe2fdc00b8b5916ae2d745ad858303fa0af404b91c91972045c02f870f0e161c347388df51cc63bd41bf8d5d275e039c7818161028205140a18ea50112007401e82750332268215ecc6300fe2fdc00b85350246017c387870b0e1a39c43b68e631dea37fc58a8d670f7a3574331855d01ce058495b8141197248b41458f4502de0af23dec3db1ea20e3c20e849b0f3b12e47c8845c8a0f010c04c8c630a6a141c363cf831ac11aa638790d91ea1141e0218d5f0b061f4c03f8bf716b22d7429a8507012e0dfc6ae90fd024a104438787070e2639c47ab93af1972359c09685c71021141e6af807f17ee005c09188bd00be3574386937903633bd414d40998a6a01fc0d88bb30132141c8e48bc7022e1aa4604801b098239cc03246a980fe47245e392ab075a2ab44058c05082e00d41b4939906c60fcc276801b00ca1c3c3868e711bfe4ebc95b8439181e19541e685c706561aa41a5847f0a221b82283c099006a0eb429a858300fe301c1d386c71812115c60281250822127c3ce8bc71eae28443cf87bd07c210e41b383ff09ae1304283479d806a0eb404f812d002a252c407899f10fa0d9c0a083e11f091b1e03f8aad006a) (q (ReplayFast.packedGroup 6 0x133c1b48348847b379c0f4804b9de2080a024ce85009601242058ac508ae00d46a08b6680931dfc024823d03fa102c0499129049e096c0dc8457167a251c3c8804b0fbe21b43fcc1db10751dfe22b93b91679115e11e81fd08ae096c12c81fb0816012422b8aff0742012c57b823d03fa096c12c824f04ba08e411f809322522b6419c809b09723d4457180ef25b21fe405d8ad1025a2b5222bc04900962bdc11e81fd04b60964127825d047608fc29d845702ee05042e3912915b20e7419c87df20de1e4425c8e612152103c7a88ae30fb61ef456a92f715a1115e024804b15ee14ec11e81fd047608e40f181db038e380c3e287451c6202fc102865523f22b52025cec3009505de1d9885b1b79012e59e8049047a115c582804b15fe0e840f492048097012411e89df04b2093c0fe8457066a2c1418f804b02ee1dfc0498029117a36f456c8141073a0ee46bf81648eff0ecc2a385ed04b644a4437886b010e16d4250848509f216ca025c23d03fa09641278457066a012c11d82390d0e1dfa22bc1770096277c4af8457100204ec49048018092012c22b8801159e257c0bb825904ba277c11e81e915fe151c1d985af0d4a2b9c0aa8147027623d222bc95f0092277c11e81fd15c6115c0f48aff0a8e0ecc2d786950d4a2b9c1cf84110fea1e3c3c38f2b08e9216e770808688af115c42d495f809208f42db930115fd19a60f483b70f2237bc81e417784b2093c12e804b0092277c2a9823d03fa08ec11c811502ee10c41ca8687099a0b8c567833517d22b9c0aa81470cd216dc36e8aff03d2257a334c6bb12c225b44b886690db609cc4b7417784b2093c12e804b0092096c11e811513be08ec11f8ae302362b4497b810b070e0e2c207842902822b9c1cf8177160a1fd43c8878f1bde1e1c6f3847515fe1a542db85ae82ef08f40fe804b02ee0964127823b04721aec18f833509420b8c2b88a3e93bf08f40f189df0096278c343867d0caa01245828b9d024a442438689471bfe1e4494749e384b608f40fe825903f6078c02489e30b6a16dc50c8b051d222e9a50cc23d03c6277a4f1c9e3143208f40248aef03fa096c12781bb033e211c03b8e8494332cf40f1870f128e37d43c891e493c7096c11e81fd04b207ec2a3884c93bf496c499cead077d21361c884cf0aed0c4e1e787708097012411e81fd03ae01240258ad5047a012402581fd04b2093c197825b0816024c54f884d1d660c7c4a383130f221f7c59d914b0b6e2152025c23d009207f412c824f065e0c5442680930096277a439c67d0aed1646127825d047208fc2c8485d847608fc08585c780ea3a120bbc259049e08ec11c82df05ce19f419a404982ee0e4c74285c7047208fc09b9145009202ea2e3c5c702ed0aa6073882082ef3a1401482a902ee3a12154c2a9047a07f412c824f065e17a42ee8315126621cc42e4933881608f415481fd04b2093c197825d047208fc49980670b21055e4688157126124ce2f485dd047608e44ee887395721a4242ec23b0472217443082ab10e521b60ce8aa682ef08f454f819d003205da154c23d03fa0964127832f0552102c54f8019033a3a140bbc03502ee2cea154c23d062a08f474281fd04b60964127825d047608e420581b914322c540cf819d2752133c4368a1f13c6289c154806712652c5611d823912f238bc0338840943308ec11c8b1500ea28644bc80671c5d286611d8239047e06740b789cf1432019c146810b15292c56420816f10b92c4e0ce8019160f3e3c0204ab987b62842559c23b047e4e0a4ebc1cf220d25ce4b980911c3925ce127825d047208fc09c8590905f04ec41747b7873a378a3c1c3b721922d5211ec783047a08fc4b987b723fa275a547c39106d230da4ebc07f0476275c55c8a8f154e22041ce8a95022e093c12e80ef076e4c343c883cd07b6276c8718ab293af01fc12d8259049e097411d8239047e275c1ce8d4115ce220456880ef261a02ec1e683db022a2b8c564c3b7082e3cea4ebce85003a08ec56c8b61002e22049528b06905f1a1c9464827872a4032412cec31ea51ede3c1808d12e6275c7e081f5225201fc70d81cf0ef61edc54a8aa7158a2a7c19c839d1c3a2d0c55947b78f06386c0e783931f8217a42ee8e1d0d221edc41280e71591209611d823901ce209441382ab105d2b26392882a93af023411e823b047e275c4018ba1008647f45b049d7847a08fc4eb814123fa02345648043160e15041d08e1d0f7a2d7a4ebc08d0fd6275c564cb6d073a02347e08259049e096c12e8b131c3a01b45cd84171639275e04687eb0742010c5838e1d16be105c5a649738f06096412e8469162a05545d48973011a3b6c3f58e1d1736010c5af49739752096412e846902aa0e7c03f823d047e31844b98a8f13ae47f456449d7822e106c0a3839f00fe07d41d98dfb154e0ce44eb8dcb0b5e1a5423a8eff0f59372e19c8533270e3dca4ebc5b907764dec56249738836051c3948ae312e63e9456c497388d217a412c85ef04ba0eb401a87eb10fa37ec0fa820d042a1ae457f809915ee25cc582867b07ee275c2bc86e10a46462a4b9c69712e51ca600b8e57022e001c3944c6180fe2a54567801704b60964127825d18c22c4c0fa8dfb21ea2c1a630c23d047e010c8fe8b069753096412e846902aa0e7c03f8411169a) (ReplayFast.packedGroup 6 0x1e0c68e8be5002e43f4385870d1cc63bd4073869f02c200740a08093238505266918d150f062cdc5998a8917ca43f43868dff1dea1c2c7318017024a039c34f8f451e060584010801f03520bbc3ab824d0ee61c7419081490cc64ada544ca890aa617442528a5095133454092836b19fe464c6854a5998a2342c52c8d27151223d46914a899cea3c341b78cff0eaa2f9252cc7831a3a342c42d837b1a511e0e685839f14b234543c18cff151231447f28be5076e1e646628ff71952404608d85969fef296468a8d0b073e1e0c67f8a8918a23f945f283b70f22276c2088ff717ea34dc093905e9fef04ac2838d2721523fb600c800922013f9604587e4951343a454441b183621c327ddd01b069129666858fbb19520e7c3c18cff08d21fd43c787930f0e398c23883e11cea0f6c7a8908106d238345f284a31a4629648584fc3825e40527ddc78319fe3ed6097809f202a3b527d2d18727d93dfe8ac90d295170e1c7ee47838f061e44544c7f51a1527560ea8067242203123c1c9d518a20e8c544808b1a161e0c5f24a8993aa314438b8f77026e04ac5fa9345195127564ea8d0a93d3005c7be49d5874643aa4e7c68f110d272e4e59118807f008c01f47619d7625c231ec1f91b790ad67b6871b03890ace15989e9056a273a159c2b3055e2752147c63d0cca1d841474a4d8b4e383a4aec5131f6d1f8e2f987e30c2111b64fc895d08da281a525ca4b15122a2c5264f3384a609940774ef1805e0dac7cc80591c56494c9d64ee189963fc2762c7251ce9395e07389589bd700646f549e38722278a6edc36b005e016a6a9c19d033e2fba525c6951495351e3608ee09a830e3c72b4d3782563dfa699c339216933b604f9090996b109482447e588161f9262ec5c5233103761d79160805700ac06e4bf181b23bc25c5c0d520c12d2e0248b8a96930eac8bb444f889e3cca2c9c3a70b2512a60019046858b19241c640ff833a3722048c09701fe0b145f884a918ba2d240ec8393005e024469b8ae696930b145f884a918ba1bd60458e1a89530b145f88fa51d890b1616283be87c7390c7a942c580761e444a384a91a8e0f8c62e8f53058a4f7a1f1c0ff01ce1e4c7318047033a0f8c67644a981fe1e444a380e70f26398c023819d19da43f462e83e3834a354c179c369231621b40468dbb0956465c0bc40ff9a660e741db82f301fe2fc2179c7931cc61bd469940ff81fe351c6a08f4118b903fe699839d076e1e6466287931cc61e3c3c387770f221c5c4ed8d4118ba0ce45a58b491f6a2fc401180e70d3e46b489e8b55008e000c1f483e30e7a05fc6ac8cb5082e046c07f80fb08721d7421e8f0305e618f41e884a904ea376a7dac9db07260ce404580291eee04547da8cb5082e10e43ae853325e61cf48e183b102820e34833848908fa21ea7dac08b0ef5350669991931a822fc47d2c1151f4a41749ed4d419a8234ca7d2c09f27bd0db6017836c9f230ce49a94e9f875e3a7a79dc3d71d7535460a78ace9a9b44e421c4ce9877631661e68f3a8e7b1cf462c90e916a30efc04b473d96a201fc674873d03d215040e38df50f2e4972697c19f04791cf66a88d2f16a2022c03f873c9a5f2d448468ce9201635340cf809716a2423467483bf0f2e39f47d9858097db00648d544c7834e4612059c4c701652d465a88c591a5e2fb404b808d268233a20f9c36903e52d465a88bec9ee301740494d2f97da34bc1c98b5118b108ae89d803103ea16f4116822a9a9f44ec01a8fe49a5f3dc45f68d4f18b233a404b801700c2251c3c88d2f22323542697c097227600d469e8d2e9a9f3dc46748fc11a9d3dce89d8ea72215353e04b8d4f1ee6354488c8791128e39847b98d510a6a3dc459e855918b212e42608dbb246635327b9cbed1ee233a48678d4d0b7a48cc43c4f7197da067404b918517d900fe1ce803e9ecf17ac26a4f5b8b5239243ff4f57863e2fd2795ce0d247a0d3277fc59d23453bc62408fae8617168418586b294972a245258a8b8d822a2a525c6bd14952a2e3618a8a9dc31af45214eb987b64062756c423025e117a2d1c5a303221d7a745c1271f510a4e216829295cf49441b5802f1a562b9a744c09f202939ce04590989caf027c09783db20ba0b26164924e96a710445a94dcb89724982630d2611cde15d42324c37a4c22ea62bb83cd1fed2e9e9588462974312b426a4b9d8f2239845cdcff51ba92dd61d785b30b5a1a942e84b6d885249324e6c1d513992b56883813915a92d9e86d912a96c30ea4017836324a601625afc5f107ae0f2a5a6c14f09292d0e212842707160ebc35285b722e215ec2d48675216d2cee8ca8b1d9d1625c258ac3b70f22276c7308f68960b19f48b84affa2121c3c3868e711bfe3e1c1be939695ef3b0c87e4ae7a4a23e249174ae386ce16744414ad5a7e6118a424c90700ce2122568c39521992b3e0149272958b063425984f8944f018c387870d1ce237fc50fcf670ab90b2609d809f0592416a50cc51d1c19033e06680cf0105278e80d925093bf10747cb8b750ee925c61c7911e89070214184808288f7120c23d838c92df180431749618e7e072a4afcdef24fa1d72490c94700c2001487048f580363e0c1bb8e6890db00d41d6836290bf0ebc788485b8a8e0e5488f4801837601523bfc86310be0aac44344578722)))) (q (q (ReplayFast.packedGroup 6 0x148c3014941893e250264cc42308b931061cc857697ab0e046ec4905920a02425b0c12701212d4604d8129024230b25a7c3810706125258cc2ff02a92a0601c83ab268d24169ef89048c1309ec3044a0b870a4e6a4f3c9e7012d270e4e18a0b1871270e08b8123196527064e08cb3023635124e0c127023233524abc04f1b71241608c8c3a8fef1af44e0463f92ae14044824187938636dc5404183830e060a17bc63f0fee07a417b4875a26a0d9a292c2870a491f965b08ef0888b0784428409b888a339c58c8c41012e21d439e809b19c60e741db8791128e4a048a38c98813721d439e8b191882026c3f587e50282053c5ea8c9901ce005c9dd48759632310404b844519ce026c2348b4f19c642045ea872910e92d3e58c8c41012e1fd43c78787073e11a42228ce701364bcc43ac87519312c662228ce701363872222c445012d20ae2a7838c8f6f0dbc01481a2888b026c3db8f77022a3b143bd8c99088a1f940148ce3073a33fc1db873d0f221e3c3cc91c313b61c5c3bb8cc502821c9621c91b720ce41c2222c09b0f6e3ddc08a839317aa039c22287250fd620960a087c39d820582222c44510551ede62081250f6e20945ea47b781361f943db8ce2888b0e4c3e1409b8136022c620844519ce352c5a8409b8136024a58bc65b2241026e7708bd51b76025c5a78ce3073a026c04884cf19d643cc80b409b9b7612e458b809b19dd2c5e1ce83b7004636ec8ca839316322c5c3c98e6320321cf41d78f3b071a10942138f2d1f353cee3058b19162e3cea80cc39d0f220ce4222934f19cd2d3e04b8ee11b7612e45a784570122272c8e58cee969f2d3c5ea4fc38fea1e4c7318df69dc33b845ea4f9b9bee33aa770c0971dc243e46714ee186d22d3e5a78cea9d8b104420b873d1ab23262669c0e715ab0efc225c7931cc642c2222cfc3088a334c62083971d8911162258cef19a6310404b844510220242222cf51072e2c6458b84cb09a63ad41d6910707b62b54222932a8897334c620839716322c5c80c8ce3075640dc8ca8dbb07b20f4c84d8ee108963e6a81bccd318824064671839706d60da45ea8ceb206e433c048503796322c5c817cdf30842107c814d01b1ea140666698c41072e0d3c73a87251f87334c0458c409ee30ebc775c41d072e04e47a883db18c2117c995849b0c863baa669c0971cea0f6c7b8836b009e338c6e0839d0382326243ac73d073e21d480c8bd519a60edc6718791075a00d43f5894709063d4c08a8ed5a686405243ac87523161fac7368fc290eb338c39e83e510ea41fc76a50198fca406467783b3071e47d280cc73d19c6503c1b78cea950b188c5424ff79c92448a7d3c62b1c1a17f42bb4d7da1fa04946be4f55811601c202bc3b300523a9c02b80590906033c903418383060052713c4af002937f632486b09be70ecc6f94a9f811a389c29d81fd012e37f47d38be706723d5420783930e4a0d241a3860b00862fcc5518a9f07663cec1c64fa7812e00d46788bf3011a44a40f18dfd0a76071c70187d70f8a135c2ac886d09820da45f74f558e261f147aa8889012207f41c987251e9636ea7aac7591bea023491c4e279f8202426fec3a1073a2fcc8f18be69a5343141db42f585ea018a693c3851ea9348e14193c48e8f00643a3872d02e1347668e8d0f033a304a68ec19f034a2f6a68ac28d268a1c6c89f4d0b87464f5a3e1c7c3232933fe20d8cdd828e0e8c8394ca987be4982628c5d71c4d2f96257816c9447288c1518a429673120483f4a7f8bd617942174a1f93b6398450f48ef803237f2472c53b0fa30e8c3e844b582da17ac2f284b52765237647788dd07fe23924e1ca7f138613fc4e24a7f8a0a140c53f435d9cda00541ae80db07f52cde09b8506966b3894418809f085a415a599c25f04a206e23c1c0190e8705d43998dd4895342bc81b40098012342a0a4c9610f5100260a487831a3a0e4c25480091a2a04e41ed841d18c1002625483bf0f26398c3a18be50032002469184571da633fa3a1c14901163142004c3bf0f26398c3c887170952052400481d517ea1e0c68e8df7000e473c6ac8ca8801305247378009077d167e85790d680130524628812b1952022c5f287831a3a0ec420b811509520e4c59a8b390f221e4c4ed8e6308720f3493090af099e09341c68d231bee34a4299800907421d72254cd2702920e4c3c18d1d166a2ce41d884a91a2a441c09c83db1ea210748958465095a190c302868b0be20b6c2cf44a9829231440458be50f0634746ac8ca9166e2ccc08d8417077e1e444ed8e610e2e1cb46f78439087a0f34331926117ea12e409b8019203e12a40ba91b71d0206840be81450e8531460a483930f06347470e91fb1eee451468a8ca9022a2fd420b8c511a4e198c21e87a70f3e39c49988d29075e47da628c1490726387468a914517ea47ec65487831a3a2cd459c828d082e386c7bb81150762437c3cf8439079a498452cd0af0ad23faa466c56307191c76214922d279a23320a4c14918a2296468a8cff0f6e342a0a4c14914b231441b484572396349c69485351a2a1e0c68e8d0b0b9a0e84252881f1d1a4b645fa91c9195109362a383af1fd5052652c8d1518a204940a48d27049a342c38e836b232633fa544c3cd19b91c761c88347079a006c7d38e7a849b314452c8d15024a) (ReplayFast.packedGroup 6 0x2a5654a8bc6971f379c5e84b85830a041a583c687160d0f761ee8a0a964b10843218464952b4f8c0918a9517852c1e90583dd1bb12a5654b8a951cea3a845e7801b11ea2f341b48d3d17892bbe2608ad99d7e3752361ca7314ea1b0c51f4ab3871e48bc1e983d924a200bc1b5838708420d7c45e8d2b0be1166e2cd86e294fb383491e917a86bf187c30e835e94ab0f342064a45871e107c2108f2d068a0f641c3838b1d6a139c25b801106c527be53d8a7d0d8629124f1c5b9224915ce75a83d31d7644aa2b3c5670ae60e3216cc2d901790b261c783db0591277e857824c93a3107424d89df08b9155e1be8556934b04c40e78e6e933b12248d24997853e0b8a4cac9db0eba443c21e499383a639e24c8c5351f05263e1e28487085d263609a90ee87bb0e2c1ee90689313120c0aa4039807213cc1b147d789b607a43eb447789b607a423b4987873a42ea025c04b1bcd1ede04587b68fb714ec3ed498586561b82115c3b3045526060e9910692f7151c2dc92a28e13006c3849016889f0f6422740d781ae020a4bac39113c60f5c9174973872248c465a84a891ab198c8d0487786e221da3f1c3af0b6e3c423d7c0470806142a3c6c2830c590cc618087fe821f0cc490b82fb021d1bb699e88ac8bdb0c247ca41078612041a2f4c6011cc9040e081829481b7036c8b545e3878220d22eecdfd1c8e15f22e6c3cd1b95171e70d930b1eed16160ea813d0d0e2e9a2b1c3e506fa0ddc2a887b108de16143fa90c906a515463ca87f4889b19548d0423f8a820e943c64239917a2d62111d01900fe40641118049170a084c556801700c2084c55680170bda17a438787070e161c346fa8e631dea37fc2e68563047e2c3475b8b7d076208e45bb841d225614cc0e5828d012e1bb42a88ed30fe22d6211cc213022e173400b8239089a2d2c2ee84cd879a1a62226c239002e08044c79397171e2e5435285ab09d2113211fc213002e08ec5be84cd0bba2d2c29d85c704762df46fd8ab316b248dc5bb423b847608fc2149190899b0f349508b77156613340a0811505351776547844c8ac71c3c6fa85cd0ac62ab22e6c1e303ea40f45c745638e16398c1098017225211367698b5884b30dc446a42399e7610445be4223849e097402480ef155a039c55684fd0402096c12781bf034a22b2109c04915be232c5ac8393011a1b640218fc100de073c5c78b4b022a025c76d81410ef62c34146913f0e761c647b6897316ed0806109804904022d2c2e28b950b86093c2ee862d04b217a458386b3170a178c111809703a201fc55685cd04b606fc0d28981130e26142c586c112ea085c4bc42238f5e0a8410985cd040217a42ee823b0472088c11282a513ba2d2c02185630ade1714824868d075a11323d7c7af2092080402185cc8f5f0a8410982010bd2177411d8239075a44a410b820f13ba0a945a585c50ac615bc226868c842708042e682130092010c5ac4213840217343d7898f04720da4894886d0426083c287897b13a205bc4f747af84022634111820f22521f8c5c287af16b11f8e2a98b0704022634111820f2252178c03f85cd132226244ca85530bba17b426a89930fc6136c52a498984b60964127825d13112656100807f131a088c107912906e11f8e3f18ad89327411c90084c115dd26462f685dd07261354794498f811a02624c6c5cd04021b6404c4989a752480457747e3a4022a9a3d7c20100fe2ab43d785cc8db3023470d45cd960e0c6e0248b8e8553268c4df86bf0d8629ea100c2010816096c12781b8840340641008049033a102c5564201a032012436c8315012e0c6c1888b070b9a172c27e82010d7608ec11c82a905c61b4c36789950fc626f2154c137049e09742058aad01de024c15446d9960e17342e582011312263429486d91339263627e86bb0472263435d82390dba26544c589bc931b264c4d2898b84e61f8a4c4c2011312262c4d386d31345262e1508259049e0cba4c4c2a104b2093c1978745847608e44c982ab132d17365838b8f040217045c28b070b82178c2ee825b04b2093c0f481fb12ea262c2b6898909fe18c44c64201960e17a412c86b30b9a01245c78b25172a2c1c12d825903d2379c0fd89751322380c2b88745131e1afc1004b079d1e102c58385b90b6e01247ed8b25172a2e147cd88cb16b2405c3818e7d25792c1e5a5840b1d1e01245568e85003a2e1400c81a509822c1a82ec7df09824baa824c04916b1411e12d8259049e097426093a8a06f14ec7c1501980922c923e6c19f063e1f327edc04915593e6e0ce825b04b2093c12e819f27513a3e02485b50b76102c7478b4b047208fc5ca853b1d0a00d45ac8ab916ee196c7c387c50f9648dc6ff8b7d1e7610dc21e83cd022a030a79dc23b047e103c20b919116193a3e5a5804915be2e5455680171d6614ec747870f0cb639c45cd8b769de30da47c583850a9e0d1c1a483c11e5912a626984a8974315845d04ee197ca0052762c25f03753b061c283469c7b089419a4dd99416482a6dbc2fd042a0cd2192c32518c9352e18086b499df1b742e84ceb85fe0bf4673481d903a0a4c7ed4b33883a128a4a9cb330669254671e8951024a30e24a8c11b1c79240613392ae8c7f2eb40d28c4a8a0b140c31f89528a07140c47f84ff1201140e281850512a1339e014808099c7)) (q (ReplayFast.packedGroup 6 0x1b9a8e5c5af00f22d3a8ddcbe501b546be1e69230a35739841d990a91baa38c420784b90caa45ec2278e9aa34b1a9424f487987220d24427856d10f1468e24590f69d9710a49ec8eca8a03135c2808fb30b5945262da83951be603248a45199a49244fa8cbc7970fbd464e0cb8172a3230f642689260a30b39d46938370a3031f7c26093588cd30e7433442b5851a0ad28bbc3cd16a53286260819f194145d61c98df3172a107c210901b21852b962148ae4a2db406c7944801a1320ecc84f80291fa23a9c42d815504aa09a40678b95100145ae7e883991be6041403745ed8b020ecc84f8fd11d4e3d540ec85470b6a457c84281b720ca12d42f651678ca20a724e2c4db033e27127fbc411130d3f260d993c2972b151c1cc8df30b6a0ecc42d8b95019213946208fc91fee3a1a8b0c541082e0a344b0823e9a4f16f470e8f51220e39d4289820d274e349a353c61d274d18960fa83b30c4a012403881cf19e200c40468ea71db616f43534071876602342de822b00e20e148af4eed8a8e170c1d98cb122be13945ca4d278b7a073c7768397027238747a88e7507b6083426884c90a2616ac22f8eb508ca1904364868a88bf117c6938f3722ce3ad2811d02309311b2e1b8919486030c043659122a2b31a94839514ba0ca3e52787c41d07b63d44787932aa1cf1074873514983ae435a545ce7507b604e47a88a8b18c144be29d82f185e23a0282bc4a5110524f649e8dc893c70e447d689e303ea0ecc6588df313be190c71d901b04ca094c12f842b21e93b8e0948ee29c7f144c1a34b958a8e0ecc1ca8b951fb11a9e7b9822f0366138483286a7093e38fa757c6630ab616549b04ca18abe05cc1588206974f0efc18b8eae927b12e4794404b83d206740254781813e0052375cb550f021c145f64237846e1baa0c4c1890a2a38ea305c5491fd5055e0ab815b02b2225a034c60b00d124ee43684e702f124963318ba68deb340c37a8c49024a006c47a805f1a321c2c4a387110722398c3c88e7b10320edc1e68bdd245e4c3a37acd03127a37d41c986f5124a346c1d0911903d61e4c68c8e6303aa206404d8bdd0116328237acd031cde24ec37a8115079a2f7473d870510312496681892520ae4c3c1db87931cc620640458bdca0af10c427e836b17ba06f424f89ff219e00d40738d191156415c7158f330156425e8b2816c924b10c427e892519ee0dac5ee81bd093e27fc42249259eee0454681839d03d6346449290569943497c14691fb1941415e49d9261099e345c2b684b91a0610c449e873111de2f74798c08b1a1b127c441493d8e061e5c40c83b717ba0dac98749258a8e0f341a189251a52002432a85b7188124ee1c9893b1eaa2f7249dd2611a0624ec68c84cf19a6345a49dc93d1d8e24ea49ece6f0cc604dc04d493b9cde045421e841702563282492c92512763aaa492c115124924ee4ed909708724e2c68c84170136434c6504925924a346449d8d0d1a060ef632d893d079a0ef42ad837706fa38b61dd8b2d9e6210da1dec7cb1ce237fc3cb83bd086d24f693084b926b20efa49dd117124a34645969019072e38741ed917b08c23cdc22f8643083e3cb40458d17219e2f72492c6bb0a0e0ccc82b84a101360c6435d8ced194204644928e37053a38b4712893d084224ec12886bd265625bc49c505781360c6482b89311942049c6768d0ca22f1aec2515057863204644984a6994ce1b045344dbf81ce36fc7814ced825e108c04f8ced1c3a0e5c03d9056a22b0e5492c9392a18f431c1df510f8846490a885c3d308bd064e0c68193002943de3ff82c50d693d2619c84111e9143d60aa8f94a1e7067c6124e5d822e39722cdc59b0dd143be1b5918a93ff06740d28d168bf309bc2fc49fd93fe27f4280897ca1d304dc0494f0984aa3c22871c411073e4912870c2571e49436632b8096a1a704c42834ec584fe3b1481d50cd809a47c2864c25704c60cba175ccf5193e342c686428f85d60a3a2fcc2b10bf124ae76880d90929035e06b8084855f0abc49550c583a2483211fc339047d2a7e03f8a9ea1770e8c9795035934a40d271ec6dd1c793eae1c88faa8da317f4368499d878a267201cc3ab007142de08b931c986f0e6461b480b8752202a52ec3ab14b92d0e1c18b42a16b465c8c54c61871e31822efc6190bbd42ae19c9350a14307540494e3d84be094c71e45298a5248f278dcf1b0f2d42461828088a10f37bc9da42d981be0b624a9c27f12a541ee0cb80df00a920ae1d88427105512a61c884a89cb7095472d492b85460ac4495490992124f944865079900a2d325b6c3f716da3b42839cf111c7616a2368c6d10f1941c64ef8391069141be06082d924213e2e1b48f8aa0d339844ed865b27423e1a5c2c2851709116e22d8fa0a0cf191c3484b4d88520ec45a640d18a263e7a066c0d1019a1262083c28105fa041c13580d10931418e17f82fd010d418606c93e8a0bf116c6e950478596040a81dc27f04360cba190c2ed06413eee13b82d1065d3e6e36e917c8c0318043c64f95a0760222138c2710bf13e36141896e855b0ab45fa4f3b8c3a06441354f118b5206442d74ebf87223eea75bc391068d3a3e56280149d0f151c2da85a89ccb0e4c04591449bb30c5c9aa4dcb8556242269ed3611f192e9e20b81211d0e10f25cac0c91be5) (q (ReplayFast.packedGroup 6 0x43e45da807f06de221c4f8c1db13da4cfc4f84887990601fc8fe4725817e08d464787b9192a1c9487c8bbb06de01fc0ed87ed076601fc1ce8429029e05dc0f183b713da1e442528def0d4a071424c828b1716044a392d0f9177601fc1b781db0e4a1fb624f89ec8e4b320487c8bbb18761c941c2838306de01fc0ed83b300522bec02489ed094a16ec3a686a51cee16a4788906504d640fc06d84988e4b0dbc1ce8347079a1c923dcd0f9177601fc9808c4c804f0efc3cc8cc50f1e1ddc3cb8e7d0f220e7401347698a760ef23b2c39300fe33949688f548e4b046c56446f9962a1312332d139236918ee04580291e863b640f18141040641ec0b046259d2e421211ac2350c2f0e4c03f85ed9eaa39940ec441987ae0a4c79640d78052035a11ac235083243e4611839d162a2b0455e8bef098a476c5ef44c5873a0ce41dd84130f2108de11b912e883308d487c8c12877b198c1c9919506920f3425c8e990ef908d620c839d067243e42f6823525b244643c8878f0cd237bc19c8043178241dc6998bdd081e2ba211ac39d046a0ef486e44bf83ea1a9a1dec3bd097d119e3318ed6877b37bc1ce83390a763a0489f83bd1a72119c0f1828b098a4acc55d8bdd0c4a3082262cbc1152e18945e944bf9bde0e7419c8be3011a14ec89f8d3908ce0a2c5e88803183d08d61ce8b1507761e443c787771bde0ce489f82350826185430b8352882737bc730853b1baa38c474090a9227e34e425f84c50cb2079c20987648bdb106487c8ac70bda2f84021808d0db230a40e78625012230ac252868f0cbe221a2f6c04926720e741db87910f1e1ddc3c38def067217b460e8411185e42ec6a1801d179e050495f8dbd051649a22f6c9db07660e4c563882b1ab22f3c69c92dd0a660f341c69261084a3cb22c3c5bb001114fe796853c8833106487c8ab7182a010c04686d9182e073c2de862517d63064347939e88330e7487c8bdb182a0edc3c787770f222ac455a839d00924bfc29f8c1103030f941a9839d067242a420c81808a7f305c55b839310560ecc3c8839d067246c485484b9081e0e342a6853c830337bc730839d067246c4718853b2152060425f84c50c761ee229ed26119523daa0a2c043185102fe05f807f028909361658228828b02fc444814517721f7c3c78777235a135c0218cb11921051605f814511120e74126854721f20e442678fab1e3a07442c38bae849b43e40218bbc828b02fc03f80bf111243e45da4131875e190c6f840f18732074c04680711a9d02fe05f80f1026205148058c4b20162bcc1c8839d076e1e3c3c387770f2e39f43c889db0a8e01241d98df3081e0934643849f21760f942378c3906a61a54216842b09ae16cc80d83f50b52078c1a4834d0b6e14a41028a69192509361c88df3081e402c4ef901d069a25447ae4145828a43e45dc41458126151c2da884d028a19f482b414583ae3eaa098c399028a04c4126839d076e1e3c29e853f01160ecc8b591f7194514fe29e839d076e1e646628fd3239914f61ce83b70f3233143c787770f221c5c4ed8399011633947e88df322d604540a0840f0e4a32ca126c1d51ea905161ce814506e243c48ca83b7079a1e443c989db1cc62cdc21c8127013637ac5f741458a8e0e742da83b70f22276c2678fab109a30dc91881d50caa103c20883cd049a34a4093873c81e302fc903804901e23354098c049166e17b2078c04901e22e640de8d1d06e241c424f89aa81e347e402485470b6a213426792611f56075407883150c0e19541cc839d076e43e43c8878f156e1da43c38f13179240741d98df307ae3044321840f0be20f9423784e51ab503c687c8bea817f3c640988ba5201632449808c4a804f276c19c811b082e4b7469c843d079e0f4429e853f017e1be407887ed0cca0c7c8d4816501c603a42008145004d2e961ce90f9076e2eb497f8bbc971f12944164587876e1e444ed8127271634a45df86550b822132098c39d06720124098900b076e1e3c2c38d21171e328c84790771a2d2e3e8ec87908b0f0e741db87911bde379c5c740bf862a02fc0b48587264d2e3e3cc8cc50f22276c8058b8f19be434c6aa8127239a05048818f5f1a6d2e3e8058ba50f1e1e1c3c889db07324b7485d83cd1b563d5491883b114b104c61ce83b70f2237bc09890f9184a379c5ef4131873a0edc3c7879113b60ce409890f917c6133c91883cd25ba41dc5e085079ab22f72098c39d076e1e446f789db2482133c91883cd25ba3a2c2838131171d3a2e9058d591bce2fcc7458c1ea4174b745c74f199e32481e63f8c4720164d045da4f199e32402c6d293011a1d3c6659b8f1923f343e45ed4f19873a0edc3c887970f2637bc73e8e6323f237ac18a8f19182d3c6e18a8f1a8bdb0e64045916b0bd94816982826b01da4dc28fed301188d47e66f38d489eaf0c547ab50f1881e10441268d172482306a6f8c3af22be37c41c642bf824e0afc8904d458732022c6f9806f081e43c266acd0f17320e64045802907663f447aa806f22d648547538483020633546a29085062a47c6146903b10c147960458056a3c3049c08d8bc28c134b143048296a3b3105c699463993b6046c20b8d39087a18e437c87ed257a19928e8c6870aed19c62dc8670a24b14ec6e3467183a219c489251cf8c8610ba373c47d0916) (ReplayFast.packedGroup 6 0x961ce819f237214240b9850d040e080c30a84dd046617cc139824305da1d3c3ab802507d20d520d1cb3b15920e7459b804907d60edc3c8878f0f32276c3968cc50ad2026c0938ce50256022c548863b135a022c01481a3166e026c4aa940f0de926b6014808b076242748e18f43028220e40b080df0ed525560938ca7082e33748fb83b10de918ee1cc808b024e151c7e88581076637cc6a28ea70b6e05040fc915f081e30dc0b2908509720ac48c9456995922cec1f58569022a0e741db8799198a1e3c3c387971cfa2cdc0cf91b90116080c31d81e30762339c39e81411fed15a659d8ac919ca0faa26cca5100a226ea1f5cb3707320d3c7948569022a04ac1f5839d076e1e4c731879113b60d3c80b8bc125ba0f3436543eb873a0edc3c787870f2e1bc473e879113b612e42a980490672067c92091b926ba14245508bf315462a745e184d913be105c96e873d087a17dc23883eb0c7115a61ce834f076e1e4c73187910e2e0e647948b371cf215a42b689ad0136049c80b8049069e2e645f18f9f09b625525ccca9b076637cc4ef90730c962f7480d934508562f024d6c399069e3ca473c856d037a2cdc0cf9241120626b48f08b95868634da5c7c3b323ed2cee02e8b31869e00fa580c19f23712bf61c9834d0a7a0f342a6843915e7103c1c64af18f221e4c7308e63202e37545f04aed93be3ca22abc8a1022a155a574c3af22b12b2602e834f09fa00fa563c84d158732a4098c3af105604c434684e521492aee20b8ec8956f109c1c64ab58762373a558c5bf1b852a5e8e488810852053c8184a91894a0ccc546c41310d51ee60f181768efb036c01545578f3233143cb8e7d076618ea1e9ccc523e503e607c81818b9a1df20a2c0e7171d03e6331855708cd03d696e8d59179900fe1ce8049007e05141e987b9076e1e4407a8af3073a0ce48d540f5873a00fc0a283d30f7203d41c780f91aae129a07cd0f9073a0edc3c787770f22160c5db8a8d1522060207ac3b3073a0edc3c88e61009210741c7912b0a6603d47a584a681eb43e41c7882b073a0edc3cc8cc50f2237bc19c8a9321523a0489f81e305164acc5d580f901ea0a340b08baf01be04ec7a883d51e5920067f08f2c8f7301243dc8c8f072a2bcc81747b9809203243dc838f15f62c7454b880114252a5e57d8b1d071e20ac1ce83390046006476986fd0df600343bb913d07c2025420e8afb07963cb47a84a2f83b62802064c3b3072a151c2da8eed1be6457c0644a1390b62eea064d149019247421e9c145007e0f4c5098a2f073a0edc3c88def0132379c6254a2f807e0514509804321f219a474e8bac9427324487c8e9d17790f4e0a283d3007d1ee664490bd1d3a2eea1e9c3d30f723252400c36f068d0f4e1e9880100863fbc62548019fde32421e9c3d32602402c64843d3a60249045de4145807e051440085530a5a20045098f1f07660e741db878f0f0e1e4487c804907a642ec75c8a9715610f4e8c883b3072e0e7419c8abb2152103c1c68ebb07a6355c8bd4801942628bc4008da9217a14b4611480194260124400804901e21f845619174900300ec85e8800945f284c02490f91a4e28bc1d984c5145e01245638ab1a3220e5c09c83db1ea2384c59284c91e5a3ad47f04a2f80921c92509c397223e284c1ce83b70f223984299813907b63d448078a0a9427216c0248a1317462cec29683709427012470e8f411426008c020808d145d284e1d7885b158e284a517c3af10b62cc4509d1910ec20f4c20e8139220e3bac0509335265527c638b8def27c1221e2a38fc690f304cc6784801973e45d23f0c08b10011c962a385b5172a0ecc8af4145807e05141ce86f99aae3d42296c07f098905160a2803e846f04e41ed8c60828b08dc87c852d00fe0512296d1070a5a0e5c0ec813d11424c045f0452d9852131604585c6846f08dc88390f91e82074c02484c51fde0dc45ef8ac3218646540f4856d0996134c1e98a1310f201f47f844c58cf630942e080e1109908de7a0823688273d5c0048319013508de209910703a6075419984c5094614b40048bdf013608dc5ee452d83aa3d5c5178fef06e108de18c84cf07ca08dc93044c5809208d4070c1d30ad2430c0709260882700ec1eecfef1e3d0386267856501c108de9158a36846b0e5c0bfc41d07620e32072c56b07b9038686d825704ce06e429640bf99d640ea020d18317d900fe05f8235073a1c94443841315e22bb401f8bb900fe1be4625403f95e20ce401187df248200643c8878f0f26312c01f8def0eee398c02180e501c246b4020817f046d104e262836f110e1c9405f8235073a0ce403f8413076e1e443c78def0fc227c462781db0a763a044f681cb03c6127c534c28b256527c603f9077207a31240f18d508fc30e741db879100fe0ce43f08c2c882713144438725017e08d403f836f13e20e741dd8791162a0ce43348afd1602104a262c8870e4a02fc11a839d06722ac42628a690b7a07d487c83b70f221e3c6f78787156e2ad45d54ab793b60ce408d84171a7242ec9c08533176e217c5df4ab5956a4d3c5db4ab587662b92558cab103fa010c5de8afd1602008c3ef80190f221e3c3c9803f1bde1ddc73180e501c246b4020817f225d2ac62628a69a1f22eb2262c39d162a49045468a910989221e05f823518fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a522a5c18f1f29143609281231a91142e1ca925889ff436c56844f587b63ad47de912a89b3222c02788ec89870ebc20e90e7093619fc30f8e9a897b0e142a68fb1068d110e2a385b70b51101e35583f8840b05043dc8204873b0e542db8886868b10745b3426f8a962ada01fd22b14c9009e6f98421083e45b2012c86321a209bc03f8345004e0e741db8791004a01249bf803f0672110c56983b3072212f4203901d185912f62a3834f1fd6103c1c8803f26fe2b4c431839d076e1e3c3c387770862012427e8c49093e456c85d835308de30b426b8695085610b42d483f5203616dc5308f2b09fe299a221c863004e0e741db87971cfa0d1413786f10f220094024937f007e0ce4221819f1f660e446f9901d075e151c56786f522c6122c20385b3187e135c311850a888709bc4318027073a0edc3cb8e7d033e0d14218802526fe00fc24f844300520ecc1038203063e078c64680850b6e1362221c863004e0e741db87971cfa067c1a2878f0f0e10449b18987003a05047d98dbc868b0d141d88863004e0e741db878f0eee1e5c3ea8791004a01249bf803f0672110c5698c4f080e136c8008c2d07c210a40a784991fd61a54299858c88870ec41378027073a0edc3c88def004a01249bf803f067219a45818407187a10a40a78feb159e14cc77e44078722276c69c92dd0a660f347f590af06990d161a2839d076e1e446f7937f007e322c6f38c48868b218c013839d076e1e3c3c387971cfa4dfc01f84110ac64d8c4c38c4f003a05040cf820303c602241c391b9028e317c9e68c3c84df218c1ce83b70f1e1ddc012804926fe13f401f834f15260e441378043177a0d145768bb6868b0e741f28cd906a509be431803f26fe0d3c27e8371175a06f40cf80931085009e013834f10c613f41b8937f007e00945da83951526154c024826f1be6284c210841f176e0fd41f28a4f0886406c1a2426f804e0d3c43184fd06e24dfc01f8025176a0e545498049177a136ca078bb7076210747f5854921b613d41a2856114ad038602889bc804f009403f937f007e0efc3c78787004e151c1d98feb01c2311c4b88423189242ec61640e1804e00fc9bf8863077e1e5c73e8049033e46e4070826f18fa080c10381e3063e1bd4642426f8a8e25c439e8aeb1d410386431819f004e151c1d9803f077e3fac20787971cfa4bec0a08fb302ed009e431804926fe13f401f834f004e311c5698c4f09b6503c62483b1083a3fac2a490db09ea2b4400485cf14fa2a12013c863077e1e5c73e87911bde4dfc01f819f2372009c6f38c82804f01246f38b031d42317a012d37f007e09bc2038bbb00fe218c01f937f189a1f7c3c787770f2e1bc473e87910e5a009401f937f189a218c3ef87971cfa067c1ce878f0f0e009c64a91b90f22276c57c8af5067212f4261820303c605dc0a093171912053c61d80e125b9009e43187df0f2e39f40cf937f007e2be457a85631912009c8dc8c3b23920242137d37f007e09bc203807f1775101e82e886284df4dfc431803f04de4174626426fa6fe218c01f826f1902218c137850d26fe218c01f838f15f601240cf84fd069e101c64481db12e22c742a6917b20fa13544e885ff141a325a203c39d26c60f941df80010f221e3c3c9872d0eee1e240ba8353097213fc203917a8a1b218c9bf803f073a14343eb8c948a1b218c137c19f0fbe13048c087910f2e39843968e7d0de232842ac8173040e143429c85f304de188c3334a59861a18f2504c49d110526b66f7940293270df420b81cb14d22f3a0d6c3b1035a06cc8a549559c221ba2499c695195919ae33586e08ac7158c1ce83b70f1e0ce4914434986de0e3c1d9834706920f64264857290c74dfc59847e38cea15da3abc129279d1bd62a387e28d5f1e4469e8a0920d118ee1c184251e5a129a31cc5990719185635785ae8ad310ac08844dd882247743fa42ed827a22820e1cfbf0e05068e0e1820281c30f3c31c403f81c20d3c02e90d1007d038626e82ed01c2068c70e8f41011a2f8226ec34f00ba417401f43979cc24492176c34f034604e470e805d007e39d41ed8f5109720bb402780c5033e0efc12087910e5a05ca176c4fd069e0dc2070c1a300922b24070839705da434411b43978272264c5978a8a85db3d040d142eb8272273470e8e7507b63d44545804f21c2031211bc13913262a6c54540e180ba0d3c01f84c7034604e41a7805d007e2b241cb88a10092441c1ce834f0fae430c11b8a8b01c215b41c3915f159508ce8fb86fa8347068c03f8ac903462cec119834f07263ca425c808d1f820bb2119c07f1112476c04680430ef608cc1ce83b70f26398c3c787911cc2276c07c9017179e2e3c6144233a1a22a7a0d1c39309ba3d5473281d909ba022c3bd8e6507263d540148049069e068c59d82331656026c64f82eb051a0ec484e91c314b238941a68ca910c60f5c23e90328467067c11991b90406078c0f485811a9113760d18b3b09ba2b241c9834f1e5212e4176d0bf05da305226ecac907260d3c79484b90346347459d8b3709ba0bb45ed44dd897224cc8dc8beb07d7008c6fb80191f1d0d5649991b885db008c6fb82438dfa1cb447742339cfa465a0d1cb3b1592068c1c985ed07260e741a78f29097208cc57883b684671f7c3c787770f2e1bc473e87910e5a) (ReplayFast.packedGroup 6 0x2cdc04b83990b6a151c267884d195220f4098874d10be09741278aad1d0a03bc19780e7062a01dc41441c5853a038459b8399040a16d42a381c5053a03841cc82050b6a151c267884d24620ecc6f983d7239d071609591fb10ba0ecc6f9915f085a10ac7278c410c123e84303874d0be22cd48b48079257d0386364829d040a16d442180e1004a0ce42a38c4517662b7c011801917da1bf437d89db1bde1ddc5aa8c730722133c42683af1bda48c432a8c33079a0f7c20b85f309ca16b40f1800d087603cc0e246259d0a1892364c29d0e1119162da8547071a1bd4322864b0aee14542d4429d872a0a741cec4231be50a760708025069e0a7480c8c4516521d148ba429d8a8e0e54070839d0d92447c012834f1be6108459b80970fc20a740ce888516fa3324392828d037a0dc44cc4885869e00941ce80e10d92151c1ca911f0fc206746f9841f07ea04e42c88725037a0dc47e646eb80461baa3f0caaf155a45d2364c02515be0324364439d81c20e743a2c0291d0a1f821cec395004a0d3c2a38ae115be0ecc6f980c9223e107c2108c7518e6406c1fa917b073a0f94227923d1fe631ea198c387066216ba070c88501c21c248058933072a37cc2108423083e00941f2907519962c44586901b073a1d146684933872a37cc210841f0a8e447c0128d8b16fa2e0480d839d0e8a3642442c02501c21c241ca8547223e340c1f290751be6108c64e40e181c200945ec80170a8e0e44442911f1efa340a442c0e1004a2f6400b9059108503860708843072a00941a785471fbe3fbc0de866906e2447c6038df307ca107c1fa89a881c32cf43868dff086203842678391069a0f342da8547109a19546f9840f086d218e3ef834c90931e1c23a4843804a34044218c71004a2cdc04b820507322ddc2da8547062a212460284cf109a32a409890bd1b01212659b83b3012e0e645bc8b7707921604045909f1eaa331c71281f723e24212421c0251a021c247ef8c048fd30e44267884d24621f7e3218fb08e13402c10245f3905637c223ac3b3028201e449984748793022c8b5420581c200941e48b77040a34041a783910be50f2601280e1040a01fc68040e1840a00941a7839104460384682807f0be50386102822307220d3c07083c90be73ca42f7c5b9076607d42a3915f072232c44ef82330be638ec132825321e90f2603f80e1804a17bc2a980e1040a0f243848bd88793081401283b30aa6038404b812900ba0d3c031870d1bfe0f24333c1d70aff0e442a38fa30af615fc2db87de87932ca411183c913be16dc68193cf001117be1028223069e17bc0e886668bdf08141c8855301c200941a78df3081e1c245ec85ef0fae1f3491847d78ada0f222f7c3910a8e2c147d18987001108160fe8553004a0d3c07082050bde2cf4385870d1cc637fc3eb8c090cd23a8a3ebc3911be6103c6c1854707922ea41a645ef8aa603842f7834f004a154c0708205072237cc207805d03fa151c1e4857b0aee075c33e87d710910f262058029072237cc26588430fd20f222f7c34f004a07f459e870f0e62006c33485ee90870e442a383b31be6102c8af90730c9642bc845842e840b16dc2a980e1004a210c6c18d97167a1c3c3868e7d1dea0812421c5b70aa60384012884310931d146c448438766151c7f5840f0faf0e440cf8dc909720d343e6c3cd20411d1600d87cc840b01740fe8125063e08140b246f5885e12d41e4c3c900291b9e050809f085d1b2e53f838c8bdb295493043eb834e049c18a8dbe8467422c1c640e1804a0ecc07083eb0dea364c6c28393011a01b4048802500fe302c8fd8ccd0466405a1f5c02518ee00941098d07004a364c60581a707260d3c79484b907d5084e1c985ec81c3038403f821303a61b26012834f176631d40d2901700321bf439685ef82ea12e45a34213804a0d3c10942439aa6026a070c0e1166e0e646f98547076600941a78097048606f43348f2909961b242db874d22be41cc32586a5100a1b2c2ba86e70bde04ac43191fa8bdf15d459b834f0766151c8398805073237cc32584cb004a025c86c842f109217bc05087e9002a00cc71d85ad00ee2104153883e8dcf3eec774832f0fae03141278fb08d971a943258e79025610bc1eb86ca8d93025c2a383b30666104c4bc856d0aea17cc4d387450d9119a633488431811090e59b83991be6151c1d980291eaa160476c909f01163a140fb91fb048616dc8af9085037640ec12a82870dce0552364c3991be6151c1d9915f107a41cc4ef87fe84872cdc19984a501162a32070c025069e311463a86c90722090c2a383b31fd60e440128c75188a067c56f8ae1069e00a407085b703ae19f42bb84cb20e61fa432580150142406a070cc751e5631ec31184a5110a0384779424397663ca40118bed0972090a364c54707663fac1c8802515be2b841a789d10b6e2d0c8b8857b20e631cc32186c907ca406c1e289f893a300947d18c7518f6261e252862b0c46280a445c0e711a1221e1f28a3690c7217484547d7822a019c3eb8848908719a40cf8bd8907b0e649308c410c0e1f7e321868c8faf20f4155883e8f73407435a814d0c7a003c08546f5804a31da334c19d034a341231fc19d0c7d084e10986d918ee199e658861d13c517ce12f8e3b1c9116361cc8f548ac7251c7ba4561823e)) (q (ReplayFast.packedGroup 6 0x2182312c0410092032454c8625008207141ca804901c237cc42d8421083e2d8c8b646259532010431280490192216c4ff8ff51b91189602485f38756151c2dc915f072a32c46f984ef083e3fc42698fd888b7116c894448b9d22078c2fd43c98b720eac1e44475873e49541db43c983ea37cc6fd848b195907562468366808347540ea8041075600d41e4839f08ea31fc76e84e903c63a1c1b383b70d2a0f843c8878f1bde1e1c0e3837d08dd11d60e281d5176a069427e83c900820eac2a38645073e11a401a83ab0a8e16e40fa8cb11bf632b418683911fd643dc20790c508ea315c3d6903f0e2e4d143c08c34879307540e28bb500820f2463f911d1dba311c0f1819d23cd0f260ea81c5176a01040d283c90be6311a1e4c55118f907560ea8411073e0f2402081c50fea1e3c3c38475073e11a401a83ab01261fac0a0925707c20d9c274863f037a127c4224475806a16e40fa913b08b711d46fd41d580820f240ea845b075607142a384571fd618fc0de862488b70eac2a385b903ea44742d78dfb08b6321a3d8c3e108dd07562a38041075607141e481a503aa13f4322c1bd1fd6189604987eb108a11f424f45f3a64217ea0eac1a50756151c2dc81f503aa37ec2d7830d02820e447f5848b0ffe431439e81271cad0f2602081c507921fc45dc43c9808207141e48bb70aa217ec41e8bac8aa30eac2a385b903ea37ec2d7845b89163faa1e4c4fd0082071423483c9175a06f40cf8391043a16dc5df849d0c4626ac4de8a190a523c744d743c988220e7c01a85b903ea44ec6fd84750f6215421e1c65f09b908e63118fa7093a29ca020d1d5008105be7f5884d081e1132020c1c501c22ec40b780e11762310c0ce83b30472010215acec7086d08e61df801d0f2e39f47d9809301090876049884682df038463280490472319c94d8547076616e40fa85af01c22b741c88feb13be3eb424581d1010e08740b7423983aa31a41cf85b90a8e3e7442681d10caa314c093913922410756208839f03ea16e47e1801d0fea44ec6de88490f1d0716070807f08b60f0c1cc83c90e8a22847aa82391be607540e280970766427c2c081f700fe078c7e88141022a08e40458029056a4aac84285f3133a2e140dd82870c890ad665c82b51ab917ce014807f07663a9c2f98826878718941d988bd0785189622d80e116b22d743128861872a40ba312c0e108b6318c03f8cf30036357487d870f0e6239f42a38391201635840cf92bd02ea359c25c85b710e6189242ec3e10ce32a0484b445b81c2116c3384645a2ca11f40b68015015e236222dc049038a022c1cc8f5511423f442c0904703ee07541d9909f0792116c42e8fe510c107162c081f700fe1d1404583b3213e0f241cc80290a8e16d48af9085038a3f3c322486180fe2d946988cbf210a0c5414681bb04fe218242ec581107b078c8f5445b80fe116c7f2900b19f1116e27e8fe500fe0f243a2839911423d540ea808b08b50f0e42e83c2904f262404143c38a8e3fac55983c28ce320f4024885d107a19c455988268ce301241e1c671078520f641e80e123aa012403f83b30a8e2b746218c311fd624cc633885b084a12a46329231077e0f343c889db25b924ce8058c69033e2b740248ee518a624b47508c64925b051c1cf811b0f7a0edc3c8879713e239f40d1483d8a8e20f41c88dec907b0ecc2a3883d053a0ecc0708547125a402c0248b6518d235ac6b8812508220e4411991af0d3124b68ea892d033e0a7402483b30a8e2b746338c6507223fac11987f524621e443cb83cd13b639f49d292bd0caa1bdc637492d853a01fc67a8c43261e378a494cc750c4631ea32bd12d0cad221620b9020907b00bc1c88e85107a3faa42ec3ab06d60d7c838484380a2260a41ed25106d60d7c84547e180360e7c88946c9a07e0d9a338d12d075600bc1c8922f24a20dac2658ecd00720d7c1e080690ce21b221e1c3ab005e151c1c8922f24a20dac7f58ecd06be0f0c8458e6d1b660fdc09f82bf84aa3fea0b7c0e118a631bc18c8c65024e151c106822102de0ebc80e85af027e11ec498416f98de0c64632865f0942319c52189a3057e15d40b78a3c8faf0c549254725833e0d5237aca910666104c0338930885f1bd421783c515011c264ce83668d9338ac333cddb037609541fb465786d63e647b080391bbd18961d9866688b737cc01483b301063a9c3eb9231015e02d400a8e8f00aa05b425a81bb050e09fc2f2848b08fa110c004845b082627bc6a38a408be700a42418255019e06ec7bd45ef99fe3272224c79113b64e92189c3d10625060e0c181ba8877105c08f914e840b15e486b90ca838b00a431240e181c207f411180f101c2151c2dc81c5254608140e88faa873b49ac2bc41c5873a08140e280e103fa088c2dc85470722133c42681f5076632c46f986a70c86139421585f10c0e48c21cec1c5053b0e541ce41c5804a03840e28c3300362cf43858e6300fe3b4c5e341c5838a04fc01280970cae03842dc81f5076632b4496828d1251071614e834f01c207f411181c4853b03840fe82231dd907162dc83951be6151c2f78577089248c2070c0250a8e0a7410285b501c20e6459b81c520322ca421d8d03075e20ac1c684251c9e2b1a21dc0250d92071485e8bd8838b0a7407086c9040a00940e2824f875e) (q (ReplayFast.packedGroup 6 0x1bda10ecab91515041601381052556232c5454105804e2cdc013821d07324034082803508b504161cc900d085210ac082825d169108760138b37043908ce1468486843b087414e8035004e3a1495580c9038a19a40de8399201a0eac86c8299105608cc21282a908260ccc420806711f10a660138035073240341d5842f093e192c32182ae843b009c06481c5053a19a40de80351d0a08742db84a505310a7601381fd044603c2064c027166e0714070802701920e744c080490886112414e91751dca2cfa14ec0c9053a0e740248027038a038458491748893009c06481c5073a01240708b2122e9110e01380c9038a0e7442d804901c22d8c8ba439d804e0324955804915150d561cf83b70f221c5c9a242ad8ca220c2154d01b0afd08ce955802707324034212882b0756151c2db86a50b52406c277853c820b0e648068035020a116a064c027166e03220b7cb37004d04c622487f48193009c1cc8df3046640748b3842510560384064804901e207142a3816f17f22f5c5558be7178a0a3409082a90b6a393c62081310cea300c18b833314510aa65eb81bd17fa067c243416f8466009c1cc80490a8e05bc2da884d099e2b0a0b7c2a9004e0e646f98233203a459c07080c9009203c40e2816f19ea326c146812109110aa601383990466012406481c501c2151c59f89df20e20dc42da8ac68467009c02480f1076603240e280e10a8e08cc5fc8bfb17ae2aac5f382ad00920e641ce4233804e012407880c9038a03841198355088632ec1548cf4888701241cc8df314fe0d548b380f107663cf42a38b21193604841468443091306f467c81a5090f23dc41f806712ed0d5602480f11a5a1cf41aa8caa888716d43f4435581360674496423381c20324024802701e20ecc2a38443033a0d5401383991be6103c1d98049038a03842a38d2d0e7a2cfc11987f50f22276c61b85b51e51110e0248399164233d404d8cf7073b08cc093917724c10ab67728bc485533b946b4416f833a0d52064c1c50192009c1cc900d02de407401a845b037a4aac41582ad075601241ce89df20e249842bf84f30a7a0e741cc900d203a00d422d83ab0a8e13bc8b28487091211e42d485b308861fac2b8852903c60ccc0338551033e14142bb82a9183115de5d3811b17a515469638bcc89e749841e68bdb178204841468afd1cf625846ff837722a50e761cc900d203a4aac207804917d647844ef9261057f31641df4243900a486c418416f804e00d415680c9073240341d581c5057e116c0de842f0bae192c321849f073a05bc68e8243066618ac1e189ef0cbe351c53c43c3984e067c004439d893e0abe0b7829986660a620b7c5470b6e1d345b9410587324034215842d25560eac2a38edd0b6a13a472781f921ae31047438831020a1ee41cc900d020a16dc2a385750cea05ba156c0270756012495582ad13be15fc15f92e31c4a0e6441581c50192403401a845b037a151c29e84ef22ca121c24484790b52110c2d987eb0ae20ccc79581e300ce1bd44e081a505522fd400482030e8e09041578e2e855b009c1cc900d057e00d421786510756190c32581c50192116c0de849f073a16dc1998f2b055a0f0c14c42ad938206944cd82a9055a26fa1cec39909e60eac8068035085e190c32585d714fe116c95580490a8e0e7478885a90afa12d41ae918b0686154436f8333149600240ce89ba8aa323c44ea442f875610ba1e1c19d1a3a27fc12183c3001113ce01a83ab1d4e1fac41384b51f25116e1d584e91d0e0d9c325898e857f009c1cc900d075601242a38035255608cc2bf8105085610b4214853d0dce45946d982bf16d90f260958e788533104c4d1421d8756151c8af8399201a08cc9188c410c0e04ac0b7c3ab22be10b434692850e9a13bc25b87dd0b5a004c085807900dd041603381050fd5032602480f1004d01061869122804f0384013804116b208740648041004e038410e8c63038a2fdc0708d5d024a16d41d980190a8e05ba10ec027008207140708c6301c235845fb8391034a24f2020c457008106fe35d849c8083009c02081bf15c22b7c4304041803601840e28027037e006c020897b0cd20e5434385470e1e1cc410e8201053108769558ea08083009c0df81c5008219a40e28041037a0e546f9841f08424aac10e82012051087602081d7130506fe1c88df3006a06fc0e283ab012644a43f5821d0b3a1c2210ec1c5037e06f4013866904390e761c888630aed0a667c08576837f0e441e48027073a07145d98c75034a0e440138c710756151c2dc915f03fa088c0e28035196207d46f98dbd09e613bc656830d21ee431404b8299024e116c6198155027e0a3412a81bf11ed116e1c8863e873b009c0e2839d180a0e4400d85b90756151c01a81f51be60f246de8cad081e301c0a0830d21ee049487d90c50e1e1c1c38691a1012e37d43c38ef52496116c153927c873b009c2f980270b720eac0fa8cad1bf60c340a08551073918fe11987e325090e760d2801b00c21c3477a8dc9097216e431f81d1073918fe04b8123053517ce6c1801b00c21c3477a81f51bf60504092829a808307f411185f2804f071407080270c7e2ec40208b3d128e1e4442d87f517f518960498826804f010402480c90c7e0384312804115ba0e5402481c5004d18fe02092ab0092) (ReplayFast.packedGroup 6 0x4947e245798eaa301a11ccd8f043608e418bc09303b6215211ccd8118e644243878df51ce204941b78029076636340ed853b1baa071c48b84b903c6129c1a58385015e420c2d6421b843636346c583171b1e08e42bc8d030e7a07a49638eb9199108e611c8d8e8af7474c1ae43178436362c18b85791a06362c0cf852d037a07644c145799a06363409e819f09823394603856b81ce121e47787310e06011a18bcd8d1a0631cc1518d8a8437086c6c68d031b16130416ad01f0f8a380c6f342399b162644639421b8436363c6c686551b1613042af87c50f92380c3978d8b09820b5498988ef180d086e6c78d811a0636346c58d9104721cf43318a0f033e13044e48a830436127c4aa4239893e08e216acd0318e60a8e260819f00361d0a11ccd8d1b161304681819f0472372463942399b1a362c2608d03033e08e43c18c068473362c0cf8d8d1b1613045378a011376384452883c900a20b4c7bb41bf84723fbc01386bb04721bdc93783170546009c35d82390dee402c0df8d091b0e303424382d51c96115c1fa94071ac90b5635d82d501c206746f282871375121e2678391090e15ea18bc239109a009c35d86f7037e49bc2998027062e361a151c2a31fde08e2151c1bf0472009c35d86f724de009c6c382a31f3a121e2998317804e402c60687d108ae3592151c1d3004e361c2bc8c788473009c26e8239054606fc0138d951a1217743438097062e28fc36894148473009c26e81bf090e009c6ca83910d7628042b58238890f009c243457983a21822151c889054615e450085751ea115e601384dd004e0a8c0df8c791b0e10440138d870caa049438444dd8d2e16da151c0270e8e28020dfc2a3037e15e2151c0270d7613747238a770d2e15e4267900b0caa0a8c01288830126115c93083cd0b0a04c46b745298a522a3c1d68b668af3445c01386bb09ba391c151863b0d761a0c31580e105aa280226ec4dd004e1aec37b82a30946133c2bc900b0d76220c21790a10665180601290eb1885137635d802709ba128c2eec6bb14ea16dc3a286bd0c0229ca26ec6bb004e1274243c6bb14ea16dc3a286bd0eb629ca151c6bb004e177415184cf0dee128c53b8697090e1d342bc44879fde121c37a80e0890f1aec7258655099e402c02483910c3217f49118e5f1ffa074c3468c5f177a0c6444542a38d76009c1518697094616da151c5dd0d76009c38d8e470946220c15184870d021aec31542a39106012435d82a3090f1b7c07042a3890e392c32a86190fb217f471a86d10be228841448a3f0c8e23a451582a309ba352238dc0270d76128c35d85b70e8a1a5415782830e8e1c6a300c6010f1a134c94f41bf9fde06fa2dbc6bb14ee1dbc72385b68e8b1aec3a2474d9106088421747478d76220c1108745885e16de2db86c28def37f4723884c8d1b402c54c8bf3182e104409487088bbb0e4435d802703a2177434684a30ded1c6e3c68e3509a615e226ec15d09b91c2600d91a08def074434392b1072a1aec22e82af1f1a10ba37ac8830dbf088450046cd8d761284500468d8d76128434646bfa68a1c6c9a546b79cfe1faa346c1d1140116162c2863a8ceb37f4358864b071916161ca85848c770ccc2098a3e8b270eb401a8697073e1e3c31d85930f0e078c26b8dfb22aa0d9a322c4a319b515460e885508c7f012c6c7463b875a00d41d386970f2e1e3c2c987d50f0e135c793836706fa1ec2316c02517ad18560258c068913197c2444609812e2cf470087568be706f433488468baf46841ba8eee8b73127407042ad855a0e322dbc6b70d6209442eb862c8b6b0ecc0fc86148aff4aac9c242a9a69a0aa21c3c387234515f61c38f5a86630e2c1984407875e101a2b8c4270c7514b62b8852c8aef0674879428f854e0a3a10dc21b1d89154641785508ae342343a244f387622a5a034c61f00d1096e12d84f2849f153c12740a5884a02922a8c13b160d151e0138b748a530da4522450586861f92279c26512010296052904a89df1cf45a98096891304a48d044878bb2179434643fd878e036c1fe41c5806a071222dd18d117511260a78eca855f29cc1578a748887180c370442f94ee29d435f8a3e885b0a9404b43c98dd24694370439d8c621b82158c86f10ca0a9c44642af8d7a29da0e2c3ab0106120c0e24037807200da155c891126a24e2154c8052436389214ec9bf0fee26f214cc30d21ed097650289d305562762127c4272659090e0a6863c846727bc6a38a790d7e2902100c61f14a5071610083ab22523a9c2ce927082df05bc5118a2c82df05bc15882ab144905be50d82a7143904864498943080a24fa082c30d061216ba078c91b1b96242a070ca7714e61b0451f40c98622277201bd26d006e3b32013c0c901c204140e280f116ba2d648ba802681e3009c59b80c9012e0414070816f1972009c5ac80f119e604840e28ee5049e357a0b7c0c901c204140138b59073237cc1d981210b6a2d742a3842d0856393c1218c41085a47ec30492bf0c0e3e8403c9169250904860b780c901c204146ae80c9012e038408281c517ee35840d28b59004e0e646f980f1037a097465c9167024208ca12ec1c5019203840828b59004e03c40de8cf3073237cc1d9809717ee35840d28127062a0e642a383c923f604ac47c88fd06663e6c36a86cd20e6)))) (q (q (ReplayFast.packedGroup 6 0x18ac896803f078607940da93028c57064c2ee45d3837a211c293c19d033e308a1e1c3c30a4e13142e94621827a33922e9c5271e620f0a2aac08b11050f0e01f81e50a020f0c293803f03ca00942aa934117f115561cf8d5724c20f3424f881f14de04c42aa914c88c700148a6445199d249821e1c5270786113e1b48dbb099203fa1e1c6210a4e079401f839f078607647378a0108a2355c93043c383ca00fc2938621073e0eec3c88def075a4aac31f8049072604f42e983c3236219fc25c926108c6113c6f3857688c7207c231840f248d174e0f2803f0a4e18841cf83bb0f2e39f40de820303c618ac6fd85d3115918fe0f2803f0a4e06f41cf819d07761e5c3c98e7d1cc6011c315c0df108e260c10380670dd9188601f81e516e206f424f881f1376438c68e4615903e438a293c03f03ca1854293839f0df21fd43c88025073e319420890a9093e207a293c52706d624ec0c9461583ca06d401f4381833e0e02293c03f03ca024c6868501873e1be21c0c4c102e90d8e7788a5c86a7462c9b58dfa807f079401f835306c63f941c08e9d1ac6148c1f2808b10fd0e063db849f1ac60f942918a6486c700fc0f28c0b217a358c1b18c0b04e7039c00c819d04e6011a1b1c49f16e2149a1a9c03f1b3607941b1861506a63a740f2803f1b3618541b1835306de358c1d18c7700362d2c5c68d850822049430490fb23420f343838655068e0d2c3c38383097213242688dc9032e127c1f29317217611bc0a08ccd0d2a027c9e680290dca470439a805a86a7358c63b8d9306a636141f290751a8233321a9c19f0746006c30490fb079a1c3c3838e7d0eee48dc2998dc909720d341c083e520120d4c2808d988c2b0d8c6b190bd18150d8e1b190811e1a302c0ce8093037a1fe21b1cc770036361420881250c1243ec8d083cd0e0e19543c38615005e0dac917836306960e041b083e10c4244b46cc83a7093e367c2374621897240146c9461598ee006c87d870d1dea049460580930c231a743f545f3837a20ea2bdce6d1e2e030a222c1290889064e1b5802f15ce0e041b08e931cda064c2bd83c1081a0d2a2bdcdb30ccd148e91583f5081a4982222d1c51dc508e61f288e314da101452d403f8af60f6c11c92610af600fc2228523006a0eb40de8669136204e47098367136a3d941ff89c68af700fc222849f0a4f06f433489ba8a470dc473a92e68a0b0e4c91792510cae1412263cceb1dd111162638239807e08e404985f2886f0e342d18366885b1b845268dfa8473086c1ed8238881b176c7b34239843600fc11c8c75071e0d1c0cf81db1086215211cc21b088a45ea0bcc2df085900fe5b8803e81ff0da40bc403f81fe08e40f2840d232200fc7a883db0272132470986eb1422359c5ae8eb526563f84336440d807e15ec208819d093e148c1e690bd01ce359c02386fd0e061c044ed8e7d0f3610dc20686550c423fe43744523a4c24654291852712fa21140338e1311cd15ee85e8d5c807f303c5578bf7155a00fc8c88f5107b63ae42648bc71d6a342c48e932a807f2fdc1f2849f180a10442bd84b9007e49822bdc57b17ed1826208902081ff03fc11c8f0d0bbb024c6864445967a1c3c25c92e081ff08e404980ff0862127c9c640ff83ca08e42ee8f5107b612e404985dd1cea149c3089405088a42f407f8c62888b024c5fb860907ca0b2422246119b821824073819d104118265d98bf722862f1a2eecc711aba1d5460242398f6e08e22bdc3390746428a1b1d22f06960e047b28e9284733a7410dc49f145d07960f2821b0472345c1b183bf0f26398c40c8bdc86c7009467b9081004a33dc1b592e686bb40fc1ae421b843608e40f283631b5215ec263c08b1e8234321b1c1e5043608e426383628b6f36ec8ca886d09563e22263c5b7004a131c0de819f077e1e5c73e91b913761cf424f813d0406081c0f186ed1bf6174e8c38ed4898f131c5fd45b7862e0efc3c88e61004a0e4c672808b0aae34344418d7508a2407c25c917a86c7086c0f28025047235c47f293411835086e0f28239043636a41b1857b898e30721b1c1e5043600946b9831786d62944840849e84370c5c0f2823904360d8c1f4c36b21de0eb42bd886c86c700949808d748437086c1d5802f06d60d8c26b83e90af3067c26085090f160efa1f4d1d5190d0d26715834a8437086c5ce83be82e71ccc0b9423983ca08e45b8802519ed08e611c81e507d213141a443e983ca08e4798834996e200949a08bfa85ab024c9ba423983ca08e416a8349012600942bc8d7518ce48045fd434987d200941a443e9871e0dbc25384c902f10d263d990eb18cd0b5602487f1004a2d8c1a483168473079411c802501260b541f4857986d24dd21f4c7b31ad2378c63342d58fe2086a11cc1e504360dbc49d421b804a35a42718c6683cb086c0f28d8d0472340c16a8d8f1d3a185216acd030a5a301c0ce80190fe2357c76982738dfa1cb4912423998e62cf411c870f1b1e39c42e9423997022df43f88d5f069215e20f2c21b1b1a08e468182d5180e18fc16a8c070032067427e8b7b16fe1fc46af802317da1bf4381870101ce1cb46f7879b0a764b840e381710972079c0f29261079a102420683e904e61f9c30842d58726129c25c85b705aa363a2dbc36f17022df48f24239847236046818c730b0b) (ReplayFast.packedGroup 6 0x7d46fd8141006a33c43f883b3086211a41cf8411093e0edc23a87910f2e1e3c3c987990c261bc43c38e63198a495c1f0836709ae422414d80e720220f9c3d78167159a06a40cd83588537254414d43599bd2205c85441458bae07d41d980270862088c37486870dee0d641c9808d1db63a9c0a283711e52465471d8f890a9a16b42d9838d0b7e0c341c34145811a3b6c0fa85bd0d4e1bd40a981ad045e3dcc72a814486b300943768c31082e07d41d980190df605041ac80888df7039c0b083738e421c8c38b8e631a7e03ea1acc01901ce0074880869f06e60ddc37e8701001a257c77a83588def375c0128c67077e1e4473091c90fb6314a37ac1f50d4e0ecc0468edb19e200c40aa8b19061a041411785ab0a9e15340c4853c8ddb045408d88fb18611bae08a812711f6314a2ebc1f5004e175c3f8803519e21ba46478dfb0282069432b8c89029e30ec08d8e568caf195c3fa45d78766009c01285d71ae61ba463586d9011a33c481a81cf003a3304048801923ee1bec34f46e983ea005c87e81250dbf1c2c3868e631dea1b46073869f22fe05822ebc39f0bae33c400e91048baf0e7c012802721fe31aa297c6d11985106619c841886c70e7c92b435f8726190c82f8e2924c107ce1b183ab06d20d7c0f943638b7a0ebc1b48f8b09d20d7c1f983ed1de216a472486ab09c23cb429741f38b7a0da40f9836288cf196c2eb41498292119a368c46b1a691af61b490b88d1b105c1bcc541269637d41bc8758883314ec20c4687873e006429d8683876e4404464879082930a340a4466da2321e443cc89db1bde33140938667a242497c81e82a72651199688c86578cae1e4a0eac5bd09d207542d546579cc62062328c799198a1e4438b89db02364b748db8161079a4c6a31fc651071918562168a08898f0ccc3478726817f00a405f84c700a917be1d880290732022c84e8f43114207ec41c876b031637122e8c4291429173e0cf84c1259915162a292f88aab10442284523804a3192243ce8d06fa111214bc663052d11c600a844b8bd605b2216c5d1004e173a18bc19f21a90ae63d28062852f3abc2ca837d23bd086e12f8fb683cb0e3c3ce917a833300946b740bd804a31b201fc0bd007e079407f8d07073e06645f0802519f6039c1db87931cc62dc48588d1e833306647f28cfa8333009468340ff83ca00fc05e8d07073e31340128cfb043603fc5f08093002e1ca46529101003a0eb4041812f1d1103fe6838025210233ea05ec0bd007e079414b82b9033200d407f81e5007e02f414b8009057206641d680351fca04e41ed8f511c260d9c7b284ab09aa41f430680c52746030c8c380cb268636e421641999e8200945eb80e7073e0edc3c98e63008e1e3c3c387911bde398458f8b1b1d723d4464d84b908e2407c0d0819907ce44ba15cc2b9062e00d422580ff86d236ec69580fe88970ae45ec8d0501ce3d4425c8669090d0c5e5ec90bd19e50ae67f28ce51ce633cc08a85ee852f02f401f81e5052e0e7c24f81b51fca2dc430a8bdb1a1e039c22583b6836b00941cf8cf5082215540da8bd6852f02f401f81e51a02127c15c8bd901ce23946798b71052e32740a3811b0cd2256214bc0351652088c095809f1cde0c5c9308d37052e389c163824910390c5e68285b7037a19a42608343136d0ae67f287b7011633cc1f2852310f506d61db878f1fda3c82098c7f50f22398409883cd1e0e498205ec03f057202f40da83170126009431f8c42862f009418b8c428c7f44a43f583091a1a184609d8ed48a4f2f8c3f88bde836b07940da80bc8327009462140bd857200fc00481e5188a02f40c9867f071e2f6459482231ea20f6c164813b193a11945ea8b250836051c08b87c7083e3cb4334419383ca00fc15c80bd01262f646228d010822049487e87070e1a3bd4308833907463c8205ecc45017a420467983e50592149a05ecc451a02104424f80bd06d6064c8968d09167a0e9c29a870710361c4a0c9cc451a02127c0c980bd824a33cc1f280bd0a4f41d464e40bd825a027c4a29405245602f215cc03f03ca195c293863f01260ae231fc09b004a420431f8c4286cb18741b245278cae026c62281230a4e2f6404991b30e1a3bd433286118c2233ca332cbd913d23112293d0810136311409180630e0e1e1c3bb838f19e642ec64e86652012149c68446659d3a341232bc09b0cae0e7c3338665188d199e31f809a8caf026c6808c450c8f1044222463f824649dc03145dd9402019c4414527876647d2227c81f1efd10661d187be878f0eac99b43c5878a0f1c08843c3a21204940d8403f83ca00fc1e1844f0a4e10642ee80250c7e3a746bb463f833e0efc3cb8e7d2372188404844198a4e113c1e18b4b03ca00fc31f8393004a35b45b486471aee0dbc2539195079a2d4c093811b012210646604647833e127c68689bb00a24b9a31fc1e5007e0f0c22785dd873e00942e9d0eb18d5149e22783c303ca00fc1cf802517fe06748f783b6889f0c5c2e9844f0ba617741e1803f16960eb401a863f18460efc3cb86f102723d441ed84b91c26149c80183668c7f00d41d692ab077e1e4c7318527008e037c09c8f5107b60f540628c511c2618342f884ab06cd17765b883c3093e06f429389ba8ba7177484085dd1e1a0f0c04985d28c5706f44dd45dd8bba)) (q (ReplayFast.packedGroup 6 0x2641d08bcb06f108361d084310722115c24f8291101e0ab41db887d1bf61e441068994830f088c05482e9075a00d4218812d05261e048e4903f10da0d9c1b485d7093e13dc2bd8e1304c221f41088e330582180c1a186b9030e03847dc8c2685d30d642188bbd0a1a00d404f82e92796053c44089e50516158c8138c2885d32fcc218858b05d10d6601a878106b202641d084310b16378c5dd458b806a1e0404f83ad2556115c4cf810b06ce11d4944856302960fdc1eb852e8ac70e441d692ab10fa37ec0f8820d04fa081484592b888eb115c1d6803508e90de60488379179d119e2df83c88887158c3c842e9977a30a43238c1e856302443468bce8417431462e84d31ffd08261dd80051fd105160e8867d0b8a110c17441218852182a081c3a11efe001477740a9886202a42c18145006a0eb409086d9072602341f38889039e44a43f5806f06d2083c104820b02060d7c1588101a06a040423380148563162c1588809108e4d940d28cb28b170ac404842918fd60eb401a858a824302a40a2822305220482277ce5106c5118e327863e852302640a282912392088c1d692ab0742118c87f83a118760edc3c885411fda34e2231c1d112e6182c1e6840f215e49fc32a8b2d22310a4604c8223028a0e842c186350862127c1d68035057e0a44231814109de462c1b38369076e267c3c88015128e1c5c04a8eb3236e30ea277c0d91cda05541fb801504be112a231c431093e0afc14883ad006a4aac6fd81ef03e20854106846323160d9c1b49135076e267c2f28791002a0a7c4a389db013a09ac12282df05c2045432a8f5322423222231cdfb03de10c415f83ad006a39b400a84631fce095401a8e6d002a37ec0f783ad042221f42188433133e0edc3c88947096a05b45f2833f0bb2384c3188115030e3d4c6474291875a00d4096878109ee38cc277887d1bf60844326829104aa099481f8215215a2f9443685d906d218c47dc818701c236c215fc3ad006a0e4422b84330ca6195c15ec2bd02aa097c25a80151cda0afc1b34657875a00d4955887d1bf607bc25a8015014239b49e8895d06cd194e0e892ab025a13dc70f887d2116435a31ac1450b060cb22c5c2bd104d0cb61d6803509061fac9a1801509ee209c06c832c89ef04b427b44fb9cda11c41fb41218132048227bc14b09df0eb401a89e50f02175c196d18b06ce0da44cf42bf89ee1d7c53f8fea855b0eb401a8583093e20dc03c891f057a055412f830d129e162c1568948857b099406c8367055b13dc3af86ca84fb20c432782ac824300d4955843109de04fc3a982bf06d2115c436918b012213b44a083f307da048414a899d09021234832903f002a09f405881df054a03c4196868e84fb0d1c1a583850a22143c7968653057a1a3a090c09110da00d43f58dfb03e208541068f3b1c4a0a9413d827d207e00540588120857f13bc15f863501220e8487f83b709f630ea31ac4310ea60eb49558613874225cc30583cd081e3532305c39104de25cc3058fb0857f10c43a9813f075a00d41d08583093e0afc41b880f002a39b41db83670f22251c7a9861300f24d0c48f825f061a13dc3af894f14fe3fac2c4914d1911184e43e894a8baf3ebc70944ef8b0613bc08a810b08ae2d82085c9e5013e00d43c083ad133e474c1b38e13067e0f5c1fb826102962cd408544ef806a1e0423180350f0213bc1acc14f06b237ec2acc5e5215913be01a87810b060eb41d0809f076e1e444a38f5308ea156404884ef079a14ba2acc583075a0e841db8799198a1e446f789db006a4aac23a8559072214bc1e683df07ae10e47ff8af28ab3199c644452fa4622f947928f33018111d612a82531fcd119e1d6803522521fac0f7814b1fcd118e1b4903f10d90afe218849f075a00d44cf83671c2615ec05b80e7112d0a6e1eb8cb484eb0ea44b941458446051404c86d9039e0e849b083930a6a15649998634828b010c1d081450db202347e081cf01221a343bd8cc0828b0514900866518d105160219201074209d4375829b011a3f046eb8144853731ac56e85c3099e48c41e683d707be34a47ff8655109909d68ed8c6b15ba3cba0a2c0910d1a3302054c14504ea0afc57b80a901ce0a6c1c9808d00de1fac08a88248537460c14d438788c61a0a14dd0b1192102a61b483e7070e322c23390b501ce00640548141029e0a6c61e40a990da00d46fd903f041a005445a80a9121d119e08a811b13ca30f21c3c43108d20e7c20887f5093e1e3c40d8f20857f0eb4955822315ee11d41c383911112322c1378359187a105c08d82bf12e50e1e2338dad1b5e325481a86d9072602340378ce1070e44a43f5828d034a0824823883e88eb119c23a88890cae324223ac6571b5d119e1b483e708ae32521f3c86d006a0e4c046919500de40fc3794387992a476c0484359829e22048e4906d1bf509d60a2802504ea31b436c808d1f82073c6bd8d350dd6375c661852f082e2aec146839b21be1e7a13ac145004a2dac5b7801721fa0494385870d128e398c77a8dff0f220d646bd846701ce3d1434f8f03076e0584010801f05de09d477389a086b343f438881251cf6066e1e68167a4623adc2678370828b07d42eb81450fe200d46fd8cf102821ba40b3819b19a610c461c895121250a6e20b86fa8337053c6698c8682cf) (q (ReplayFast.packedGroup 6 0x92e0128027188633ec00b812521f61c3c385870d1bea398c77a81fb8a763bf436841878fea33da0b7c0a9017205240128cfd004a05bc64d83a1076e1e444ed8e6125ba0f348ca926106e212e42678dd519f505be1d080251ab233dc208816f166e33ec29a838682df026c69b812719d105260128cfd074200945388c428217105c0a440d38b260efa064d2bf030e1e0205cc0a903f60e4c08580d310564b8c3f88027075a00d49558223053635642db81bd01722a048b283670a7a3ec42f88f6520fa18340b78151057a032409b829f05c6255c06240c9804e026c0b681d901ce39bc6e280c882df00d41d6836722ca2a040de92e3004e4aac21882231bf616742d3816d09260054252809d0dc209ac6dc83290136076407380c98496198c46e40b982161fc411192ab03f60e4c069882b053606f401385b71ab24b8c1d6803507e60d6c0b7899d20c212347a6909b053e153465483df0bfe41f430682bd00f216ac21686e312ae03248c78137032a02e2125cd1f034a22920b7c0d307e6042c95582231bf641ac0fd8393105600d46ac921d03ee1fac14d87f1004e0eb42db835b017204dc12280c912ae487c32a816f24c212e4302909b081e0efc3c889db1cc210f42af842e82df195414d83cd07be426c20782b4819302ec062801306860f7c7d88ebb096d02e60138431013607640938e6f06be02e40648f38817302e40568ee124c1034e218849f03f60e4c08587f1004e0eb401a92ab0446092c1aa8a8122ca0d9c16b8dfb02de04dc25a80151f264d0c0698b19230e0a5417187df01890a5612480b109aa49820b7c43101360a541c984b503b200547c98e6f015a2c641af816e85af0e4c013859d0b4e00fc35d8f2b05ad0d561258393006a39b400a8355133a03647a681550a9a097c0b64355806a39b400a8393075a37ec0fb84b4849700d43c08671072604ac03985d71c2615ec12a80d907be092c95f42bd8726386c8a281d883f7042c01383ad006a4aac111809322521fac7538141057a4f2c83281fb048a0efc2188791128e0d5472e8f5286ab194461642bd8862127c1df878f0f0e0af41f08ae2857b0d8c57b8c48855f18141a641fb9d56276c4a3809b16a23d4c6268abb1859064662785931891042e085836910da13b4273918b075a00d4111845703220e4c6dd91950a22143c034864316e2109c1c6903f0c9e192400a80af016201cc0ec82e303f64d5c6fd41fb8446054c9368bf106520abc00441918216115c1b4886d09ae462c04991290fd6078c06c90b50bae0efc08a87910f2e251c3ea8f53189e4dbc626410b86aa172c15e83930216064414d8359013604dc0de83bf0f22398421b81fb088610bc29d855b086a113c6e38d20889f039c4068f7e8887172c073889883f70eb401a8f33230e07ec6fd847d20c24f1a21bc5cb129626ec2178437034a348221bc5350ab610d4227442f823632921bcc7eb22520eb401a847d20c210da1acc3bf0f22276c73080f91a3e19946924355857a0644196c3ad2556088c59b89730c16026c1e6840f024e3cfa15ec191075a00d404987eb05360cb42e5888320c20af2196c7eb075a00d495582230c16267415ed37306cd064621883ad093e06441c982bd0b9600fc35d867505ae1d6c910842e85af00fc35d849f0b720abc19991bf05ae39ba15ec43102160644158c22307260eb401a82bd0562063c7f5825f065a29fc43a42bd875a00d415e8dfa865b39b425a8014832310c424f810b01260cb45a8813f106d042e01a810b27963564049410b875a10c41aa83930216172c01f86bb0cea00fc35d84a10d760e4c0958f2b00e60abc8df85b88217042c1aa418fa12a0eb401a92ab03f6094c0c8818e8217434c095810a865b024c1964355806a0eb404984830bf600d43c0818b03f50ac62a485a306ce39b4156d0ad0029063e1b38e6d031d061e0c592e8815302a40c382ad004a0e4c046806f022a1b640e78a9f11120a5c5ff42ad804a2ec4156802703ea2ffc09282b117ce0d545e2841706b24a9c88486990e1a0f346ff87ef256e300c32a85bf06561a945588e9f0dc20e147b2834c86b30ac41aa8bc5004e2ffc49090dc86ab2f9c6f191c9254d0ac60138bff088a3b3c1ba8e66855b2ec409292a906ad08360128bb0830f02a401a81870db20e4c046888919e2073c0378a9f022a040414b8c2907420ac2080c3e706d20e4c046806f0fd600d46788100830f02a40c3820d006a07d46de81410fe2138c013843117562eec20b811b077e1e443cc865113b6331430187ef087a05945df86550622119a106c03503ea36f40a7814b0282009c1d68781041a0ab409682c1a07e175c1b342ad88620ab41be86c708223a3460e42ad855a11143f0873c855b1f8460e420d8f022edc1cf83bb0f1e1e1c42e8362830f02a40c38223041a138c5de420d841a0eb4955843107420ab4160821127c60d6420b835486b302645e74355a5560eb41d082c102062f3c174c44307750b0614d860b03a225cc254840f24fe0f3432a8e2c855b083421882bf042210c49f18bcb020630745e781470356000c8a887190f2a4462108c0991775083610684310ea60eb49558211177a2f445f98417088a30a42668972842310c43a983ad25560e843098099056108361068bd117e60d5460f420d979610c43a9813f041a) (ReplayFast.packedGroup 6 0x2a4111911f0a66071c0f181e48383064c0d5c0270356313475981c1128e49ec68c41ab83563acc4a387910e1e39c47a884b9223507063f88027042106ae3f890cf1895052610680fd0292070478681bd25560eb401a81ab044639d41ed8f5103f6134c2658fdd1d6a3fc40978fe107e218920e0cf0d044608449558093038106ae01282190356310a10ccf0d0432087c47a8c4e843334841bd8c4a842300d41d6841d225617ec2d1836707b63d44256809305ae1faa107c36905a9083605480fd188e009467a820d0fe2343c01388f51a21083607e80a91a260e845388c4683f7172c68f803f0c46069435d8a7d138d06ae1bd8cfc81fb07ec054822301fa06ac1069185004a2aac10e8c0110222ffa106c1fb01fa47541064209804a2ffa0d5c02517f103f607e80a903f643b48f18c1707420f9c4448369182a07ac60940fd83f602a4111820f0356088c104802701fa006c7da8bcf022e431a07ec22303ea37ec0a092ab03e623d47a884b91f6a43ac5e68b3d06ea0ddc1cf8e59022e1c1c386855d1836373477a880b01fa05941538bee841307cc5dc802715de2eea0e0c529075a0e3c20e912b21b60d520d5c22303f602a410782111f6a08640e0835918522f3c1ad8c1d0356106c10441c187b60ea40e092ab12e507067da8c29179e0e840e0421987b62a4c5dd83ad12e60d62108c553042208647a884b91e1a086c08a89cb06ae0e7c60f4219883a0ea42a98f511e1a0862108c2111779083e1078027182a07cc60988f51769083e1078c15182e0e845da835727c64f248e482be841f026460b41fb815207ec10782270446092c0138025230a35b2125d0ed072600948ed8d2d19e2023400e91fb1976006484386c4844f083c8f181fa841f07ec054820f011a387404686d9039e1dec0128d6f1a5a089c65d420f83f6023470e83e706d202347bb91290db2083c080839305220a6c1bc85dc844f0e8493a934a83cb005c0f2814f085236f4007801d021a1a7c08a905283cb089c1bb802504960e3c41581e5052a045408b8b091cea0f6c7a89013056a0dc214ac1410529079620e838f10560ecc6de8ea9001e00cc58e8347069a3acc1b8915d0a3e3cb438785ab079639c423f81e48497009400b83250dbe3d4a113c017044e053c1258dbc844f0ac44b88533083a089a15ac0a11e590ac601283251df10a5607383e283f73cd40fd4227852a0ee20fdc22701520ac415a802501ce0cb400c80e7004e00946358adb15ae160c11181fb18ce0e7c3fa81a1a2021e443c98021003e37bc73181a1008d07ee012838f12e2153456e8b1d0b7a009c63581f5076639d47a884d10a2613d42d5847f077e117c08a81fa856b088c15a81f5076600d43f892ab1bf6334c1b1436587b60e3c211812f059240e21b1c3db0282321c07387f50f3233140b08115202a384c9a1809f22ca13d48c389c30492031215ac1f51bf6050495587f1004e053c15a8c8f004e202c48281a51cad0ad60fa8dfb25561fc401a89710a9a2c7420e838f004e3d4440584d520fa0b5c2ff846521ce2a045f28dc5219e316c64980e70cba2372158c02518ca1fc46698c7e844f02a411382b1056a0f749008025002e35ec0738b3d0e1e1c2c3868e691bea398c77a839b0fa63a9434f801d011205040a78161022e330a15ac2b1056a00940738fef065b2b5463442b5804a31ac04c8c6c85630ac400b802523fe35ba158cc650086320a113c0a904460ac415a8227065a0d6400b8d3a84370eb401a83db1ea2384c10d83671c1e37ea10dc3db1c26405410d836686b70e849bb432d84463c34196822706b34aac1d6803507b63d4475084d309963fc4050801508ea14ba113cf0d25560eb420e912b06b20eb41134359a1b625ca1aac549083a4aac1d6803522521fac2d1836707da12047f8868108b90cb66698c8e856b0ac478682b5065a480475989470f221fd447a8daa865b005c1d6841d225614cc354806085af10741c7848108ba41f47a8421b9ea2086c9a142b58132433c64842b185620ad215fc2bf0b1617d215ac2b505ae48046d282e981ce3f5485842d7856a115c9008da6856b3204073845715aa31fa158cf350132320a14ac791128e39847a98201822a0802125c01d220106860d0912e84030e3c1ed8f51201e11920dac61f06c9040e2328bd504023ad205cc3db1d5902a605480b9020618b42c18527004e2bbc5f0411f860609f2081c0a90172040c5f183a1023e2f0420b81b517c2046c1db84510f2212e482a41b5804a2f5c1968be3004a2f5c22b811f08620ac208fc02517ae047c5f0816fa2321e4473091251baa1af45ef411fa1a6026c28380250cda2f5a081c0a901722f8c5d6816f17c206d45e08417023e040a0dacbe3175a455c04d81b523922f720dac7e1175905be05480b9175a2f8c1d08a9b044600945eb83ad02de2f740da8bc1082e047c6748972836b00945eb83ad1536061e111812082df00945eb8bad17c60e8488c878f0f0e05bc22b83ad006a1e044cf836707c20d8c0a080930fd505be1748bc0817302a405c816f049600940da8c9b0236009c67d8b2107260ecc111818710560a520fdc0190f221e4c3cc8def1cc633140fd4295877e1e444ed8e6125ea2bf20c3c11b19ee061c6bf8596836b009c67d84311ab233dc24f90cf026206d467c865b0b0d))))) (q (q (q (ReplayFast.packedGroup 6 0x34e033807f0f6e02a69808c42812b3c6c1df408f80ce0dac047813101ea026c04780951b4e368405480d281eb023c033836b026203d4047809506b6378a07ac08f00ce0dac07a8131a01610ca07ac09500ce03d47f28c9481eb023c04d809500ce3f9405480d31911023e04d809501ea023c6d393011a21023e271808f01eb019c1b5802f07520d841f68049036a0e441378ebe811f019c04783a91d26135c04d8095192a31341d080f4813701fc0334095812a154c033807f1fca026c0b780a9077600fc87581908137019c03f809501360e84689806700fe3f942718c4e8137019c03f8fe5012a04c40d18c4722321e444a38ecf013647244908c9e834714d4033836b10da135c03f8fe5005e44643c88797128e1f542c781e3159e2ad40a081a31cba018a0d1c7bd185904c6033807f012a344c033807f1fca378c62740f98d7600fa054c06706d621b4877802f0b96145c287834900b502560338fe5012a02a49fa84e31b4502a604a806706d63f94875886d09ae02a464180f5a5da4462054c86d09ae0eec3cb87d525820eec3c787870f2237bc6458ea506a5025607a83a106ee019c1b5802f07520d8402481b5012a138c1f983a9167a3e0c3878da51bea3a040f18acf02a60db204ac0f50742019c047836b005e0ea47498c830346317c81f8015012a03e405440fb9c06315207cc37706ea046c62a8dcd1c0638548db40f58a76019c04783a91d26135c017836b077646c43c887970972251c4ed8e611bde1f541a5855b258203d4734892100c63a0400281e30eba2ad421a8cd681eb0f346418b1525ba317c054d1c91879023e1b5802f07523a4c6dd919524a6016c85380aa80cf4754033406983c60ae2033c06903aa00945d8802503aa023c5fc806701524a9c37c40a983aa00940478bf901ea2aac55381fb00cd023e0ea802515522a9405482a101f62fec3fa87911cc2019c0478e30815300940ea80670152154c5f3804501f103ee07a802503aa019c1df87910a76276c7308def1baa3a040e584b903c60a2c93092b3079a4b745e240f5804a075407d406980d20efc3c88e61224a019a034d2ab075a07540348369177203d41078c1b0fea1e447308131041a304a098c06703aa1fd43c8839f157a2b0407c8131011f196433084111bde39841cf80670152375485484b9067a0cec2aa8e81227e1dc408d81e7011d083e0ea8abf00ce0efc3c889db1cc237bc1078c13163a4bd4930420f83aa019c6ea84b924c20f3496e8ae5179903d60ea80a903fa019c2a98c250b9644643c889db1cc203d40698c1a81eb019c78781d500ce4bd46099261079a03d2034c1d500ce154c03487f10b6e2ee2034c06916e210ca034c1d5015207f4034820f177101a60ea80671b7612e403489cb184901a68c580351d0a36ec695919500d20e4c1d68427071a193c32183ed10da019c05481fd0aa613b4287903f002a02c40578e6f03b20b8c9ab8dfb20c2294210cc38f07ee267488542119ede080a106cb9b00cd08260848c6e8347049c2ca40f980ce0eec3c889db1cc203e2084c5bb007d019e03381d50412009401381d500ce03ee10c8c0080cf075410d821100ce02a401a83ad255601240fe8f0d0b6e308c0cf83bf0f221e5c6f78e7d237202442e38de7257a30a461584c30419019e10d81d5182a08441c980a903fa087461181bd033e08f461480fb183a1fd424f839f0f2e2114409897d261239f48a6806703c614cc0d188fd1bf63d344cd811b02122f3a07dc21b03aa02a4108821d1846067c11e8c29182a00d41df8eb10f221e5c18a89db0e2e37bc73e80910406078c6fd8993156a05045e7811b25ba03ec1e68095026e404a10ec1d5043602a41b487f110da4bbc614421b842207540138457015208642bb8eb1062a2cdc5f94219a60202a2108c0a903aa08445dd803503fa4c0461487850916308a108c02708ae02a40fe85fb03c6084405490eb1772067c984421181520e845de85771c1103fe07f86bb093a16e489186c283cb07f40ed819d0be507569a080a883430ebc0d041c189de1fd20d5c5bd1e9d039609c80e5220d068635285bb0b5105be1d0839f1a35042e29d810a81b300d41d687eb104e03643648f928293045408d89e5186103f61d981f5006a07546fd40a981fa05243168eab01fa02a40a4852717c6009c1cb8be0815303f40a480a917b6068411181ab01fa052431680fd029205bc0d041ab846e2f820d0c0fd02922eb40128bd70342160c0138527206e2f820d0c0fd02922f8c1d090eb1759052607e8149035607040f280e7004a00640138cfb16362c8458f858304224c3c0d083b88423088c0fdcb1d24c212e456c41e58fe2009c2db92ab006a0ecc11181e503f6171c106c13d07260f6c7a88eb91c262c942068a8122ca1a145f284f5002a183404e9179230e255c4cb41fb804e12ea0f2c7f1004e4aac111841d046a2c742a6926120fa4caa0e0c0fd035602a40128cf50fe2334c68741ab829203f40d58025038233f40128b211022087467d41c183824aac786821d01ce2b5468f41c19e1a20446698d208357052407e80a91a2606ac3328d0e8357009467a836908ae36ec68884b91395034e069803e8293052407e820d0356070459e89470f22079498783ba83cb052401380fd041a06ac0e0802519f62cf43878df5071e) (ReplayFast.packedGroup 6 0x1aec08444f785220b5433184f68b1f197433183548b17176c9d545898cc60194741870d06fa37fc771458793763864539457d88460e321e9c3d30f5115e60cf883a8303276c3318181143d15de0cf81ea8ae703b414380548adf20a4434840110cd057644f896502ba23ca2b1c8350931157e24f882c809301244194557886a0cb404b8d1505611556451889b07fe22721eac3db027645e41ea82490ec1151626088ee8a87042c158452f870a153c2a68fb1069914b6085823c8a53390c031424d844607ca086c10d02263b2c12645278a763a3404b4523824a0c5415c4517823604941da451181ce35f2287c9910735143626089248a130e5c08582368a0f467c7d444dd8b061372280c36903f513de2608019034a483a05ec61d01790b4e2a18544817f0b4c05f44ef8766472a0a2c32b0289139e84685ee85670acc48442a793660a9a0dfc469037d138e1c5857c89af2cdc67640b9871e02e212dc25304b50f661ec857289a30e8c7a444cd8762452a263c56f1199131632186888977391c358864b08b912d62c4846e8953134c1ef923081a71a5c069420b8722082a153c7d9247a03120bcc8c111660a9c4584025804a05e224ec0250cd112460129292891700944944475804a1eea233c02521b1117e01289e688a3009495a4351804a0d42227c025161d110e0128b0a886f00945c84435804a3662219c0251b2910be0128b8687e7009455743e7804a2c421f1c02516f1025e012809687bb009463c43bf804a31da1ddc02516b50ee60128b56876f00945d943b5804a30ca1d7c02518f50eae0128b96875300945c943a1804a2e021cfc0251b250e6e0128c0a872f00946b14387804a36321bdc0251b350de60128d0686ef00946844375804a34021b6c025164d0d8e0128b2286c30094594435d804a31c21adc0251b090d660128b7686af00946c14355804a36221a9c0251b010d260128c72867b00946c8433b804a301a196c0251b1d0c960128c0c862700946c342eb804a367216bc0251a050b560128cca857f009466642b1804a333a14bc02516190a560128cc885230094663424b804a334211ec025178d08de0128cb8846b009464e4227804a341210fc025181108760128d8a843700946cb4211804a2e0a107c025171108360128d64841300946af41fb804a2fda0f5c0251ac1079e0128c6283ab00946ae41c1804a33ca0dac02516b906be0128d66834700946024199804a303a0cbc02517b1064e0128c448323009463a416f804a2b82069c67514f5026e1d4841d0719025609d8a0a811f197c263406783c63de2024c93f009e2252012d1d501a60124033809b011e009c04a802502de00a40c8836b225a3b347f28c8f07c232240e087f502821e5c6fd8e7d03c645ba0c8c08f004e034c033809b009200940b78c6b1ae60e4c2ab87f482df33ec7f28c4c817b0fb474a83290dc61b8424080bc81a73b0c0b7910901a505be01280d3011e0ebc02480670136009c0b7836b225a3a4c7f28c8f09ae31340cf83bf0f221e5c4ed8e7d0de246e4284809109720d2c8e483cd25ba30ea0b7c21318d5034e8ea8095804a0124047802700ce034c89680951fca3202069cc6b0a5a35b2017c3ab1d2600bc1b5835d1d9901268ea8048817b44dc6fd404980ce023c06983ab1d2600bc1b58ecd06ba019c04780d3225a0eac74984d71fca05bc0138049017a0644017836b1d9a06d401c92db07e609ac1df87910f2e276c7308e7d1ed22bbc62d91c901da091461c8ddb0ca2065c10841918af231fa0b7c067011e034c8968fe501362bbc625413186261ff2069d1d50262034c1c98067011e155c1df41498766053c811849081a7019c04d816f0a460094047802703220dbc0698c6704120e7c35787f481a7019c0c8836f026205bc29180d3011e00941d9802915ba012496d853b239239dc0a48c31082e31547018e8103c636f48a58141035e016c06f87c281a700940478027008a034a0c8c02515de31a20b7c08f004a2b7402483bf0f2239840b7850118cd05be1c7911f163a14cc7a5917a8263019c04d808f004e084c04d819281f300b45f280ca817b44b404a40a993e21c82047d1d502de02a4033900b013603e404780bd139a04c20b7c0f9011e05bc0c8802501520efc3c889470592451c6614191815205bc03380f9011e00943108c6c82df019c0478e9d00ce026c07c808f012a04c60128cfd1a6a1c946bc40f9804a0e84033808f01f2402c02480a901360bac0988601077e1e5c73e90eb18d22c0462941318092019c1758ea121d62b7207cc09b011e03e4262806681f302a41d0808f1022174a07ac0f9094502a60339081011d02561c78ae6811f023c04a8199004a023c033807f012a4c0467a4095804a019c054808f00fe025404585ef1c3648543d98130812b023c04a84e318d902a60128095011e019c6bd84e318da022c7bb8115052e399469a4095804a02a41d0808f00ce01fc07a8de3012903d603380f5011e01fc05483a1011617bc70d8131817e3ddc08a849f1c363434435856d0aaa1cf418a8cf6812b310c04a8c5281eb023c05483a101ea378c06940f580ce01fc054874881a7314c58a8c6a8153009405483a11bc502a603380d30152022c90a40a980ce023c03f80a881a7023c06983a100ce01fc1da87911bde379c67d81eb19f1)) (q (ReplayFast.packedGroup 6 0x5c87d870d1dea1c3c6fa84910aa6141c0df91a107a21444808828f056215040e64069a1fa39048084047808e01a403d808b06ea0c4c05f835b0a0a1edc0ea847706ad02fe0458313166e0e64273809723f60d4c967829080f70dd40d1804b062501a61ba835d08a22cf2023c0c9017e0de41bb8069008e08d48e4812d093e0b5c0718e650ef6065c03d80e7217a070401a8781207e21b41b383691c260f046d980e881c7472416b812d0a6a064c092880f0301011e1bb811b082e038c7328137032e039c00c80fb038200d4023886d232a40fc0558892808f0da402340fb9da61c1411f40e38326038c20b811b06ee1a6403183cd0e0e3e440e0836b069612e417a40e38326065c00b811e819302fc03480c91cca038c1ee812501f60ac48e4849f031d03ee092843500c61c346ff870f25ba0f34398801b07024b8421984b91ec5038e05f80c900d2399407d91c9093e038c29a818f024a0d240f483a70822076c40a8f78831f04b40ed891481f7399428b80e31f8a0ed420b8535074a0dac07d8de681c716141df40c9817e01a407181371eee063c6ac849f04060e6c192833b0a6a07a41d384111ef2205c03b80c88407080c025820d217a0cb2101c0350f0240fc43683690b960674315418f831e046c11e804b0561063e0c78325086a0ac4073853b0032067420b8203041a0ce40118ed312b21bf44af80f70019080e10183690b9606f44814203806a46546dd886d207e494c055888e831f012c1cd823d0a6a34bc6f38417043e380c39f8c55047e1402071c069017e024c10191c9025a127c2c88837024a0efc1ee83b7069214d407381e90fa2038c42c81e7230e063a101c0930a2e080c19283dd01ce1d5418d83ad0419080e28b8093017e0adc1df83b7076a039c00c819d082e080c0f390ab0e6d080e3f591290282078c0b0874b04050ade28b8093017e0adc1d882d306360e6c11e8f01082e14a438381411f221fac0fd431ba1fa1c2c3868e631dea05840a08083003a24da169c0e70736143c11e821f1e02105c3838f9103f60da485a42b78a2e024c05f849f0922201c15b80e721fa038c38385a3006a0eb40678826856f0e6c19d85350303256c78040bf817e0d8480c837700d22cdc0c981250722006c08f900b0a820194383871103020ec48e4826f046a25d420b823f0381060616b83e9246e070208fc193024a065c04980e721fa1c2c3868e631dea3b4c30040e9893a06f445540e38126157a05fc069166e02fc80580e30bde0f72071c0bf00d2402c1c881250b0a10cc00d900509720d341e6850708760ac48e4832c817f01a459b80bf07ba17cc1db40bf80d22cdc04984a9024a02fc1e683d70b0a182434c83a906360cb42078fff088102fe9188eb7099e0dc401a83ad2556232c89489730bb901a603480e3032602fc1c98379012e03a404587b723f6089c286823481d3065c1bb83790a6a025c3318127003206041de86fd01d23b4c0e040e986f20eb41b485cb0b2612740de835f1391038e05f8069012e038c109809700d202fc071809703b239bc09580e9023b150c21a40e99f961c848f985d70735038e09383bf07ba4ccc29a87cb25963bec6ff83490b8e2aec1458881076902fe03480bf03260e641bb809701c6022c27391fb05ae1afc11a40e3817e01a40c98377032e038c0e080970032008c34f90bd0dfa0b5c6f78d59269608d2071c19701ce025c0938457032e0ddc023c49d12b2011c0a086fd135a37ea05fc097062a01a407180bf07ba402c2f740bf8732022c7aa84e71142127c05f886a81c7025c071832523e6039c3918e6313d610cc22b8deb0419038e04b812701c634bc10f83f309523f6c267923107ae3ffc6f38dd90e7606646ff85c081c7025c8f98fcb0e41032603c80c880d3025c0918069012e038c243837881c7025c031870f0e0e1c347388ef51bfe47cc8e6814101c6184c02280e91ed210d2074c613062a4ccc1cb80e90a462b3a074c787070e0ae4208923707ca12d2071c39b26660c92034c097024617d4034819700520ddc07181c10672458403182350e0e374483b81e3156a0b5a071c36120320eb41c8845712ea09bc1f44069812e048c02e80630e1e1c346fa8ef50c3a04743eb8141072201a46f380e307622b3c08f85d081c7083421b80630e1a3bd418a816901d2038c387876d056e1c1c1968609246e0f3c1e882d3057101a608e80970246018c30e870d1dea1f5c0a083150c3e01a4567461f80ba04fc04b812300c61c3477a8169093e124449890211e1210041fd8944823b187404b812300c61c3c6fa87070bea0c940fd8339023a44c483b823d0516220419d461d812e048c309c0630e1a3bd43eb81411bf6148e0f185228beb017401d80170126017c385870d1cc63bd42fa8ed301ce18060e0936d02c117d600b805f0e1a3bd48f944518e1e37d418981e908a10e961da81e7082e0ce41d2935e8b471ddc3e987130a6a168c1c345f39bce1ce47318d2f17da0644011845703cd04760f49209000604722e0c4cf0b8248c4544884c8bdf34bc0c845dd8906063a2ebd33325924c9227bc4f70479174e0d18aff0331023e1bc8097062a0d6c047837a8b8f0c5433182ba8b73025c34783330b1e1c9a2d1cb55072d16569a691670719164e04b83750cc606f424e8227120e130471488fe8213) (q (ReplayFast.packedGroup 6 0x2cf4294870701ce1e1c02390bb005e07520a2c0050922145c21c879f0f521e1c3888cc522120ed41a490bb2022079c0178046826306c487e412181320cb2042c00f0175011e0d18005004e0e6c09883b70726011c8a2877b0a5a025a023c1a3010a0014013839b02620edc09091e3093e00d43c2821f0676104402381bd093a16dc2608813136e428c1a18e171c262382023c197008e04ac95d8147047904c60d18085000a048401a8785043e009c1cd833b082204c40a0849f024a051429480630d321004383870d0f0e3bd46ff847302ca10f458b8695062219540cc85bf0dc90516092814100ba00d41d980270126408424188530a520f349a182d903b904c66fd81e303ea3a440cb4121804e0e6c19d841103f60ce41d18f210e0e048488483b6824307ec19d83a3004e0e6c19c841121521eb498b81411e421f1429d83931db637547c384b903320424794410b80ca0e8c1f284110e0e1c343c392371bfe4c5c23785370a723ea458b843d05f204c48934085810a0012065cea7076207d42df8ab123ae3dcc0438e9f096208bc83281b309f102160d181210196042c0a28ea7239208f420b83b70ac2009c1cd83f31fb6451c810870f079a37d475283b1010e02140a09065001e14a412290c0828b042c1db809323921584352802707360fcc7ed81f50b7e2ac442f852f0972289c32a8f651309042e1db80270a4e0e6a065c1a31ab208f420b811b072620ac09086a5004e0e6c1d883f31fb6042c04b91db026e065c737814502e61b7416880cb079a0f7c1eb84391d761e9c9db85ae82e7068c7ed83f30762009c1cd8121072620ac6ac823d0216025c8ed8197028a04dc737841702361a940c0824104920b1c12282db030e49848ca84b919c60f242dd8dd5093a05ca0c3c3b1079a0f5c21c8ebb0f4e0e346fa847d1d02078c1878f9483033f6c1f983b1004e0e6c1c9882b1ab208f4085809723b6065c0a281370a76105c08d8181079a0f7c1eb84391d761e9c3d48df512c23a0414581e305c61b4c42f4181a3b60e4c8a2813707e63f6c93080c501863ccc866918701420a7c79682e3093a1b4c4814145826e39bc085841702361a9435d858308d2253c0a2843d25ba2bf432a8637079a1fec8ca8e39030224c437185f919c6248a0c0c2d1019703149d180cb1b7105164a7853b0d761e9c3d48e711bea33144b08e8105160bdc3a7855b0caa051418882d102d209c4491414585c61b943718249048a484a090c0270736068c0cc8121076e356411e87ef0f4e39c49ad4121804e174c1cd411f804e001208ec5e7084e0404495848e8203109c16240ad85c20b94056801480db406c351866a80cf172c01f4047a1d2025a002c047000a0c4c08e80670202019c148808d2252078c189854100fe068c03680971f820a341ad81c90e721cbc179854506ad019e1898067023b010c0ea4067875a00d41ae807f03460c4c08e80e701320d6c3c08457133e0d9c033809703a204b48e4857b1c26127c05b88ba80cf01fc0d182a10246019c8d98141036104761ae807f03460c4c1488099022e0d6c22b835701d306948298f44800b011c074800481f710d4021839681d303a4444808d0ef6023403680970a12010c08e40e9811a01b404b8101024e02343f58141111201fc17980c9021613da064c435057e105c1468f1526950016023800501a6032403d801721fa1c2c7318ed301c7083404c839681a70efc04c83dc8193011c002812500d243f4073870d1dea05840a08dfb03c601a487e870f1bea40f4740843480d301fc1cd80990649001600280b500f6049400b90fd0e16398c76981b50e1a37fc0fe822300fe12a40b383cd07ae141c21c8fff09be02fa002c3ad00d200141ee80e3093e0d24064812d052603a4888839108ae05141d7848b1e56034a074c87d279a06fc1c1838b218a0eba071d2ab075a07f40c340c9812e049c03f83b701ce0f741d6803506920e9c22b8781133e0d9c1f0806702821bba033c0350f02027c35b887d1bf607c40f78be50409001603480c925560eb40fe8223024201fc0928325075a00d424f833b08220e9c2a084570f02267c1b383e100ce05047c29257000a1caa033c6b71bf6205403340c980d2027c95583ad03fa088c00b812501ce43f43868ef502c2050435b887d1bf607c407193cd01920812071c40f089a4ac2064c09f072212a4265827d238102d61ee804303cd01ee03f80fa80d307f4111807f00d20ec406483dd02de0edc28b80e70086079c1c884570c1625cc14d80e300f6082c2458f2b129a02d4475407b872201ec1da40e383fa088c657847d01c5032603f80c901d203ee192804303f503a600b90fd0e161c347318dff1da608dc0cd92dc819301a41d881fd044601fc95580c9047a105c3e6897281934aac0928069076207f411180c903a243f4073870d1dea0584305814110fa167a064d2ab024a01a41d881fd044604fc06484a50b8a039c29481410c16038e35b859e819304940738529122a050435b406980fe127c03483dd076e0ed41a4851701ce051c02181e708ae2a1c0c8407b812e04fc2ca892680d301fc0928069064a08f419d8147074e15047ac8707221101a603d80bf13d201a411b40bf865a010c104407b824a005c87d870d1dea1a7400b90fb0e1e37d443e8dfb03c601ec81e832c80f7) (ReplayFast.packedGroup 6 0x1fc216804903f229642d54049871e0d1c1b78a7d00fe10b4004922f005245ec001800b07f612ec46c804f19d6120c05c80e11e6e06bc125833d022a33fa004c02922f60e3c917800300160024251400b84be0ec420e926302a612645c58ee080130e3c004922f068e0dbc8bd800304be38ec205807f0d7619fc24d800b06120c340248067076602542d9404984c63a82005c38f0936002400186bb04c60d1c1b7840b00fe00a431e8ea100cd00260018251071e0d1c1b7922f22f601fc01480970016002424d83fb009218f403384d30c620154188806d00a615b4181817b19cd01b61c78263081645ec26584d31d6a09441a3836f0c623f84036405584a20e3c1a3836f22f6002424d800b00fe00a4024863d00ce134c318825f037619ec9178e3b00fa015467582fd011602240eb838880ab126c0808055066d01f61c7834706de002c004849b009209448bd807f005218f403384d30c62097c0dd922f0dba0cdc03e80558aee0702024c0090936002c04b838f245e0d1c1b7917b04be38ec1288263081601fc17f8309061a0c1402486d300a6019c1d985810b6612b40ee89dd0c1a13d2029c6d31e4a0152024c03f0cf6134c1ce40098016025c03f84130946054c004400b871e0d1c1b7917b00fe00a435d8333082610b453e84a3146a292402480d080070e3c1a3836f22f601fc014800300161aec1998413085a29f451a8a4900a6031c25180d1a386013c20288d2818f01fc35d863a80a701fc35d8333082628fc024c07f0d760ccc25184850762107452586430c0a159c345400b801601240298d4102a901562b686dd13b9014e1c7834706de45ec1d8841d09362b44895845d095a19dc26a404980160e3c917917b00920ec420e877509362b4408e8763225501260058003012e0e3c1a3836f245e45ec03f83fb018e070418a805302b20122029c097071e48bc03f81c1062a0d1c1b781b522f6102c33d84cb09a615dc75a8465022a034467380551dd2014c478833680ab01fc0148055030a401c2b740d180fe070404582071c0a079a063c38f245e0fec005800301a2031a0bdc04f0345034604b807f062a0b5c6858d410469031e1c7834706de48bc8bd840b00fe00a40638159004e19ec26584d301a201f408090c91dd21b6c197827f1d6a0154232808b022a05ec0c083e505ae2714196418194d6136c11c832c82f7009c21982271f8a0642080c10107ca28e2080c21d065a136c523407da2f6134c265867b071e0d1c1b7807f0ada1b7436b8ba10b1a01f46738051009e0cdc08083e505ae067c10e41019476233c2028a3080fb0e3c1a3802900fa013c0418bd5215a371203ec10100fa063a080c38f0afa0404895415986de0e3c03f802900ce00fc1d98dbd1fa233bc36b8599010615f4895804f0203117c22382aa818f01fc024c0491dd24fdc1974049946628dc1ff840114824864468400b8006025c1c7922f00fe0ccc20981af001600241fd84a3110e0cf2004c07f001200a48e18acf0116078c1d781230571002e03f838f068e0dbc9178a7d085a000c2098333146a29241ff8a39167228fa001c38f068e0dbc03f80030016012421680c7029e142c01f40c78006002c1c7804922f648bc2058155076210741c684ad018e2ce420a83ab1fc21a12063c00302aa10741c792f0809319fc9278cbd02a9002e1c782ed068e0dbc91786bb14fa002c024838f068e0dbc8bd84b9245e102c06386230866083c0f581011d420e7a080c141203e1f143e787870e2205ec8a3821d029e0b52063c4b9004e031c311839e818f188c6ea87cf0e22451c16482d480930e3c917834706de1aec53e807f085a297c03f86bb085a29cc59c8a6d08021362005c07f0d7610b4245818114e6292452f8b391bba29b420088ec80070e3c8bd922f0052000c1d8841d159e0e34256800717160ab2003c3b1083a0e3488684990936169408086b280070e3c1a3836f245e00a41fd8003000e2364027808302763cda003d17314f9000e1c7922f07f6066c1c7922f068e0dbc03f84a30cfe493c04581590092013c35d917b0972102c0c381b10006019c01f83b302ee33bc36b85990556111c89540038366051c0b287210e3e1c5c3c390412176000c003800b0aee031a0d9c3a11d4106c61f38295046e0f9403f84a30d76102c09d8ea1125e1b7401f4187871e01fc251867f249e1aec1a3836f22f6102c014811517aa02240c383e71fba019c0fb9204830f01fc251867f022a2f541c7922f068e493c045815900921aec8bd840b022e05bc0f383491fba0f940a39205007e38f44b1415980fe064c11a8117030d01261c78347009e128c33f86bb05420dbc8bd80490c0645e2024c43100fe01240ac815b12d610144b3415980a2013c0d188dd0aaa22a446b85f705de07fc46281b125c90126028804f034610c403f81b3037a1554453815903fe012446188db088e01f42b686390b9506f6201815b12d106ce0d1840107fe23742aa88af0bee0bbc0ff88c711da06c62b685cb0b42160c3d588de8347068c0d8840107fe22fa0d8c8b7080627da0d1c8b913f610144f9419b894619fc014808302762f520c7c86710e20ffc434418780fe08d416b8cff038106060c9831f075d05ce3838dcd0e1a3bd4387873100363d4425c9045216d0516002814505220d741a98117028e)))) (q (q (ReplayFast.packedGroup 6 0x13e00080970592011a024c51f01e900e61f98001012e011c7ed8ea0804b4aac0da4001804a011c01c8005004e01fc150861703c2000c017922b093e160c02a89ed06de000201cc005004e01fc1098005007212943528027076600a403f80030542006c0f08049009e181c3698dd320ce153c44085a9027e40fc15280b10029013e013807f0542078400d86a500524b6c00183df009e04fc159890d016e4844307827901620c5448c871500b6376c74782270686140a027c0290f02220455a85591061012601492db076601fc1508f09065e3ba436a827704fe016c6ed833f1ca609f407884f3027d00e6002802700fe0a8401c82130542119c0f0813f122900e683c8880804b00941ed8002804b00941cd8039076e048c813828b20b611d201cc025252200941cd853b06ca08f423a8119039637d4387806321da0eda012c365004e0c941ca83f31fb608f408c8025032e4b3c6f3833b1bea0ec420e870f071a039478083b6804b009c03d83ad047a0e5415084750b2a00941db81d3011a212a012c027064a4d2c6fa870f1ded006e091812706b9002e76f913e80131a94084400380a60124001840b005200141d9801b068e0d2c1c28009205601e402b800b00b1002600d8347070a01fc0018005004e46540ed834b0766014c024840b0052013c03e80090b6616bc01790ef237a4b8c01c842d090249b483e845b0502166a004c0490006001400d807d00520d2c0278027081a314403f9195068e0e140ed83b300a600248398ed113da068c24f814f19de4b6c14f802480fb00a403f807903ee3782027ce230bfe23c402d401b80060014024800900520dbc1b5804f0486053c00d404f80fe000c1b7800900920014013861703b60dac03e8079009e020c129825f0036022c22d8b390345022e31986310bb617fc768834d07060e147cb86d710bd020e03e804f009201e403f800306de002400280270c2e076c1b583b300a6102c014804d07f2068c30180c1231e0314050813f01061864318826b0bfa0bfc18282e081070014013807f06de185c0ed836b081600a412b825100360a7c14180ad244217f43678ebb10bd01f603f800306de002400280270c2e076c1b583b3081600a47538483009a01b403e826b01da068a03ec07f04ae0d8410781bb0af101b630c857304d5014e0248009000601fc1868005004e014c1b7836b0036121424686a504260014013807f03b627e44fa840107fe22ec4d98a0280370014013858300fe127c1fd81550eca076c02a80018a7601fc000806d062e0dd41b1836d03820b5c00d819280db0d5c217821103d6064410e801b824a042a000c00100360d740f384d1069101561cb8b41070d014e0018005004e186c205807f23ca076c02980030fd9014e0248003000a186c205805700f20d1c1c28383004e01fc8f281db06960c340048029029e123435586a51c8a43bc028805b1bba2004012c02700fe00a42a384ab158a13543068dc50049014603f8e970312151a024c003000a0024001807f0052009c1d98dbd1fa2076c0fb8049069a0d2c1c1836f06d60134812849f1402078c2d0846d00a501365c584711da101267e8807f004e076c0148dbd03ee0ecc041800317ca0054024836f06d6013c1a08b8b18a2013421685990b420e343738ded092648743698cef015a025c22f813f122205e42008912809b009c03f807d076640941c5907315d211ec706845a809300a400a80491b7a3f4431e83b3004e0024001840b068e016c1c180510fe20154298906b05020a245c590250099015601483b31b7a18f403f85bb0a3a16842528ddd092a0ff42368a0714062784360833c80a30e0c01483b31b7a078c7e8802700fe1034028859d0b42158c6d98053093e11b2029c2d7043a3a441a44051870a0e0c0148dbd0766020c7e8863d004e457c83582810512013402a9024809b01fc07f4049805236f40fb83b3010618f401380090006102c03f804d00a20d1c1a583850a4a01240db827f081a014c036807d8d9a00fa036c347070600a41d980831b7a000c8128347069600240018055804e10341c28029106a169c25584ef20fa0f242524053868e0e0c0148dbd07660024001859d00a620d48124053893e116a024c26b0376002e290915e8013000c205807f04aa099413480050766002c7e78151001206ec0288571069646ec812400980160544132800917ca1df2004c003000a01241b780091bb6014c0058fcf0116009c03f815103b609a412a840b04c2099426681e3076600a41a68383204a0354747806d00aa0454982406d832225fc1df405580c61c3c73e8df51d020de48b7839e80a7000c002800b02a23f3c1d9826504aa014c024836f0c6217642ff816d069a036c1c1902480a73844028834a8017000c002800904ca095403f802f093e014c46c800b1c223d8c0dd400b8006127c002802f00a6002446c804906de002a004c3b3019e0024026804880a7099406d844b07e90126134826504c2095420580f90695002e30191c68013013c067400380064e44001825522f63c948e34003871e0d1c1b7922f22f6102c03f80290006098c00583fb0012012435d805300ce19ec8d34053871e48bc1a3836f22f6097c71d8263081600a41d981f914b216cc1c584ad08ba19dc27a4049871e48bc1a3836f22f6000c12f8e3b0052) (ReplayFast.packedGroup 6 0x29c2b440df829a0cac0fe822306ca00142df81f50d4e0ecc06280ad093e0f2437286a101be06ac270931900ea0d9400285bf03ea1a9c0fe8223076603143148627019a029c03f80ef015a03941e38faf20dd039621580a70bd641fc5af40df86ca00140a080c7004e000406b80db86ae0f0c0c840d785d2034686783be818f07f41118365000a16fc0fa86a707660314056849f00fe023467891e31db63a9c063907f029a034406140d582420e1a068c4e1092e0a1c12c40cf811a4262066c5f11d76139479140c7806601d49e040c584aa09840a58f948147052c05140c39d7a3e52057c025008612fc1d44083804a010c1d4402d824e005c2c440298cbe196c0484003815a0ec4214814f1d5208ec016838f0052000c05780c30126200c3e081350105030e96a92c30b62480a057c14f076205dc0998088805b356405780ad029e05dc0c9802d03c6064400081a7017b070c7a340af88520524056814f00ba05dc0fc802d00ae024c7e788030fd61f0476883710bce213c165883080af00ec000402d804e02b40a78177085205241d88ea90476015c01684a50e3900b60fc83b1001216ec314862720d63f3c06683ef01263aec1b785a90a3200b202bc0ad029e05dc21481490fe22e2c4dc8113016207dc0fc83b11d5208ec0578b4d094a16ec37081071d960cbc13b80571ca60302058c2cf1fad02be2148149029e0ec423f871c815b10a40a783b100fe4a04056800f006a00c4089800503ea05247688e530bce02c41b885bd01720c1c05740b98b5e16ac1c28513069902c694080ad006200d4214800502923b442f585db1ca602c41a387f3069502c694080ad006200d4214800502923b442f381f51ca6003c2de8347070a16d4057c14f0852044c1d88ea9047606b40868830815b2ad40fa800481574624060409f82ae0572010c05d0076079200fc0170d3e3d14010801f03520bc204ec31509724b3204ac1a713d63c14103408b88c60a7a043c6431bf1020e13e814d0606021a040d23b21f901f608a89e50a2d01ee2f580a123d101b66e982af0d2101a64ee82e1012d018e0028cbd0b91016e17d82c304f901660a992ac80af11247844037804e001409c8027000a0e647378ce5006e49841a384cb09a6133c2ba8371006a232c0814037804e00da02ac02709ae0012029c19705ae3df40e04051a43a424414f404f8a26138a01cd2dd0f424042017c0e7216500ae30c861b0bbe292c1d5402987b20e3c2a6857c800300ac01c8001012e013c0138e6500060f6c1eb807f03b600a424f8349005e2d140f34029804e00e400080971cca0efc29d800307b60f7c0148e8507ae05bc75d835d079a47241da92dd0f4e39c46fa8f871d020ebc0f1885f0b7637542608190809f00dc001404789ca0682015c039000600ac01bc3db000900ae01c8003079a000404b83db008e472401583e3110a0f9a015c0470072000c1ef83d707b60ecc02e80291d0a01fc00080971d7600ac7d8842710561aac19f80d7006e094c076804f00b6388c02880790b66101c2d790ef017a10b2028c25509324d9c24a85e3017a129201bc3b300523a140018fb110560cfc06b803703ee01e4835816d0ef900de00180291d0a3ec4415833f0d560f7c1eb8ebb25b60ecc03f81770b66133401b84eb0ea20634055805a805700e4001802707be00a474283d71d76000404b804723924b6c1ed83b300ba17940158015016202bc04e805500a6419483584f11d2612dc028819480a7000404b803900520174013800307b60f7c02391c90bca00ac00a80b1015e4b6c03f81db053e014a02ac07f159e487483581db00a70b7c17383290d1100ae2f280390006009c1ef80291d0a0f5c75d804725b60f6c1d9805d00fe000404b8013095e12cc0b581db1d26014c5678055226603ac015805706de068425384a50c5e2d3c185852a80af000c1e6802900fe060c02d833f071a103c23c902113fa0d5a02ac003004e0f6c1d983cd005201fc12a9141009e394c08a9025081e1a641ba835b05460d5a029c3b31d2601fc01381db00060f7c0148e8507ae3aec96d815120ca394c076804f0a8e01e4428806d1046100c42b404f86de39da023c03900060f5c1ed83b300ba00a474283cd0002025c01783f5028a04b404f87810526090c8a0804700923af40b58fb08093099c9fe404780521e0404f8e85011200ac2a585e1215900e60008097008e01244eb83b700720cec1ed8365047a05cc59e40398072000404b804707e63f6c027880b06e100e602380390092000404b89d700d20e3c0fe83f31fb609340298b1d105604ec7a88f2d07aa0294050904c80a707ec02380490002025c4eb83b706760f9483a82c90479013e73a80468093065c0298199063e01241db8093008e000404b804f00c61c3c3868e7d1dea496c8d4816503c6037c0a0808102760f6c65b405380920edc023838f0002025c33f804f00c604ec1ed836517d208f40b9833a809f01241db8047022e0d9411e4049808e0f6c01c8001012e011c09e838f07e63f6c9309195009e014c35d867f22e611945ea8be91c26108420f8049007e0dc4033803506ce459477f85f11bf618347d2917880a700e40238001012e04f41c781970736066418f805308c22ccc2324053a4c2011c09e8e6f07e63f6c32a867305b6173c06182b5043d)) (q (ReplayFast.packedGroup 6 0x25c065801b000201241bd8351043646642a24049811a0ec412d80af03fa088c02c8fcf04d607d40208cf1001e032c8f18edb00fe0e4c20383b11ee201b47948e3b081a16b491a8ebb0bfe091c1ef80ab0d850106046807f1f92073c9334033806600040f38007077e006c1da801901ce008c19c8ed30dfa1c04006cdef001a3bd489f80f701e60582019c00701a607f4111800103e603440c8402d84aa410a003c1fd006e05bc1118007075e00b408f839509fe05fa016c037000e0ebc01380050692171400d83b502de0f7435f8551012d001e013803700360ed40b783dd000e0d241d3869726921eb438b9345012e07445318004800f001c0a08027006e006c1da816f00020014073802d0b86154422f8097051a0c640548162805b001c0a980270d7600dc05a83ad000a0e5413786b302fe152400d808b00fe0004073841d006a0644245802d00e2131c2b280690fb208cc99183670ebe36d479981a5115d00b601b80270d76122c03f800101ce00141ca817f000e02d4016875f04a63ccc31988ec805b00dc2458191006a0eb40008367090206942c340078d76009c0fe8037016a0eb40b782231bf621f43f586b703e208540168005072a05fc003826f0a920fb4359837f01663834051402d8d76012200dc365023e375c0198097018e000400d804106aa00b41d74041818e00cc04b80410036163c3478319094a290c1128a74803700cc04b8dd70036031c00083bf06f60d6c00b805b00be104438783870eda01aa020c033018e1a3c04b804106f60d6c32f902c8083031c25280c70066025c2c789ce8067269401980410322015401383bf00df433c000405580aa275c00240498692128c0df403386ca01f403781f50082031c03f91c90942012401980a700ea21da053c12d23920ecc9e68e3307060e2c71b85b31c763ca2024c0c723920a4c03782430d6a01f40fa83b3008207f4111807f06e21e040248ac5097a16ca03ec06f025a07f411181f507664aac0628035156a01fc160878080df017402ac041018e001409a80ad00aa172403e80d5094613742198623054e29ca02ac005015a031c322404180aa010403780a70b86000405680bf019e02c407140a7808201bc0538055018e000405684a3017e033c0df80e5016327a406940a7818e03c417540a394960384229808680fb031c07582ea80e3085c112912880df01bc1b4918a80df015406380ad094601bc2e1887d02960fdc7d785db0bce01c43458135043101be0568e6d018e128c1d68041010601540fe822300fa07c4053807101460fdc27080b100f2030c88783c500de4e2411840c3825e0152058c4230162044a051c4230296028c058c0b10d25029e73684231f5e052c0518693026a116413e407d815a39b41d68041010601540fe8223018a37ec1fb8faf029a138403e84ed0afe030c05380708187445402a40a78bce176c063868b00de466a03ec36910d901c606380ad09464e3a037c5e70bb61a2c735898c8083031c0fa85bd008200d42748dfb078e382c2d5404180aa416c03885bd03ea031c02a8423015a01bc020887900024e2425180e1018501c62de81f50766031c02a8423015a01bc02085af0a9e0e142d586a7004e07f411185fd0a323aec34580a7026a26346918e6b0451010671b804108a901be05681f50b7a0ecc02a80c700fa035c03780ad076601540638071193225bc128939504fa416a06bc0ad00aa21e4063800101870cf41d789e9035d01be05681f50b7a1a9c1d98055018e07f4111806f01ae15f42a78d4b0b5613ac07682fb10620c9c06140eda0b6015206bc0ad03ea16f41d98055018e01f61c285af1c6e416a038c0c7094501be2de80c709461b0a02ac0ad00a901ae03e814f012e174418c865f2675015602a800480b7005c09488d509120dea02ac05501ae031c25081fd04460ecc01381f50b7a1a9c062833100b616ac2d784eb070a01bc128832704ee01ac347809704fa45f43bf406f818e07f41118ebd04d60c8c17d92b9021d01ae0638251064e09dc347809704fa097202dc1fd044607d42de86a7004e031c6a58e37060203b41938277012e016c110825c80b707d42de86a703be08aa02ac0d7018e07f41118055011a00141d981f50b7a1a9c67880711d4e03148318331001e073c8df937d012e016c71b90f700d6044202dc3b3094216bc1c2806f00b61dfa078c043035d03b632481fd04460ecc79186ad09d6030a075c09906f5039606381af037e038a06bc0c7094207f4111807f000a0ecc0fa85bd0d4e031406b80e50d3623a2072c0e70001035e0fe8223000a16f40fa86a70766031401380c7094201fc00080d706aa0cf420880e7018e009c1bd81fd044616f40fa86a70766031427e807f14e623a48c380ef04f606ac510808d131611141d740d78d8603842c591230c820fdc8c386890c0e2362063c0ad06ca001424f85bf018e035c01381df1401037e1d986a10a9e16ba06bc0d706ca00141d981f5015a07f411185bf0d4e031419582a10b06127c35d8a3f142e0bbc03f81fd01be07b43a0877302b60c84474826d01dd037e03f817d1376125c0ad88e881af035c0568365000a16fc24f896c81af00041b280c70282037c06d8005004e035a06fc0df0cf219bc0a681fd04460d9400285bf03ea1a9c1d980c509c24c6406682cd05ba) (q (ReplayFast.packedGroup 6 0x17b2005c0970016232c0008007004a0e4c002800f24c232a41e683d72136103c0098011062a0034331812707a610fa009c007004a0f5c002909b081e0f3401a80970082010c3318127087e039c3d1878908120f848b28fb1250a20ac01980390079003e04b800f0082010c09380170ed22e54019400f8972025c000800f00230d6c1f5839e801f0c540008053001b0d5c07380948017000400381eb004e07541cb81a70cc60e4c04e8f28800f007c005801b006e010c000802300760ce41a7801901ce001c7698d590dfa1c04006803280170d3c00880010076002c1c98f290972008c030800e802301f4005800507660e4c01b800100760d3c032801d026e01cc2c88009094a00a401585d90bca153427284c9098a498425b8013002205ac0188045016e17a48c382e300a2356487b8233217a0cf2022c3b3013e02ec03c82450b66419414c403180b60b446dc80ba805701f4005803707260d3c00280010076007409b8591001200a4252807300ca0ecc01580310c86153c1498463071a192c02283cd0096013402c80470506067414e404d85c63f8c119404b80020d5412580390679011e02d807105a236dc0778085011101168ca92610a3e013a018c02b0b2214f47d8853f232a384c050851f0a26138c1e5402b8b220e4c4158fb10a7e0294050904e8053129400283b304ae098c2ea86190c360eac01884c50465002601b806500ea16ec0048047009a037403c86a6803b01f40058005072600dc1a78097008a00a418a8e6f022a04ac015804b00ea16ec004882b00da007402680478a9a011a026c393105600dc03283b31f6214fc8ca80b9084a02947f0807703ee0132025c06900d500ae1ac829708d62d2a00ec05d0055002e000801f0016012c1ee400b800200ec0248ea700fa047c0ce800b10760074142919c80fb3d4425c800100462c4a007c019001d01ee01b861680a7049c33191f3143e1c82003c00700a50026003800880cf001c0334075800e0422038c0071c9901ae003808e80d3001c2dc4065800e0af2031c0070c2900fe003803e80c3001c24e405f800e397202ec0072191016e0038e5a80b3001c4a94055800e17ea024c0070125010e00383788083001c1ba403d800e0b5a019c007046900c60038334805b001c1134029800e0762013c0070381007600381b88037001c0c94017882e00b2007cf8f17d9002e0ed8007800e009c0058083076200140fe8223068a01fc13a81668017001c013800b1fde0012005c007004e001400592ab006a0eb40fe822300363d441ed84a909963ad47f88fe100f60fc4129825f03de43d2005c07f06e2001c0138e750009001e014800b000e00c4000801700ba00cc08b805f0e1e37d400780050242038c20e83b1225614cc77e800101ce001c00b811700be1c3477a8040801f001c01881f50002005c019811700be1c3477a870b1cc61c3c6fa805d013200a400581fd0446039c021820907760ee400781d5071e447c29981c7204e0a3404b84c3035e14a40b4814102860c746de8de9003a05f401e400f801608240fa8007006201fc0008017022e017c3868dff004a07f411187ef035e43940078e9f079a0dc47604043800e000400b8033022e017c3868ef501ce07d4020d0511bf500ce018800700ba0264014800b00360a54158823701fa01bc16a4029800e007e3aa8000801f16f40fa80df15623a7c27283850a5e3ec471f400b808200c4003805d0036002c11b809905621fc40008007002e01843878731001d002e00f800b0061007e00d8031000e0004234801706fa103c014801f046e2d543bc89471cc20804032401f803600c4003800106fa110c227801703fa00cc2c187f1003e0b52019c01b0062001c02e80990561007e030870f0e1637d4731801e806300cc0028043070e1074018838f013601fc00080e703fa088c95583ad0536202c7a883db1e1a0244256839f010e1174031849b06f629f4311831911da1ed4524404380360afc020c007022e000400b841b0b2e051c1b94033800e006c15f8031022e1fc41cf800101d2001a018c001000e005c018839700464a92018c01b057d00a6248835308360a42007c01b0002012415f400b88320002003c01b00fe001c0078033011a00a487691db012e119c02c85bf0b7a3b6c2c7814100aa13dc1468319001500a60468e1d00360afc046835b0236105c8ed809700820a341d985bf21be0dec3b3802927b9003e003800f006500b6331853b051a25843e787a90aba173421f400f811a006c00780d900b6003c057808d03fa088c00d804301f60afc1d98edb19e23a9c016803104d608b408281cf0a66025c146815f2689010e02d800f011a006c0348e1b039e025c2ab804300d501a600780af011a07f4111801b00fe01a2035cd15046d016e00780af011a07f4111801b00fe016c05f806983ea3b6c6788ea7005a00c41358b19061a08bc2d58e210a2a146c6dd405b811a006c06c400f801e01660468e1d000901262a282d48083023400d80fb057e1fac08c8141019238741ad400f811a0ec412d80af03fa088c02c8fcf04d607d4020801b019633c402481ab26fa4624154800f21da1a3c12780c107be0f5c066400b80160aea02ac37b06a2092c08c913f0e76387438c8f6d06a9012604683b104b602bc0fe822300b23f3c13581f50082) (ReplayFast.packedGroup 4 0xb000e009c00181e70dfe0002001c0070016009c00082730016001c01b83970a76000c0138001209200140ea8009033a06bc95e92c91f0d002e00187f11e1a0012001c00d0022001c00181eb004e075404080008007003c00680110016001400180010076012402a87eb03c605040098e0701b5004e020805f0261003e02b8013006a0eb4007800d001601243f591290906018c9a186bb002a019c01f818b038a167412a84fb06cd004e00780110016001c01380010076012401040118016064400d800703ce000401d81a7009244a40f180bc801f047c006c00d000e009c8408f510972002c00d80611b910036000803b1e3e00340058001007601241d6803509061fac0038025001e004478580968023232c4058610801f00040c891ed1d6500360ce80008017002c7a0800100323d4403084b9005d002e08f807b00020184005802d008613042b5400b80f6002c09b8061072600040038025001a0e5c5a5839f075a00d400c800501ce3d1c37e87030e021cb473e879b02ea05c495e84b904820dec93083cd07ae10241f0820722ca0c447d88e9508c60b8a006c001001a0d5c26088ef0e621c0c7a3400d80f6002c03082a1000201bc29d801901ce3d1437e87030e02398439692e10f363e1c0b884b91316)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36560 : (runProg 6 (evenMask 217) (s36560,get4 s36560 0) p36560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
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
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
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
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h18 h21 h22 h36 h38 h44 h48 h56 h71 h74 h80 h82 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s36560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R (R Z5490 u22 22) u48 48) u56 56),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u44 Z2227 44),Z6854,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R (R Z4884 u8 8) u48 48),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1426 91),(R Z5857 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,Z7024,Z2415,Z2415⟩,Z3201⟩,⟨⟨Z645,Z5083,Z645,Z645⟩,⟨(R u91 Z1586 91),Z6095,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2651,(R Z7661 u104 104),Z2651,Z2651⟩,Z3355⟩,⟨⟨(R u27 Z954 27),(R Z5322 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),(R Z6612 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2805,(R Z7803 u104 104),Z2805,Z2805⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4735 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1241,(R (R Z5634 u48 48) u56 56),Z1241,Z1241⟩,⟨(R u101 Z2310 101),Z6877,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3052⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4933 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1500,Z5987,Z1500,Z1500⟩,⟨(R (R Z2485 u80 80) u104 104),Z7338,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3239⟩,⟨⟨Z681,(R Z5111 u56 56),Z681,Z681⟩,⟨Z1628,Z6460,Z1628,Z1628⟩,⟨Z2686,Z7683,Z2686,Z2686⟩,Z3470⟩,⟨⟨(R u18 Z1003 18),Z5365,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u37 Z1961 37),Z6682,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2841,Z7834,Z2841,Z2841⟩,Z3743⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4788 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1307,(R Z5735 u48 48),Z1307,Z1307⟩,⟨(R (R Z2355 u38 38) u48 48),Z6971,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4964 u22 22),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1527,Z6015,Z1527,Z1527⟩,⟨(R u18 Z2554 18),Z7367,(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3271⟩,⟨⟨Z724,(R (R Z5150 u36 36) u48 48),Z724,Z724⟩,⟨(R u98 Z1750 98),(R Z6501 u104 104),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7710 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3536⟩,⟨⟨(R Z1041 u82 82),(R Z5402 u48 48),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u121 Z2093 121),Z6767,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2896,Z3795⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4838 u8 8),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1388 91),(R Z5817 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2378,Z6991,Z2378,Z2378⟩,Z3175⟩,⟨⟨(R u16 Z570 16),(R Z5029 u48 48),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1548,(R Z6072 u104 104),Z1548,Z1548⟩,⟨Z2616,Z7395,Z2616,Z2616⟩,Z3312⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),(R Z5243 u56 56),(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R Z1813 u97 97),Z6582,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2780,(R Z7772 u104 104),Z2780,Z2780⟩,Z3589⟩,⟨⟨(R Z1147 u82 82),(R (R Z5457 u22 22) u48 48),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2170,Z6826,Z2170,Z2170⟩,(R u121 Z2936 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4035 u8 8) u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1228,(R Z5494 u22 22),Z1228,Z1228⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R Z6859 u104 104),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R (R Z4888 u8 8) u48 48),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1430 91),(R Z5870 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,Z7028,Z2421,Z2421⟩,Z3205⟩,⟨⟨Z660,(R Z5089 u22 22),Z660,Z660⟩,⟨(R u91 Z1596 91),Z6260,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7665 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3373⟩,⟨⟨(R u91 Z971 91),Z5334,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1896 101),(R Z6616 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2821,(R Z7807 u104 104),Z2821,Z2821⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4740 u8 8),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1249,(R Z5659 u56 56),Z1249,Z1249⟩,⟨(R u101 Z2317 101),Z6881,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3096⟩,⟨⟨(R u74 Z486 74),Z4944,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1506,Z5995,Z1506,Z1506⟩,⟨(R u57 Z2499 57),Z7342,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3247⟩,⟨⟨Z691,(R Z5134 u56 56),Z691,Z691⟩,⟨Z1645,(R Z6464 u104 104),Z1645,Z1645⟩,⟨Z2690,Z7687,Z2690,Z2690⟩,Z3475⟩,⟨⟨Z1009,(R Z5374 u36 36),Z1009,Z1009⟩,⟨(R u101 Z1995 101),Z6702,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2853,Z7843,Z2853,Z2853⟩,Z3749⟩⟩,⟨⟨⟨Z172,(R Z4797 u8 8),Z172,Z172⟩,⟨(R u74 Z1352 74),(R Z5747 u56 56),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2361,Z6977,Z2361,Z2361⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z528 27),Z4979,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1533,Z6022,Z1533,Z1533⟩,⟨(R u98 Z2570 98),(R Z7372 u104 104),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3293⟩,⟨⟨(R Z750 u7 7),(R Z5173 u48 48),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6521,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u101 Z2732 101),Z7721,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3547⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5413 u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u121 Z2109 121),Z6773,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2906 u104 104),Z3813⟩⟩,⟨⟨⟨Z289,(R Z4851 u8 8),Z289,Z289⟩,⟨(R u91 Z1392 91),(R Z5822 u48 48),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,Z7005,Z2382,Z2382⟩,Z3184⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z5038 u48 48) u56 56),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1552,Z6083,Z1552,Z1552⟩,⟨Z2626,Z7638,Z2626,Z2626⟩,Z3316⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z5282,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨(R u98 Z1847 98),Z6592,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2786,Z7782,Z2786,Z2786⟩,Z3599⟩,⟨⟨(R u21 Z1152 21),(R Z5462 u22 22),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2179 44),(R Z6831 u104 104),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2941 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4175 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1233,(R (R Z5505 u22 22) u56 56),Z1233,Z1233⟩,⟨(R u37 Z2278 37),Z6869,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z391,Z4910,Z391,Z391⟩,⟨Z1476,Z5955,Z1476,Z1476⟩,⟨Z2430,Z7032,Z2430,Z2430⟩,Z3209⟩,⟨⟨(R Z669 u69 69),(R Z5093 u22 22),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1606,(R Z6264 u104 104),Z1606,Z1606⟩,⟨Z2675,Z7675,Z2675,Z2675⟩,Z3380⟩,⟨⟨(R u91 Z980 91),Z5339,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z6623 u104 104),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R Z2830 u56 56),(R Z7811 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4757 u8 8),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1253,Z5717,Z1253,Z1253⟩,⟨Z2329,Z6923,Z2329,Z2329⟩,(R Z3102 u108 108)⟩,⟨⟨(R u74 Z495 74),(R Z4954 u22 22),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1513,Z6005,Z1513,Z1513⟩,⟨(R u121 Z2525 121),Z7348,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3258⟩,⟨⟨Z705,(R Z5141 u48 48),Z705,Z705⟩,⟨(R Z1655 u80 80),Z6484,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2698,Z7701,Z2698,Z2698⟩,Z3495⟩,⟨⟨Z1032,(R Z5386 u56 56),Z1032,Z1032⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6722,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2857,Z7850,Z2857,Z2857⟩,Z3754⟩⟩,⟨⟨⟨Z186,(R (R Z4805 u8 8) u22 22),Z186,Z186⟩,⟨(R u91 Z1379 91),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,Z6981,Z2368,Z2368⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z548 91),(R Z5005 u48 48),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1537,Z6040,Z1537,Z1537⟩,⟨(R u98 Z2581 98),(R Z7376 u104 104),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3303⟩,⟨⟨(R u71 Z768 71),Z5178,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1782,Z6530,Z1782,Z1782⟩,⟨(R Z2748 u85 85),Z7725,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3564⟩,⟨⟨Z1136,(R (R Z5433 u22 22) u36 36),Z1136,Z1136⟩,⟨(R u44 Z2129 44),Z6777,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R Z2911 u104 104),Z3820⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4856 u8 8),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u27 Z1397 27),(R Z5844 u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2404 u48 48),(R Z7010 u104 104),(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3193⟩,⟨⟨Z618,Z5055,Z618,Z618⟩,⟨(R u27 Z1564 27),Z6087,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2633,Z7642,Z2633,Z2633⟩,Z3326⟩,⟨⟨(R (R u18 (R Z904 u17 17) 18) u22 22),(R Z5308 u56 56),(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6596,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2794,Z7787,Z2794,Z2794⟩,Z3613⟩,⟨⟨(R u71 Z1182 71),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2211,Z6836,Z2211,Z2211⟩,(R u121 Z2945 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4539 u56 56),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1237,Z5587,Z1237,Z1237⟩,⟨(R u37 Z2287 37),Z6873,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u1 Z424 1),(R Z4917 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1496,Z5982,Z1496,Z1496⟩,⟨Z2434,Z7332,Z2434,Z2434⟩,Z3232⟩,⟨⟨(R u16 Z674 16),(R Z5099 u22 22),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u16 Z1622 16),Z6452,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2682,Z7679,Z2682,Z2682⟩,Z3446⟩,⟨⟨(R u18 Z992 18),(R Z5353 u36 36),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1941 101),Z6660,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2836,(R Z7815 u104 104),Z2836,Z2836⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4764 u8 8) u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5728 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6928,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u74 Z504 74),(R Z4958 u22 22),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1522 u22 22),Z6010,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2541,(R Z7362 u104 104),Z2541,Z2541⟩,Z3263⟩,⟨⟨(R u74 Z715 74),Z5145,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6492,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2708 37),(R Z7706 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3521⟩,⟨⟨(R Z1036 u82 82),(R Z5398 u48 48),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6727,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z2889,Z3786⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4819 u8 8) u48 48),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u91 Z1383 91),(R Z5789 u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2373,Z6987,Z2373,Z2373⟩,Z3166⟩,⟨⟨(R u91 Z557 91),(R Z5022 u48 48),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1543,Z6066,Z1543,Z1543⟩,⟨Z2597,Z7388,Z2597,Z2597⟩,Z3308⟩,⟨⟨(R u16 Z780 16),(R Z5187 u56 56),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1789 u36 36),(R Z6570 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7731,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3574⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z5447 u22 22) u48 48),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u98 Z2160 98),(R Z6821 u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2932 121),Z3833⟩⟩,⟨⟨⟨(R u71 Z334 71),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1422 91),(R Z5850 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2409,(R Z7014 u104 104),Z2409,Z2409⟩,Z3197⟩,⟨⟨Z634,Z5077,Z634,Z634⟩,⟨(R u27 Z1572 27),Z6091,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2644,Z7656,Z2644,Z2644⟩,Z3341⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u22 22),(R Z5316 u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R u37 Z1882 37),(R Z6608 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2801,Z7792,Z2801,Z2801⟩,Z3644⟩,⟨⟨(R u71 Z1194 71),(R (R Z5481 u22 22) u48 48),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2220 u108 108),Z6850,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2953 57),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3888,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z5491 u22 22) u48 48),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u44 Z2233 44),Z6855,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R (R (R Z4885 u8 8) u48 48) u56 56),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u91 Z1427 91),(R Z5858 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2416,Z7025,Z2416,Z2416⟩,Z3202⟩,⟨⟨Z647,(R Z5084 u56 56),Z647,Z647⟩,⟨(R u91 Z1590 91),Z6096,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2656,(R Z7662 u104 104),Z2656,Z2656⟩,Z3357⟩,⟨⟨(R u91 Z964 91),(R (R Z5323 u22 22) u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1891 101),(R Z6613 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2806,(R Z7804 u104 104),Z2806,Z2806⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4736 u8 8) u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1243,(R Z5636 u48 48),Z1243,Z1243⟩,⟨(R u101 Z2311 101),Z6878,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u65 Z443 65),Z4934,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1501,Z5988,Z1501,Z1501⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z7339,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3241⟩,⟨⟨(R u16 Z685 16),(R Z5120 u48 48),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1634,(R Z6461 u104 104),Z1634,Z1634⟩,⟨Z2687,Z7684,Z2687,Z2687⟩,Z3471⟩,⟨⟨(R u18 Z1004 18),(R Z5366 u48 48),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u37 Z1969 37),Z6692,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2845,Z7835,Z2845,Z2845⟩,Z3745⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4789 u8 8) u36 36),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1330 u10 10),(R Z5736 u48 48),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2356,Z6973,Z2356,Z2356⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4970,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1529,Z6016,Z1529,Z1529⟩,⟨(R u18 Z2556 18),Z7368,(R u18 Z2556 18),(R u18 Z2556 18)⟩,Z3277⟩,⟨⟨(R u16 Z725 16),(R Z5154 u36 36),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u98 Z1752 98),(R Z6502 u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7711 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3539⟩,⟨⟨(R u21 Z1057 21),(R Z5404 u56 56),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u121 Z2096 121),Z6768,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2898,Z3799⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4842 u8 8) u48 48),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1389 91),(R Z5818 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2379,(R Z7001 u104 104),Z2379,Z2379⟩,Z3178⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z5032 u56 56),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1549,Z6078,Z1549,Z1549⟩,⟨Z2619,Z7634,Z2619,Z2619⟩,Z3313⟩,⟨⟨(R (R u16 Z800 16) u48 48),Z5260,(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨(R Z1814 u97 97),Z6584,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2781,(R Z7773 u104 104),Z2781,Z2781⟩,Z3593⟩,⟨⟨Z1148,(R Z5458 u22 22),Z1148,Z1148⟩,⟨(R u44 Z2172 44),Z6827,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2938 121),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4095 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1229,(R Z5496 u22 22),Z1229,Z1229⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R Z6860 u104 104),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u71 Z380 71),(R (R Z4898 u8 8) u56 56),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1447,(R Z5871 u56 56),Z1447,Z1447⟩,⟨Z2424,Z7029,Z2424,Z2424⟩,Z3206⟩,⟨⟨(R Z665 u69 69),(R Z5090 u22 22),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1597 91),(R Z6261 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7666 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3375⟩,⟨⟨(R u91 Z973 91),Z5335,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1901 101),(R Z6618 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R Z7808 u104 104),Z2824,Z2824⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4741 u8 8) u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1250,(R (R Z5689 u48 48) u56 56),Z1250,Z1250⟩,⟨(R u101 Z2320 101),Z6882,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u74 Z489 74),(R Z4945 u48 48),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1507,Z5996,Z1507,Z1507⟩,⟨(R u121 Z2516 121),Z7344,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3251⟩,⟨⟨(R u74 Z702 74),Z5136,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1647,Z6472,Z1647,Z1647⟩,⟨Z2694,(R Z7697 u104 104),Z2694,Z2694⟩,Z3488⟩,⟨⟨Z1021,(R (R Z5375 u36 36) u48 48),Z1021,Z1021⟩,⟨(R u101 Z1996 101),Z6715,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2854,Z7844,Z2854,Z2854⟩,Z3750⟩⟩,⟨⟨⟨Z174,(R (R Z4801 u8 8) u22 22),Z174,Z174⟩,⟨(R Z1355 u82 82),(R Z5748 u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2362,Z6978,Z2362,Z2362⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z541 91),Z4996,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1534,Z6024,Z1534,Z1534⟩,⟨(R u98 Z2573 98),(R Z7373 u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3294⟩,⟨⟨(R u71 Z761 71),(R (R Z5174 u48 48) u56 56),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6523,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u101 Z2734 101),Z7722,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3548⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R Z5420 u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R Z2112 u97 97),Z6774,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R Z2908 u104 104),Z3814⟩⟩,⟨⟨⟨Z293,(R (R Z4852 u8 8) u48 48),Z293,Z293⟩,⟨(R u91 Z1393 91),(R Z5828 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2394,Z7006,Z2394,Z2394⟩,Z3186⟩,⟨⟨(R u74 Z593 74),(R Z5039 u48 48),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1554 27),Z6084,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2627,Z7639,Z2627,Z2627⟩,Z3317⟩,⟨⟨(R u65 Z872 65),Z5289,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u98 Z1848 98),Z6593,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2788,Z7783,Z2788,Z2788⟩,Z3602⟩,⟨⟨(R u21 Z1163 21),(R Z5463 u22 22),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2181,Z6833,Z2181,Z2181⟩,(R u121 Z2942 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4287 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1234,(R (R Z5547 u36 36) u56 56),Z1234,Z1234⟩,⟨(R u37 Z2281 37),Z6870,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4911 u36 36),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1483,Z5956,Z1483,Z1483⟩,⟨Z2431,Z7033,Z2431,Z2431⟩,Z3210⟩,⟨⟨(R Z670 u69 69),(R Z5094 u22 22),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u16 Z1614 16),Z6286,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2676,Z7676,Z2676,Z2676⟩,Z3410⟩,⟨⟨(R u91 Z982 91),Z5341,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z6624 u104 104),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R Z2831 u56 56),(R Z7812 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4759 u8 8),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5718 u48 48),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2336,(R Z6924 u104 104),Z2336,Z2336⟩,(R Z3103 u108 108)⟩,⟨⟨(R u74 Z497 74),(R Z4955 u22 22),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1516,Z6006,Z1516,Z1516⟩,⟨(R u121 Z2529 121),Z7349,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3259⟩,⟨⟨Z706,Z5142,Z706,Z706⟩,⟨(R Z1656 u80 80),Z6489,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2700,Z7702,Z2700,Z2700⟩,Z3496⟩,⟨⟨Z1033,(R Z5390 u48 48),Z1033,Z1033⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z6723 u104 104),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2858,Z3756⟩⟩,⟨⟨⟨Z187,(R (R (R Z4806 u8 8) u22 22) u48 48),Z187,Z187⟩,⟨(R u91 Z1380 91),(R (R Z5771 u36 36) u48 48),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2369,Z6983,Z2369,Z2369⟩,Z3155⟩,⟨⟨(R u91 Z550 91),(R Z5008 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1540,Z6056,Z1540,Z1540⟩,⟨(R u98 Z2584 98),Z7383,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3304⟩,⟨⟨(R u71 Z770 71),Z5180,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1786 u36 36),Z6531,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,Z7727,Z2753,Z2753⟩,Z3566⟩,⟨⟨Z1137,(R (R Z5436 u22 22) u48 48),Z1137,Z1137⟩,⟨(R u98 Z2148 98),Z6778,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z2929 57),Z3823⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4857 u8 8),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u27 Z1398 27),(R (R Z5847 u48 48) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2405 u48 48),(R Z7011 u104 104),(R Z2405 u48 48),(R Z2405 u48 48)⟩,Z3194⟩,⟨⟨Z624,(R Z5066 u48 48),Z624,Z624⟩,⟨(R u27 Z1565 27),Z6088,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,(R Z7652 u104 104),Z2639,Z2639⟩,Z3327⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u22 22),(R Z5309 u56 56),(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨(R u37 Z1878 37),Z6598,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2796,Z7788,Z2796,Z2796⟩,Z3614⟩,⟨⟨Z1183,(R Z5473 u22 22),Z1183,Z1183⟩,⟨Z2214,Z6837,Z2214,Z2214⟩,(R u57 Z2950 57),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4563 u36 36) u48 48),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1238,(R Z5591 u48 48),Z1238,Z1238⟩,⟨(R u37 Z2291 37),Z6874,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z429 u10 10),Z4928,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1497 u85 85),Z5984,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2464,Z7334,Z2464,Z2464⟩,Z3233⟩,⟨⟨(R u16 Z675 16),(R Z5100 u22 22),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u16 Z1623 16),Z6457,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2683,Z7680,Z2683,Z2683⟩,Z3447⟩,⟨⟨Z999,(R Z5356 u48 48),Z999,Z999⟩,⟨Z1958,Z6666,Z1958,Z1958⟩,⟨Z2837,(R Z7816 u104 104),Z2837,Z2837⟩,Z3727⟩⟩,⟨⟨⟨Z141,(R (R Z4784 u8 8) u22 22),Z141,Z141⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5729,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2352 u48 48),Z6929,(R Z2352 u48 48),(R Z2352 u48 48)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z4959 u22 22) u48 48),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R Z1524 u22 22),Z6012,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2542,Z7364,Z2542,Z2542⟩,Z3264⟩,⟨⟨(R u74 Z716 74),Z5146,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6498,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7707 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3522⟩,⟨⟨(R Z1037 u82 82),(R (R Z5399 u48 48) u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z6728,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,Z2890,Z3787⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4822 u8 8) u56 56),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1384 91),(R Z5792 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,Z6988,Z2374,Z2374⟩,Z3172⟩,⟨⟨(R u91 Z558 91),(R Z5025 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1544,Z6067,Z1544,Z1544⟩,⟨Z2600,Z7389,Z2600,Z2600⟩,Z3309⟩,⟨⟨(R u16 Z783 16),(R Z5211 u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1799,(R Z6571 u104 104),Z1799,Z1799⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7732,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3575⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z5450 u22 22) u56 56),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u98 (R u74 Z2161 74) 98),Z6823,(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,(R u121 Z2933 121),Z3835⟩⟩,⟨⟨⟨(R u71 Z335 71),(R (R Z4876 u8 8) u48 48),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u91 Z1423 91),(R Z5851 u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2411,(R Z7015 u104 104),Z2411,Z2411⟩,Z3198⟩,⟨⟨(R Z640 u5 5),(R Z5078 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1580 91),Z6092,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2645,Z7657,Z2645,Z2645⟩,Z3351⟩,⟨⟨Z936,(R (R Z5317 u22 22) u36 36),Z936,Z936⟩,⟨(R u37 Z1883 37),(R Z6609 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2802,Z7794,Z2802,Z2802⟩,Z3645⟩,⟨⟨(R Z1196 u85 85),(R Z5485 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2221 u108 108),Z6851,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2955 57),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3890,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R Z5492 u22 22) u48 48),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u44 Z2239 44),(R Z6857 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R (R Z4886 u8 8) u48 48),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u91 Z1428 91),(R Z5863 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,Z7026,Z2418,Z2418⟩,Z3203⟩,⟨⟨Z648,Z5085,Z648,Z648⟩,⟨(R u91 Z1591 91),Z6098,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2662,(R Z7663 u104 104),Z2662,Z2662⟩,Z3359⟩,⟨⟨(R u91 Z967 91),(R Z5324 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),(R Z6614 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2817,(R Z7805 u104 104),Z2817,Z2817⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4738 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1247,(R Z5656 u48 48),Z1247,Z1247⟩,⟨(R u101 Z2313 101),Z6879,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3074⟩,⟨⟨(R u65 Z447 65),(R Z4937 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1503,Z5993,Z1503,Z1503⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z7340,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3245⟩,⟨⟨(R u16 Z686 16),Z5127,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1641,(R Z6462 u104 104),Z1641,Z1641⟩,⟨Z2688,Z7685,Z2688,Z2688⟩,Z3472⟩,⟨⟨(R u18 Z1005 18),Z5370,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u37 Z1970 37),Z6696,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2847,Z7838,Z2847,Z2847⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4792 u8 8) u48 48),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u74 Z1345 74),(R Z5737 u48 48),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2358,(R Z6974 u104 104),Z2358,Z2358⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4971,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1530,Z6018,Z1530,Z1530⟩,⟨(R u18 Z2559 18),Z7369,(R u18 Z2559 18),(R u18 Z2559 18)⟩,(R (R Z3288 u48 48) u56 56)⟩,⟨⟨(R u16 Z727 16),(R Z5165 u48 48),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z6503 u104 104),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7719,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3545⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R Z5408 u56 56),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u121 Z2102 121),Z6770,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2900,Z3810⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z4845 u8 8) u56 56),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1390 91),(R (R Z5819 u48 48) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2380,Z7003,Z2380,Z2380⟩,Z3180⟩,⟨⟨(R u16 Z582 16),Z5034,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1550,Z6081,Z1550,Z1550⟩,⟨Z2621,(R Z7635 u104 104),Z2621,Z2621⟩,Z3314⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(R Z5261 u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨(R Z1815 u97 97),Z6588,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2783,(R Z7774 u104 104),Z2783,Z2783⟩,Z3596⟩,⟨⟨(R u21 Z1149 21),(R Z5459 u22 22),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2175 44),Z6828,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2939 121),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R Z4107 u56 56),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1230,(R (R Z5503 u22 22) u56 56),Z1230,Z1230⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R Z6861 u104 104),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u71 Z382 71),(R (R Z4899 u8 8) u56 56),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u21 Z1455 21),Z5953,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2427,Z7030,Z2427,Z2427⟩,Z3207⟩,⟨⟨(R Z666 u69 69),(R Z5091 u22 22),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1598 91),(R Z6262 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7673,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3376⟩,⟨⟨(R u91 Z977 91),Z5337,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z6620 u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨(R Z2827 u56 56),(R Z7809 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4744 u8 8) u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1251,(R Z5691 u48 48),Z1251,Z1251⟩,⟨(R u101 Z2322 101),Z6920,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3100⟩,⟨⟨(R u74 Z491 74),(R Z4948 u56 56),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1510,(R Z5998 u104 104),Z1510,Z1510⟩,⟨(R u121 Z2519 121),(R Z7345 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3252⟩,⟨⟨(R u74 Z703 74),Z5139,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1650,Z6476,Z1650,Z1650⟩,⟨Z2695,Z7699,Z2695,Z2695⟩,Z3489⟩,⟨⟨Z1022,(R (R Z5378 u36 36) u56 56),Z1022,Z1022⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6719,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2855,Z7846,Z2855,Z2855⟩,Z3752⟩⟩,⟨⟨⟨Z184,(R (R Z4802 u8 8) u22 22),Z184,Z184⟩,⟨(R u27 Z1377 27),(R Z5749 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2365,Z6979,Z2365,Z2365⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z544 91),(R Z4998 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1535,Z6037,Z1535,Z1535⟩,⟨Z2578,(R Z7374 u104 104),Z2578,Z2578⟩,Z3300⟩,⟨⟨(R u71 Z764 71),(R Z5175 u48 48),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6526,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u101 Z2738 101),Z7723,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3550⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R Z5431 u22 22),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z2117,Z6775,Z2117,Z2117⟩,(R Z2909 u104 104),Z3816⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4853 u8 8),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1394,(R Z5832 u56 56),Z1394,Z1394⟩,⟨Z2401,Z7007,Z2401,Z2401⟩,Z3187⟩,⟨⟨(R u74 Z605 74),(R Z5051 u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1558 27),Z6085,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2630,Z7640,Z2630,Z2630⟩,Z3319⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z5294 u48 48) u56 56),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1854,Z6594,Z1854,Z1854⟩,⟨Z2792,Z7784,Z2792,Z2792⟩,Z3603⟩,⟨⟨(R Z1173 u7 7),(R (R (R Z5466 u22 22) u36 36) u48 48),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2207,Z6834,Z2207,Z2207⟩,(R u121 Z2943 121),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R Z4343 u22 22) u48 48),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1235,(R Z5567 u48 48),Z1235,Z1235⟩,⟨(R u37 Z2284 37),Z6871,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z406,Z4912,Z406,Z406⟩,⟨(R Z1494 u85 85),Z5966,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2432,Z7034,Z2432,Z2432⟩,Z3211⟩,⟨⟨Z671,(R (R Z5095 u22 22) u48 48),Z671,Z671⟩,⟨(R u16 Z1620 16),Z6288,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2677,Z7677,Z2677,Z2677⟩,Z3441⟩,⟨⟨Z985,(R Z5345 u48 48),Z985,Z985⟩,⟨(R u101 Z1939 101),(R Z6626 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2833,(R Z7813 u104 104),Z2833,Z2833⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4760 u8 8),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5721 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2339,Z6926,Z2339,Z2339⟩,Z3105⟩,⟨⟨(R u74 Z498 74),(R (R Z4956 u22 22) u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1519,Z6007,Z1519,Z1519⟩,⟨(R u121 Z2532 121),Z7350,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3260⟩,⟨⟨Z707,Z5143,Z707,Z707⟩,⟨(R Z1657 u80 80),Z6490,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u37 Z2703 37),Z7703,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3517⟩,⟨⟨Z1034,(R Z5393 u56 56),Z1034,Z1034⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),Z6725,(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,Z2886,Z3757⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R (R Z4809 u8 8) u22 22) u56 56),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u91 Z1381 91),(R Z5774 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2370,(R Z6984 u104 104),Z2370,Z2370⟩,Z3158⟩,⟨⟨(R u91 Z554 91),(R (R Z5014 u36 36) u48 48),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1541,Z6058,Z1541,Z1541⟩,⟨(R Z2589 u82 82),Z7384,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3306⟩,⟨⟨(R Z773 u80 80),(R Z5183 u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1787 u36 36),Z6532,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2758,Z7728,Z2758,Z2758⟩,Z3570⟩,⟨⟨Z1141,(R Z5441 u22 22),Z1141,Z1141⟩,⟨(R u74 Z2150 74),Z6818,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2930 121),Z3824⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4860 u8 8) u36 36),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u27 Z1399 27),(R (R Z5848 u48 48) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2406 u48 48),(R Z7012 u104 104),(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3195⟩,⟨⟨Z628,(R Z5069 u56 56),Z628,Z628⟩,⟨(R u27 Z1566 27),Z6089,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2641,Z7654,Z2641,Z2641⟩,Z3331⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u22 22),(R Z5313 u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R u37 Z1879 37),Z6600,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2797,Z7789,Z2797,Z2797⟩,Z3620⟩,⟨⟨(R u71 Z1184 71),(R (R Z5474 u22 22) u48 48),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2217 u108 108),Z6838,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2951 57),Z3879⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4655 u48 48),Z88,Z88⟩,⟨Z1239,(R Z5601 u48 48),Z1239,Z1239⟩,⟨(R u101 Z2304 101),Z6875,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4929,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1498 u85 85),Z5985,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7335 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3234⟩,⟨⟨Z679,(R Z5101 u22 22),Z679,Z679⟩,⟨(R u16 Z1625 16),Z6458,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2684,Z7681,Z2684,Z2684⟩,Z3465⟩,⟨⟨(R u18 Z1001 18),(R Z5363 u36 36),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 Z1959 37),Z6670,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2839,(R Z7817 u104 104),Z2839,Z2839⟩,Z3729⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4786 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5732 u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6930,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z4962 u22 22) u56 56),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R Z1525 u22 22),Z6013,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u18 Z2545 18),Z7365,(R u18 Z2545 18),(R u18 Z2545 18)⟩,Z3265⟩,⟨⟨Z717,Z5147,Z717,Z717⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6499,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2712 37),(R Z7708 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3524⟩,⟨⟨(R Z1038 u82 82),(R Z5400 u48 48),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),Z6729,(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,Z2892,Z3793⟩⟩,⟨⟨⟨Z247,(R Z4827 u8 8),Z247,Z247⟩,⟨(R u91 Z1385 91),(R Z5799 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2376,Z6989,Z2376,Z2376⟩,Z3173⟩,⟨⟨Z560,Z5027,Z560,Z560⟩,⟨Z1546,Z6068,Z1546,Z1546⟩,⟨Z2604,Z7392,Z2604,Z2604⟩,Z3310⟩,⟨⟨(R u16 Z789 16),(R (R Z5215 u22 22) u48 48),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1811,(R Z6572 u104 104),Z1811,Z1811⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7770 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3578⟩,⟨⟨(R Z1145 u85 85),(R Z5452 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u74 Z2162 74),Z6824,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2934 121),Z3837⟩⟩,⟨⟨⟨(R u71 Z336 71),(R Z4878 u8 8),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u91 Z1424 91),(R Z5852 u48 48),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2412,Z7022,Z2412,Z2412⟩,Z3199⟩,⟨⟨(R Z642 u5 5),(R Z5081 u48 48),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1584 91),Z6093,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2647,Z7658,Z2647,Z2647⟩,Z3352⟩,⟨⟨(R u27 Z941 27),(R (R Z5320 u22 22) u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),(R Z6610 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2803,Z7795,Z2803,Z2803⟩,Z3647⟩,⟨⟨Z1201,(R (R Z5488 u22 22) u48 48),Z1201,Z1201⟩,⟨Z2222,Z6852,Z2222,Z2222⟩,(R u121 Z2973 121),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4023 u8 8) u48 48),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R Z5493 u22 22) u48 48),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R Z6858 u104 104),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R (R Z4887 u8 8) u48 48),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1429 91),(R Z5869 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2420,Z7027,Z2420,Z2420⟩,Z3204⟩,⟨⟨Z656,Z5086,Z656,Z656⟩,⟨(R u91 Z1592 91),Z6258,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7664 u104 104),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3372⟩,⟨⟨(R u91 Z970 91),(R Z5326 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1895 101),(R Z6615 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2819,(R Z7806 u104 104),Z2819,Z2819⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4739 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1248,Z5657,Z1248,Z1248⟩,⟨(R u101 Z2316 101),Z6880,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3089⟩,⟨⟨(R u65 Z450 65),Z4943,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,Z5994,Z1504,Z1504⟩,⟨(R u57 Z2490 57),Z7341,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3246⟩,⟨⟨(R u16 Z687 16),(R Z5131 u48 48),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1643,(R Z6463 u104 104),Z1643,Z1643⟩,⟨Z2689,Z7686,Z2689,Z2689⟩,Z3473⟩,⟨⟨Z1008,Z5371,Z1008,Z1008⟩,⟨(R u37 Z1972 37),Z6698,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,Z7840,Z2850,Z2850⟩,Z3747⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4795 u8 8) u56 56),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u74 Z1349 74),(R Z5743 u56 56),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2359,Z6976,Z2359,Z2359⟩,(R u121 Z3138 121)⟩,⟨⟨Z512,Z4976,Z512,Z512⟩,⟨Z1531,Z6020,Z1531,Z1531⟩,⟨Z2568,(R Z7371 u104 104),Z2568,Z2568⟩,(R (R Z3290 u48 48) u56 56)⟩,⟨⟨(R u16 Z728 16),(R Z5168 u56 56),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z6504 u104 104),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u101 Z2729 101),Z7720,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3546⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R Z5412 u56 56),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u121 Z2106 121),(R Z6771 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2903,Z3811⟩⟩,⟨⟨⟨Z287,(R Z4850 u8 8),Z287,Z287⟩,⟨(R u91 Z1391 91),(R Z5820 u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2381,Z7004,Z2381,Z2381⟩,Z3181⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z5035,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1551,Z6082,Z1551,Z1551⟩,⟨Z2623,Z7637,Z2623,Z2623⟩,Z3315⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z5277,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R Z1817 u97 97),Z6590,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2784,(R Z7775 u104 104),Z2784,Z2784⟩,Z3598⟩,⟨⟨(R u21 Z1150 21),(R (R Z5460 u22 22) u56 56),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 Z2177 44),Z6830,(R u44 Z2177 44),(R u44 Z2177 44)⟩,(R u121 Z2940 121),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4163 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1231,(R (R Z5504 u22 22) u56 56),Z1231,Z1231⟩,⟨Z2276,(R Z6862 u104 104),Z2276,Z2276⟩,(R u121 Z2982 121)⟩,⟨⟨(R u71 Z385 71),Z4905,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1470,Z5954,Z1470,Z1470⟩,⟨Z2429,Z7031,Z2429,Z2429⟩,Z3208⟩,⟨⟨(R Z668 u69 69),(R (R Z5092 u22 22) u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1603,(R Z6263 u104 104),Z1603,Z1603⟩,⟨Z2674,Z7674,Z2674,Z2674⟩,Z3378⟩,⟨⟨(R u91 Z979 91),Z5338,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z6622 u104 104),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R Z2829 u56 56),(R Z7810 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4749 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1252,(R (R Z5710 u36 36) u48 48),Z1252,Z1252⟩,⟨Z2325,Z6921,Z2325,Z2325⟩,(R Z3101 u108 108)⟩,⟨⟨(R u74 Z492 74),Z4949,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1512,(R Z6000 u104 104),Z1512,Z1512⟩,⟨(R u121 Z2523 121),Z7347,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3257⟩,⟨⟨(R u74 Z704 74),Z5140,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1653 u80 80),Z6480,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2696,Z7700,Z2696,Z2696⟩,Z3491⟩,⟨⟨Z1025,(R Z5383 u48 48),Z1025,Z1025⟩,⟨(R u101 Z1998 101),Z6720,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2856,Z7849,Z2856,Z2856⟩,Z3753⟩⟩,⟨⟨⟨Z185,(R (R (R Z4803 u8 8) u22 22) u36 36),Z185,Z185⟩,⟨(R u91 Z1378 91),(R (R Z5761 u36 36) u48 48),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2366,Z6980,Z2366,Z2366⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z546 91),Z5004,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1536,Z6038,Z1536,Z1536⟩,⟨(R u98 Z2579 98),(R Z7375 u104 104),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3301⟩,⟨⟨(R u71 Z765 71),(R Z5177 u48 48),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1765,Z6529,Z1765,Z1765⟩,⟨(R u101 Z2740 101),Z7724,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3563⟩,⟨⟨Z1135,(R Z5432 u22 22),Z1135,Z1135⟩,⟨(R u44 Z2118 44),Z6776,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R Z2910 u104 104),Z3817⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4855 u8 8) u56 56),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u27 Z1395 27),(R (R Z5839 u48 48) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2403 u48 48),Z7008,(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3188⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5054,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1559 27),Z6086,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2632,Z7641,Z2632,Z2632⟩,Z3325⟩,⟨⟨(R u18 Z898 18),(R Z5307 u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u98 Z1860 98),Z6595,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2793,Z7785,Z2793,Z2793⟩,Z3604⟩,⟨⟨(R u71 Z1180 71),(R (R Z5467 u22 22) u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2209,Z6835,Z2209,Z2209⟩,(R u121 Z2944 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4395 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1236,(R (R Z5568 u48 48) u56 56),Z1236,Z1236⟩,⟨(R u37 Z2285 37),Z6872,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u1 Z417 1),(R Z4914 u48 48),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1495 u85 85),Z5968,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2433,Z7035,Z2433,Z2433⟩,Z3219⟩,⟨⟨(R u16 Z673 16),(R (R Z5098 u22 22) u56 56),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1621,Z6450,Z1621,Z1621⟩,⟨Z2680,Z7678,Z2680,Z2680⟩,Z3443⟩,⟨⟨Z989,Z5352,Z989,Z989⟩,⟨(R u101 Z1940 101),(R Z6628 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2834,(R Z7814 u104 104),Z2834,Z2834⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4761 u8 8) u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5725 u48 48),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6927,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z501 74),(R Z4957 u22 22),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1521 u22 22),Z6008,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2537 u97 97),Z7352,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3262⟩,⟨⟨(R u74 Z714 74),(R Z5144 u56 56),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1658 u80 80),Z6491,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u37 Z2706 37),Z7704,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3519⟩,⟨⟨Z1035,(R Z5397 u48 48),Z1035,Z1035⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z6726,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,Z2887,Z3763⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4810 u8 8) u22 22),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u91 Z1382 91),(R (R Z5779 u36 36) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2371,Z6986,Z2371,Z2371⟩,Z3160⟩,⟨⟨(R u91 Z555 91),Z5021,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1542,Z6065,Z1542,Z1542⟩,⟨Z2594,Z7386,Z2594,Z2594⟩,Z3307⟩,⟨⟨(R u16 Z778 16),Z5184,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1788 u36 36),(R Z6569 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7729,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3572⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5443 u22 22),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u98 (R u74 Z2152 74) 98),Z6820,(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,(R u121 Z2931 121),Z3825⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R Z4861 u8 8) u36 36) u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1421 91),(R (R Z5849 u48 48) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2407 u48 48),(R Z7013 u104 104),(R Z2407 u48 48),(R Z2407 u48 48)⟩,Z3196⟩,⟨⟨Z630,Z5076,Z630,Z630⟩,⟨(R u27 Z1571 27),Z6090,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2642,Z7655,Z2642,Z2642⟩,Z3339⟩,⟨⟨(R u18 (R Z907 u17 17) 18),(R Z5315 u22 22),(R u18 (R Z907 u17 17) 18),(R u18 (R Z907 u17 17) 18)⟩,⟨(R u37 Z1880 37),(R Z6606 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2800,Z7791,Z2800,Z2800⟩,Z3642⟩,⟨⟨(R u71 Z1193 71),(R Z5478 u22 22),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2219 u108 108),(R Z6848 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2952 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z4659 u48 48) u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1240,Z5602,Z1240,Z1240⟩,⟨(R u101 Z2307 101),Z6876,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4930 u48 48),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1499 u85 85),Z5986,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z7337,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3237⟩,⟨⟨Z680,(R Z5108 u48 48),Z680,Z680⟩,⟨(R u16 Z1626 16),Z6459,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2685,Z7682,Z2685,Z2685⟩,Z3469⟩,⟨⟨(R u18 Z1002 18),Z5364,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u37 Z1960 37),Z6676,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2840,Z7833,Z2840,Z2840⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4787 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5734 u48 48) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2354 u38 38),Z6931,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z508 74),(R Z4963 u22 22),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1526 u22 22),Z6014,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u18 Z2548 18),Z7366,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3268⟩,⟨⟨(R Z721 u80 80),(R Z5148 u36 36),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u98 Z1749 98),Z6500,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u37 Z2714 37),(R Z7709 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3525⟩,⟨⟨(R Z1039 u82 82),(R Z5401 u48 48),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),Z6730,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,Z2894,Z3794⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4831 u8 8) u48 48),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1387 91),(R Z5811 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2377,Z6990,Z2377,Z2377⟩,Z3174⟩,⟨⟨Z565,Z5028,Z565,Z565⟩,⟨Z1547,(R Z6070 u104 104),Z1547,Z1547⟩,⟨Z2606,Z7393,Z2606,Z2606⟩,Z3311⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z5228 u48 48),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1812 u97 97),Z6578,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7771 u104 104),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3579⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R Z5454 u22 22) u36 36),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u98 (R u74 Z2163 74) 98),Z6825,(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,(R u121 Z2935 121),Z3841⟩⟩,⟨⟨⟨(R u71 Z346 71),(R (R Z4879 u8 8) u56 56),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u91 Z1425 91),(R Z5853 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2414,Z7023,Z2414,Z2414⟩,Z3200⟩,⟨⟨(R Z643 u5 5),Z5082,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1585 91),Z6094,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2649,Z7659,Z2649,Z2649⟩,Z3353⟩,⟨⟨(R u27 Z945 27),(R Z5321 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6611 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2804,Z7796,Z2804,Z2804⟩,Z3649⟩,⟨⟨Z1206,(R (R Z5489 u22 22) u48 48),Z1206,Z1206⟩,⟨(R u44 Z2226 44),Z6853,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2974 121),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36560 ok36560)
