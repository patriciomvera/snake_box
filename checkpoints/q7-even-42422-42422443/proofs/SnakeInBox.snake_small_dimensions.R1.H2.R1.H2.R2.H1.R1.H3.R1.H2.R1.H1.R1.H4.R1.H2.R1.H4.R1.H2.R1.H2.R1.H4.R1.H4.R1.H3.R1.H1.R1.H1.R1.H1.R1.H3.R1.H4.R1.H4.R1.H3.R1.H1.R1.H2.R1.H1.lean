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
private def s41311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 990869991937769486) (lf 57349)) (node (lf 3154452519) (lf 864785696656195608) (lf 3154452519) (lf 3154452519)) (node (lf 1827023) (lf 123158725492832) (lf 1827023) (lf 1827023)) (node (lf 110621361578709332567638062) (lf 1112519960179884058) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1188972292462395396) (lf 1008913529116033048) (lf 882795695508586532) (lf 1188972292462395396)) (node (lf 417811) (lf 8264898035527627112476) (lf 417811) (lf 417811)) (node (lf 8120967193) (lf 9298167918430513791028) (lf 8120967193) (lf 8120967193)) (node (lf 16980549861) (lf 1071986465699643500) (lf 16980549861) (lf 16980549861))) (node (node (lf 954862087519273106) (lf 136352529481848) (lf 1071964470836527172) (lf 954862087519273106)) (node (lf 1126004372998078618) (lf 963864888861179934) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612375) (lf 9150548947436481200212) (lf 140202699612375) (lf 140202699612375)) (node (lf 140204578824415) (lf 8707754990291166740488) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6375858207) (lf 1035945571368353878) (lf 6375858207) (lf 6375858207)) (node (lf 12953567420) (lf 1008916278968844328) (lf 12953567420) (lf 12953567420)) (node (lf 1108016365720846502) (lf 1112518859460280328) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277089) (lf 8191246158425383026700) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3309929) (lf 8781388854094412939290) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 8855301930079440338968) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1843401) (lf 1117010366875762774) (lf 1843401) (lf 1843401)) (node (lf 9372026984762365821102) (lf 999902477677985843) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269899) (lf 1008892087766876188) (lf 1071946878650482724) (lf 1269899)) (node (lf 9002857885867424759972) (lf 8412499009715336232988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846151899) (lf 1080973874617516096) (lf 16846151899) (lf 16846151899)) (node (lf 113643749955258445950943288) (lf 630578723212591112) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 1080971125033140276) (lf 108860241936454) (lf 14429642887)) (node (lf 106115557187741) (lf 8264979101420431556638) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838175) (lf 9298240000213807661152) (lf 8657838175) (lf 8657838175)) (node (lf 70927023611969) (lf 1062924287440945160) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6509813789) (lf 1117018061242564708) (lf 6509813789) (lf 6509813789)) (node (lf 117111478853765) (lf 9371954888128416448552) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196226605860044840) (lf 1112497969007476748) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3211569) (lf 76974404730892) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 882790197950447642) (lf 4630814725)) (node (lf 130304812884109) (lf 9150548914451132366872) (lf 130304812884109) (lf 130304812884109)) (node (lf 12544308438262509879364) (lf 7084360467899201519662) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 111830139851395718072385586) (lf 135802840416324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11745353871) (lf 1080950781316562974) (lf 891816088902877244) (lf 11745353871)) (node (lf 9076653869361316282518) (lf 9150449837458353291292) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218715) (lf 9150666030031676768320) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816699) (lf 8117261021547782684680) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043492070650799079562) (lf 1026927930309902400) (lf 8781713150650979549278) (lf 8043492070650799079562)) (node (lf 9298023808194401697964) (lf 9372080983420424912926) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 135802302988339) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3252619) (lf 7305604284502109274124) (lf 3252619) (lf 3252619))) (node (node (lf 811043) (lf 1144052853146370172) (lf 811043) (lf 811043)) (node (lf 8486430125394151096454) (lf 954858790057574446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 806234502782550030) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 7305649321597894688782) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 1062934181703385114) (lf 4764852231)) (node (lf 130853629116558) (lf 6198817663272125448220) (lf 130853629116558) (lf 130853629116558)) (node (lf 118211661586583) (lf 8265096203806836424750) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 1112518865097424988) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147957907) (lf 1135014319756378152) (lf 8117459212916736180292) (lf 12147957907)) (node (lf 16711688377) (lf 9150611967044938924060) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 1117015866312949856) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 7305757404690416893960) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361549) (lf 125357748936804) (lf 10537361549) (lf 10537361549)) (node (lf 12819325103) (lf 8486285992607378423848) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 1112496869227397128) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162383) (lf 7231970430594467725324) (lf 3162383) (lf 3162383))) (node (node (lf 125905692565667) (lf 8264852997332330070040) (lf 125905692565667) (lf 125905692565667)) (node (lf 1925327) (lf 1008908582655885370) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 135799216341006) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227975) (lf 8117450176030667472910) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286727) (lf 3293533) (lf 999877191192526862) (lf 286727)) (node (lf 11342766215) (lf 1008900884732313624) (lf 11342766215) (lf 11342766215)) (node (lf 16040714439) (lf 136352865026168) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 990890335318802468) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268778631) (lf 1116976279800709144) (lf 8707755005684329529380) (lf 10268778631)) (node (lf 1466515) (lf 9297915703657241051164) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 8855301948771138011194) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 135805658988654) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080579607) (lf 878307492130979886) (lf 1071964472044535876) (lf 2080579607)) (node (lf 68723839311931) (lf 1116987276192055326) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194702) (lf 8486511197877514797142) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1148555360443678910) (lf 990866691792273416) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014032031887) (lf 1026943869671735392) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 1117002670025932840) (lf 581699) (lf 581699)) (node (lf 62129454243941) (lf 639588116323221516) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227941) (lf 891789700623810572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3260781) (lf 8117414153830718210074) (lf 1335435)) (node (lf 101166412513444) (lf 954873082366558232) (lf 101166412513444) (lf 101166412513444)) (node (lf 5839167571) (lf 1080987067414872160) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 1071960072789655603) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 17985404941) (lf 1116999920441557020) (lf 7305793462074738245692) (lf 17985404941)) (node (lf 1515687) (lf 900818891990007836) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 8265096213702441074752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905708437688) (lf 7231763262812585050120) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12416393353) (lf 1008908580441292858) (lf 999920070535397468) (lf 12416393353)) (node (lf 103916399599773) (lf 963880282023968798) (lf 103916399599773) (lf 103916399599773)) (node (lf 1056865) (lf 9372081019704308629600) (lf 1056865) (lf 1056865)) (node (lf 70926889525345) (lf 6936615359831718608908) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 4362313753) (lf 1144039659006836836) (lf 4362313753) (lf 4362313753)) (node (lf 1026930679425286276) (lf 9371972902526925963304) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893035) (lf 1112511163147206668) (lf 893035) (lf 893035)) (node (lf 3375413) (lf 6051225688587089690638) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155205) (lf 3375481) (lf 8707755000186771390490) (lf 1155205)) (node (lf 129754989961356) (lf 9298167903037351002136) (lf 129754989961356) (lf 129754989961356)) (node (lf 134705007206597) (lf 900825490267832366) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007251) (lf 108863664488518) (lf 2007251) (lf 2007251))) (node (node (lf 1171593) (lf 1134993976845107230) (lf 8781641074365243818044) (lf 1171593)) (node (lf 3825639449) (lf 1035937875927810076) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 9372062987713613070400) (lf 139103322218709) (lf 139103322218709)) (node (lf 2072701) (lf 8781343808202534502408) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1116999922857476160) (lf 130850474541160) (lf 1286173)) (node (lf 9298023808193998979228) (lf 109962706878504) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 64328745951333) (lf 1112466082901360648) (lf 64328745951333) (lf 64328745951333)) (node (lf 3178761) (lf 8707556834106585333772) (lf 3178761) (lf 3178761))) (node (node (lf 1017911383462019235) (lf 774704908015468568) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13490512009) (lf 1080959579624177710) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441600868458) (lf 1112492471583473678) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3309885) (lf 8707601871202370748430) (lf 3309885) (lf 3309885)))) (node (node (node (lf 10134560903) (lf 3309953) (lf 1062934183045595162) (lf 10134560903)) (node (lf 7583686697) (lf 7084261378811794538524) (lf 7583686697) (lf 7583686697)) (node (lf 1108003719927611542) (lf 9298167915131978907694) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131093) (lf 120958292590684) (lf 8121131093) (lf 8121131093))) (node (node (lf 14295670931) (lf 105564660129856) (lf 8781541999571487998020) (lf 14295670931)) (node (lf 1531963) (lf 6420223629252828135454) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 1080989268317175908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664395965) (lf 8707709954294892953608) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230797) (lf 131954818703472) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 8855247895680004816936) (lf 17114325167) (lf 17114325167)) (node (lf 1062975421309026468) (lf 990890333439754248) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293455) (lf 846753702739410956) (lf 3293455) (lf 3293455))) (node (node (lf 125905692598437) (lf 7084306412609045069848) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925339) (lf 1116994973712973882) (lf 1925339) (lf 1925339)) (node (lf 1135037413930598572) (lf 1112519959374577678) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162443) (lf 8781532962685419290638) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548899) (lf 3244383) (lf 8781713106670514438158) (lf 548899)) (node (lf 15503515783) (lf 1144008873553674264) (lf 15503515783) (lf 15503515783)) (node (lf 16040714383) (lf 1008922876307046484) (lf 16040714383) (lf 16040714383)) (node (lf 140203773485287) (lf 98417297391652) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 13490004101) (lf 756690508633669660) (lf 8707854084876131860516) (lf 13490004101)) (node (lf 103916265447589) (lf 837764099160358940) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869851) (lf 8855446063959214129210) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 6936606350433440595976) (lf 974951) (lf 974951))) (node (node (lf 10268893331) (lf 1080971124630487086) (lf 8781641079862801956934) (lf 10268893331)) (node (lf 35738221977629) (lf 7084333437505344225310) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918370892693662) (lf 8855473100950141190230) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841393) (lf 999873891047030792) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 122608365592719) (lf 1080987068958376032) (lf 122608365592719) (lf 122608365592719)) (node (lf 1728707) (lf 9298113868637915480104) (lf 1728707) (lf 1728707)) (node (lf 62129454243881) (lf 806229005090111500) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408169) (lf 8781641047976964751372) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3211631) (lf 8781496940485470027802) (lf 1597603)) (node (lf 163831125229602) (lf 1117002668952191000) (lf 163831125229602) (lf 163831125229602)) (node (lf 14698602707) (lf 1117018063457157220) (lf 14698602707) (lf 14698602707)) (node (lf 7584211049) (lf 1112497972765573188) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171471) (lf 783713205909569566) (lf 8707746011679214305340) (lf 1171471)) (node (lf 1466535) (lf 900822190524940316) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 9371909865326282195008) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 639585920856735752) (lf 8389615675) (lf 8389615675))) (node (node (lf 50031738740763) (lf 1135009370007896122) (lf 1062970465587101788) (lf 50031738740763)) (node (lf 139101174472885) (lf 1144024267119116318) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 9298240002412830916708) (lf 6913040483) (lf 6913040483)) (node (lf 70926621089857) (lf 8190993956846249820172) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1297071879068287000) (lf 1117024662070427760) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12027736550504854511682) (lf 9298239969427482083368) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 876643) (lf 1112518859728715788) (lf 876643) (lf 876643)) (node (lf 3522869) (lf 8117261024846317568014) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1613957) (lf 3187075) (lf 990876587396923418) (lf 1613957)) (node (lf 909359) (lf 9150611964845915668504) (lf 909359) (lf 909359)) (node (lf 1098999269653364932) (lf 8855301942174068244526) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023635) (lf 1112519963132674118) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 878307491728326696) (lf 8781650081564498575420) (lf 1812127763)) (node (lf 8120639529) (lf 1144024266984898588) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520916) (lf 1008923977697722454) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889492541) (lf 7305649318299359805448) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537051025421) (lf 1144021520621748288) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341807) (lf 1080958479844114472) (lf 4228341807) (lf 4228341807)) (node (lf 64328745918533) (lf 806229004821676040) (lf 64328745918533) (lf 64328745918533)) (node (lf 3293449) (lf 7231862344203410636812) (lf 3293449) (lf 3293449))) (node (node (lf 10773348927599102173218) (lf 900805697581842456) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 745551) (lf 954862088592457780) (lf 745551) (lf 745551)) (node (lf 139104396091627) (lf 1112497969141694478) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178821) (lf 7305757407988951777294) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 864774700667502616) (lf 846766896878944292) (lf 11208351879)) (node (lf 167133283991592) (lf 8412426952121298173980) (lf 167133283991592) (lf 167133283991592)) (node (lf 8120885333) (lf 900822192135553076) (lf 8120885333) (lf 8120885333)) (node (lf 8389566517) (lf 1071978769118249054) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147957893) (lf 116559776407636) (lf 8707854102468317904964) (lf 12147957893)) (node (lf 94905178124558541550665754) (lf 8264898036627138740254) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862875) (lf 1117019164847833190) (lf 140202833862875) (lf 140202833862875)) (node (lf 1139548161054572732) (lf 8191237149027105013768) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14832607389) (lf 139651400097918) (lf 14832607389) (lf 14832607389)) (node (lf 532541) (lf 7822284270745919422504) (lf 532541) (lf 532541)) (node (lf 1892455) (lf 999897532694511624) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 7305793435686459179020) (lf 3195163) (lf 3195163))) (node (node (lf 125906229436549) (lf 8264898033328603856920) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695823) (lf 954868685662224448) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 846761396367941658) (lf 69826572574827) (lf 69826572574827)) (node (lf 3293515) (lf 891790798524825614) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 8117306067439661121562) (lf 1204357)) (node (lf 57727112224777) (lf 7084387477402337886232) (lf 57727112224777) (lf 57727112224777)) (node (lf 16175079631) (lf 1144030865128407124) (lf 16175079631) (lf 16175079631)) (node (lf 140203773255855) (lf 1071946878650048548) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 13490266249) (lf 878307490923020316) (lf 8707863092075386617892) (lf 13490266249)) (node (lf 12685058213) (lf 1026915283510263836) (lf 12685058213) (lf 12685058213)) (node (lf 14832853203) (lf 9372080998813587701818) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 8190984947447971807240) (lf 2023655) (lf 2023655))) (node (node (lf 10671546515) (lf 878307492533633076) (lf 8781650087062056714310) (lf 10671546515)) (node (lf 11658900736126696767516) (lf 8855220868584682405918) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 70925010329693) (lf 9150621011627589025888) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808609) (lf 1062924286098735112) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 999903581552459918) (lf 1135030264486920288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1459212463387459588) (lf 8486511172588747358248) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500738601) (lf 882803942651101196) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260715) (lf 8781650055176219508748) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 8191237158922709663770) (lf 2483101701)) (node (lf 1342130966965370914) (lf 8265096191712208519192) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5704933445) (lf 1144046258291196016) (lf 5704933445) (lf 5704933445)) (node (lf 8657969261) (lf 1112519962998456388) (lf 8657969261) (lf 8657969261))) (node (node (lf 1216014783430770703) (lf 109961767116830) (lf 8191246184813662093372) (lf 1216014783430770703)) (node (lf 2023615) (lf 7896071240443822080028) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861148) (lf 9298167925027583557696) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599003) (lf 6051225685288554807304) (lf 16980599003) (lf 16980599003))) (node (node (lf 10404369013426366930962) (lf 963877535526600768) (lf 1062970466929311836) (lf 10404369013426366930962)) (node (lf 103915996946589) (lf 9298167906335885885470) (lf 103915996946589) (lf 103915996946589)) (node (lf 15369789603) (lf 9298276037806919712880) (lf 15369789603) (lf 15369789603)) (node (lf 116061638510497148122693696) (lf 639588121490604044) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 1297089473536032792) (lf 1135043454868357240) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 127007083520135) (lf 9372080988917983051816) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846266603) (lf 135799082319884) (lf 16846266603) (lf 16846266603)) (node (lf 3473719) (lf 8781343811501069385742) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 999883786651680794) (lf 1543577607)) (node (lf 7449468943) (lf 9298239960631389061144) (lf 7449468943) (lf 7449468943)) (node (lf 5839052823) (lf 1035937877135769646) (lf 5839052823) (lf 5839052823)) (node (lf 2056371) (lf 120958292394076) (lf 2056371) (lf 2056371))) (node (node (lf 1728659) (lf 1026913083346157608) (lf 103362683797564) (lf 1728659)) (node (lf 12416622745) (lf 9150593952646429409308) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232471708) (lf 1144031966519083094) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672658419772) (lf 8707601867903835865096) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6241361933) (lf 117661167542358) (lf 6241361933) (lf 6241361933)) (node (lf 12953575611) (lf 7084333443002902364200) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 806234502379896840) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244301) (lf 738667311682322444) (lf 3244301) (lf 3244301))) (node (node (lf 95119098552483) (lf 774706007527112728) (lf 95119098552483) (lf 95119098552483)) (node (lf 876635) (lf 864793394579767354) (lf 876635) (lf 876635)) (node (lf 139104127639725) (lf 999897533097164814) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293509) (lf 8707709957593427836942) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 954846693215076376) (lf 8117450188125295378468) (lf 7305658333200028598407)) (node (lf 1466419) (lf 6420223628153316507676) (lf 1466419) (lf 1466419)) (node (lf 8120885273) (lf 9298023803242437673012) (lf 8120885273) (lf 8120885273)) (node (lf 16980582645) (lf 129754385449064) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295474309) (lf 125357413204068) (lf 8707863109667572662340) (lf 14295474309)) (node (lf 855787295844221082) (lf 783720903766032414) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025162911) (lf 1135043458961997944) (lf 123710025162911) (lf 123710025162911)) (node (lf 2089087) (lf 882780302345797640) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 1080980471888609364) (lf 2080595991) (lf 2080595991)) (node (lf 1056833) (lf 8855301938875533361192) (lf 1056833) (lf 1056833)) (node (lf 131407143526599) (lf 74774777495560) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440925) (lf 8707745985290935238668) (lf 3440925) (lf 3440925))) (node (node (lf 8412526037914533249156) (lf 9150341748868272947224) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449862223) (lf 1116998272247857216) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 98416626303002) (lf 69826438324327) (lf 69826438324327)) (node (lf 3178841) (lf 8191345238716696985614) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 999877189581914126) (lf 155653)) (node (lf 6912548903) (lf 109962706747416) (lf 6912548903) (lf 6912548903)) (node (lf 1958095) (lf 125357748748388) (lf 1958095) (lf 1958095)) (node (lf 110621361574202983892762670) (lf 135800021843994) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9740061028098481635332) (lf 1026904287253135384) (lf 8117459195324550135844) (lf 9740061028098481635332)) (node (lf 1482931) (lf 8412471988117571960860) (lf 1482931) (lf 1482931)) (node (lf 1549304248956272724) (lf 9298239976024551850036) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980549845) (lf 1112519965682810988) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087250788484) (lf 139649520590974) (lf 107760730308676) (lf 954862087250788484)) (node (lf 1548349) (lf 1008900885134966814) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 9150593983432754987092) (lf 122610245099679) (lf 122610245099679)) (node (lf 140204578824383) (lf 8781541966586139164680) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 52228882915343) (lf 1080981571400237142) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953567416) (lf 1026930677478359080) (lf 12953567416) (lf 12953567416)) (node (lf 1108012517094375590) (lf 1071955126732570632) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3326241) (lf 891789699013197836) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335431) (lf 3178861) (lf 738675009874329626) (lf 1335431)) (node (lf 92919941079177) (lf 9150449835259330035736) (lf 92919941079177) (lf 92919941079177)) (node (lf 1974473) (lf 1135024765385277526) (lf 1974473) (lf 1974473)) (node (lf 9372026984762097385646) (lf 103366106349628) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1155085) (lf 1008913529384468508) (lf 90168544264228) (lf 1155085)) (node (lf 93696104730989123072213014) (lf 8855220867485170778140) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 1117002671636545600) (lf 14967070875) (lf 14967070875)) (node (lf 16712122612) (lf 5682236760618164142088) (lf 16712122612) (lf 16712122612))) (node (node (lf 1253401) (lf 1135014320561684532) (lf 8781713137456840015942) (lf 1253401)) (node (lf 139101174472891) (lf 900825489194090526) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838173) (lf 9372026976508780085344) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590897) (lf 1071931486695702536) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 4362330137) (lf 1117018065000661092) (lf 4362330137) (lf 4362330137)) (node (lf 125907571875973) (lf 8486529186987256873000) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196226605860028456) (lf 990890333708189708) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3244337) (lf 8781713105571002810380) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122437) (lf 3473779) (lf 8117459189826991996954) (lf 1122437)) (node (lf 103365704188044) (lf 8486511163792654336024) (lf 103365704188044) (lf 103365704188044)) (node (lf 121510330785989) (lf 8264952088618760306734) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023669) (lf 990900775847247923) (lf 2023669) (lf 2023669))) (node (node (lf 13892837519) (lf 1080971123556745246) (lf 8191345264005464424508) (lf 13892837519)) (node (lf 1515577) (lf 9298023790048298139676) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 9298239982621621616704) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250171) (lf 8191047997842755108872) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618172539944263818) (lf 1080969473014235200) (lf 1062971566440939614) (lf 8043618172539944263818)) (node (lf 9298023808194401697948) (lf 783720904437121064) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 630578718045208584) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8117261023746805940236) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 1144052856904466556) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 963865989312331822) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 1112479277443743758) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522875) (lf 8117306060842591354894) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 1071941381092343834) (lf 4764917767)) (node (lf 130854635823246) (lf 774706007795548188) (lf 130854635823246) (lf 130854635823246)) (node (lf 122609976533143) (lf 8855392014166615818286) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 1071977664975962163) (lf 2007157) (lf 2007157))) (node (node (lf 14295441555) (lf 95669055479854) (lf 8191246189211708604484) (lf 14295441555)) (node (lf 12416524441) (lf 9150666010240467468316) (lf 12416524441) (lf 12416524441)) (node (lf 52232641437727) (lf 1135030264822464608) (lf 52232641437727) (lf 52232641437727)) (node (lf 139105067049149) (lf 8117414143935113560072) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12684861595) (lf 126457260105830) (lf 12684861595) (lf 12684861595)) (node (lf 12819325087) (lf 9150368779262130241576) (lf 12819325087) (lf 12819325087)) (node (lf 134705543946405) (lf 891811141637423112) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211535) (lf 7305757406889440149516) (lf 3211535) (lf 3211535))) (node (node (lf 125906229436579) (lf 9150296712871999160344) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695883) (lf 1026922981165400122) (lf 1695883) (lf 1695883)) (node (lf 1135039063399416036) (lf 1062947927880466446) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260743) (lf 8191237152325639897102) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3342685) (lf 1062927584633618446) (lf 548871)) (node (lf 15503532199) (lf 1026915283241828376) (lf 15503532199) (lf 15503532199)) (node (lf 13893165199) (lf 138551888281724) (lf 13893165199) (lf 13893165199)) (node (lf 132507192058031) (lf 990882085961695268) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11342520455) (lf 1116999920173121560) (lf 891802894763343908) (lf 11342520455)) (node (lf 1482805) (lf 9371702679952213475356) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 9298023806540972556346) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 5239505895649074839560) (lf 16443416757) (lf 16443416757))) (node (node (lf 5838675991) (lf 109962840858670) (lf 8191345269503022563398) (lf 5838675991)) (node (lf 33539064504349) (lf 1135001674701570078) (lf 33539064504349) (lf 33539064504349)) (node (lf 8265145767599913156766) (lf 8855446079352376918102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1148555360443547838) (lf 8707854069482969071624) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 122606218076303) (lf 1026943873429831776) (lf 122606218076303) (lf 122606218076303)) (node (lf 680003) (lf 7896161319033439420456) (lf 680003) (lf 680003)) (node (lf 66527500755045) (lf 806222408020246540) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309861) (lf 8191345237617185357836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3309933) (lf 8191201130125690634266) (lf 1597579)) (node (lf 92919873962120) (lf 963880281621315608) (lf 92919873962120) (lf 92919873962120)) (node (lf 102157552558725185994768402) (lf 1117015864433901664) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084202605) (lf 103366106546236) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 147336437276676) (lf 1135014318951071772) (lf 8117450201319434911804) (lf 147336437276676)) (node (lf 1515671) (lf 8264952078723155656732) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 8486457142587358347328) (lf 1810525) (lf 1810525)) (node (lf 16712122552) (lf 7305550239107557474312) (lf 16712122552) (lf 16712122552))) (node (node (lf 101165338640520) (lf 1026922978950807610) (lf 8707863122861712195676) (lf 101165338640520)) (node (lf 139100906021037) (lf 1008916278297755678) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321437) (lf 8855473108646722584676) (lf 15101321437) (lf 15101321437)) (node (lf 70926889525313) (lf 7231763265011608305676) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6509797401) (lf 1080990367493259366) (lf 6509797401) (lf 6509797401)) (node (lf 8412670170696942895236) (lf 8855473075661373751336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960547) (lf 98415686778892) (lf 7449960547) (lf 7449960547)) (node (lf 3391797) (lf 6936669404126758780942) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 8781541976481743814682) (lf 11074117765)) (node (lf 1062952877763625100) (lf 9371954879332323426328) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832804037) (lf 7822284274044454305838) (lf 14832804037) (lf 14832804037)) (node (lf 2007219) (lf 135802974437446) (lf 2007219) (lf 2007219))) (node (node (lf 1155209) (lf 94569275416616) (lf 990895280705208380) (lf 1155209)) (node (lf 8120639541) (lf 1080973872201596956) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 9372081002112122585152) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889607277) (lf 693629117995892744) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1946378253) (lf 1135012668542779456) (lf 1071986462277091436) (lf 1946378253)) (node (lf 4362592315) (lf 954857690277511208) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971973) (lf 806222407751811080) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211529) (lf 8781343810401557757964) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 6420169582758764707864) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 1116988376643207214) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441399517284) (lf 882803942785318926) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326269) (lf 8781388847497343172622) (lf 3326269) (lf 3326269)))) (node (node (node (lf 11208302727) (lf 711652313336627224) (lf 1071941382300352538) (lf 11208302727)) (node (lf 7583834159) (lf 900806797361922076) (lf 7583834159) (lf 7583834159)) (node (lf 1108007568553853078) (lf 8855473078959908634670) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131061) (lf 122057804021854) (lf 8121131061) (lf 8121131061))) (node (node (lf 10537345157) (lf 107215270019136) (lf 891820486949388356) (lf 10537345157)) (node (lf 4094124059) (lf 6641584558137745408030) (lf 4094124059) (lf 4094124059)) (node (lf 105785658228184424664186910) (lf 1117018065336205412) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 139104127525053) (lf 8781496930589865377800) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730843) (lf 136352864755832) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325151) (lf 7084387486198430908456) (lf 17114325151) (lf 17114325151)) (node (lf 1099004218327990436) (lf 990866692798906376) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3326223) (lf 8707709956493916209164) (lf 3326223) (lf 3326223))) (node (node (lf 125905424130181) (lf 900812294651707416) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794187) (lf 1135009372222488634) (lf 1794187) (lf 1794187)) (node (lf 1135039063399366828) (lf 98415821193230) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3195211) (lf 882783600880680974) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 9518817198302440767492) (lf 3277151) (lf 1062927585975828494) (lf 9518817198302440767492)) (node (lf 1384489) (lf 8264925054926368129048) (lf 1384489) (lf 1384489)) (node (lf 15101190345) (lf 1026937274816561236) (lf 15101190345) (lf 15101190345)) (node (lf 131407411994799) (lf 90167940284452) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 92919001325701) (lf 878294296783290396) (lf 8781641061171104284708) (lf 92919001325701)) (node (lf 12685090997) (lf 864785696924631068) (lf 12685090997) (lf 12685090997)) (node (lf 6376087579) (lf 9298167921729048674362) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 7231754255613330292744) (lf 974935) (lf 974935))) (node (node (lf 10671562903) (lf 1116988374428614702) (lf 990900778263347270) (lf 10671562903)) (node (lf 68723839311925) (lf 900815593589293086) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371950412022486253726) (lf 8855464099248444571744) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841377) (lf 8707863076682223829000) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 855771350710796430) (lf 1117015862219309152) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1859779) (lf 8265105207707556298792) (lf 1859779) (lf 1859779)) (node (lf 66527500754985) (lf 806234502648332300) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162411) (lf 990868892426141708) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 846761400931418138) (lf 7158066364012550996100)) (node (lf 163834346455074) (lf 1135017067461705752) (lf 163834346455074) (lf 163834346455074)) (node (lf 14430134419) (lf 1117019162968784998) (lf 14430134419) (lf 14430134419)) (node (lf 8657969263) (lf 990899682174271556) (lf 8657969263) (lf 8657969263))) (node (node (lf 1215997190170861574) (lf 878300893987373086) (lf 8781532987974186729532) (lf 1215997190170861574)) (node (lf 1466519) (lf 8264979100320919928860) (lf 1466519) (lf 1466519)) (node (lf 68725718556701) (lf 8486511185782886891584) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833403) (lf 8707502788712033533960) (lf 8523833403) (lf 8523833403))) (node (node (lf 10404224882845128286226) (lf 109964048818240) (lf 1071977664976060508) (lf 10404224882845128286226)) (node (lf 106115557073053) (lf 8412724190796216795166) (lf 106115557073053) (lf 106115557073053)) (node (lf 7181492323) (lf 9150666050922397696102) (lf 7181492323) (lf 7181492323)) (node (lf 70926620958785) (lf 639588119879991308) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1297089471254331416) (lf 1135039056821846128) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12027664488512300269574) (lf 9372026945722454507560) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1007723) (lf 1071955127001006092) (lf 1007723) (lf 1007723)) (node (lf 3359031) (lf 8191048001141289992206) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 8707854079378573721626) (lf 13221798021)) (node (lf 7449468967) (lf 8855473066865280729112) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 9298023799943902789678) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 108863664685126) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 109962438205480) (lf 999902479959965756) (lf 5570256915)) (node (lf 8120639513) (lf 8265105201110486532124) (lf 8120639513) (lf 8120639513)) (node (lf 1008927827197329564) (lf 1035945575461994582) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889361469) (lf 8117306057544056471560) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51129237069837) (lf 116561655455828) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 1116987276863143976) (lf 4228341791) (lf 4228341791)) (node (lf 59930162274341) (lf 693629117391912968) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326217) (lf 7305649320498383061004) (lf 3326217) (lf 3326217))) (node (node (lf 10773348921001831055364) (lf 8264843990133075312664) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 876623) (lf 1008905284121002036) (lf 876623) (lf 876623)) (node (lf 132507057873069) (lf 990869989521514510) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195205) (lf 8117414147233648443406) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 878307490654584856) (lf 8781496945983028166692) (lf 13355835527)) (node (lf 167133284139054) (lf 8855148809891132719132) (lf 167133284139054) (lf 167133284139054)) (node (lf 5839167513) (lf 8264979113515059462196) (lf 5839167513) (lf 5839167513)) (node (lf 7852564565) (lf 1112519964743286878) (lf 7852564565) (lf 7852564565))) (node (node (lf 14295441541) (lf 123156846174304) (lf 8781641078763290329156) (lf 14295441541)) (node (lf 105016045559963) (lf 8412471989217083588638) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 1117024662405972080) (lf 123710025195679) (lf 123710025195679)) (node (lf 1139548160517701820) (lf 882780300735184904) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 121508719730829) (lf 963886881576763476) (lf 121508719730829) (lf 121508719730829)) (node (lf 8657575997) (lf 7896071247040891846696) (lf 8657575997) (lf 8657575997)) (node (lf 61029942616135) (lf 1112511162878771208) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277083) (lf 8117450174931155845132) (lf 3277083) (lf 3277083))) (node (node (lf 6641602578041397330052) (lf 8412471985918548705304) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989319) (lf 963875884916981824) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 846775146571595802) (lf 69826572574823) (lf 69826572574823)) (node (lf 3342667) (lf 8707754993589701623822) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 8191093043734633545754) (lf 1335429)) (node (lf 3825541129) (lf 8264979098121896673304) (lf 3825541129) (lf 3825541129)) (node (lf 1843407) (lf 1008923975818674262) (lf 1843407) (lf 1843407)) (node (lf 9372026984762366017742) (lf 1071955128611618852) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7379454317793297612932) (lf 109961632899100) (lf 8781650068370359042084) (lf 7379454317793297612932)) (node (lf 134702859460773) (lf 1080958479038808092) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846135515) (lf 963880284305670208) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 630578721601978376) (lf 2023639) (lf 2023639))) (node (node (lf 14429642899) (lf 109964250480692) (lf 999907977518104646) (lf 14429642899)) (node (lf 11658900736126696718364) (lf 9297942726354516951070) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6510338141) (lf 9298194964217533874272) (lf 6510338141) (lf 6510338141)) (node (lf 70927023808577) (lf 1071931485487693832) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 999903581552427150) (lf 1144037463741677664) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1459221259480481796) (lf 8855446054063609479208) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642281) (lf 1112496869495832588) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309867) (lf 999876091680899084) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 882790196339834906) (lf 4630585349)) (node (lf 103915460010125) (lf 8855392002071987912728) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995625029) (lf 1135043457082949752) (lf 51132995625029) (lf 51132995625029)) (node (lf 8657969257) (lf 107760730013747) (lf 8657969257) (lf 8657969257))) (node (node (lf 9961593105864873598982) (lf 1008893187278503966) (lf 891816087292264508) (lf 9961593105864873598982)) (node (lf 1368215) (lf 8265006121918684200988) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 9371954901322555981888) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980598971) (lf 6936669400828223897608) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404369013426501148690) (lf 1008911878976176192) (lf 1071977666184069212) (lf 10404369013426501148690)) (node (lf 139100905971885) (lf 9371954882630858309662) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772475619) (lf 9372063014101892137072) (lf 15772475619) (lf 15772475619)) (node (lf 116061638510494949099438144) (lf 6051225687487578062860) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 1335331) (lf 1135043458626453624) (lf 1335331) (lf 1335331)) (node (lf 127008023044231) (lf 837765199745728558) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943843) (lf 693632411363393550) (lf 16040943843) (lf 16040943843)) (node (lf 3522871) (lf 693632416530776078) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 8707863086577828479002) (lf 2617319431)) (node (lf 131404458745999) (lf 9298275989428408090648) (lf 131404458745999) (lf 131404458745999)) (node (lf 47834326425623) (lf 1080973873409556526) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 120954265862236) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1026927928699289640) (lf 8781713131959281877052) (lf 14161207443)) (node (lf 16711622837) (lf 9298167905236374257692) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 1026943873765376096) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 8781388844198808289288) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6241624093) (lf 123158725222496) (lf 6241624093) (lf 6241624093)) (node (lf 12953575599) (lf 900815594260381736) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 846751500763291656) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260685) (lf 8707601870102859120652) (lf 3260685) (lf 3260685))) (node (node (lf 99517145063587) (lf 7084261376612771282968) (lf 99517145063587) (lf 99517145063587)) (node (lf 1486246157188972610) (lf 109963646435386) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104396091621) (lf 1112511163281424398) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342661) (lf 8781496933888400261134) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 954870333587488792) (lf 8191237164420267802660) (lf 1122313)) (node (lf 434227) (lf 7084306414808068325404) (lf 434227) (lf 434227)) (node (lf 8120967253) (lf 1080973873812209716) (lf 8120967253) (lf 8120967253)) (node (lf 16712114405) (lf 130853897093224) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295670941) (lf 131952939196528) (lf 8781650085962545086532) (lf 14295670941)) (node (lf 1126004373065261234) (lf 864785697058848798) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862863) (lf 1144050658216755320) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023726687) (lf 8117459179931387346952) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2080595983) (lf 1117009265149542484) (lf 2080595983) (lf 2080595983)) (node (lf 106115624304824) (lf 9150449844055423057960) (lf 106115624304824) (lf 106115624304824)) (node (lf 127008828350631) (lf 135798813687816) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178785) (lf 8781532961585907662860) (lf 3178785) (lf 3178785))) (node (node (lf 8412526040113556504708) (lf 783720903363379224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989263) (lf 1135012670757371968) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567834702) (lf 1062934181702950938) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3211609) (lf 990869990327156750) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 286725) (lf 3244381) (lf 8707863079980758712334) (lf 286725)) (node (lf 11342766243) (lf 954857689203769368) (lf 11342766243) (lf 11342766243)) (node (lf 1695887) (lf 126457260376166) (lf 1695887) (lf 1695887)) (node (lf 132507192090855) (lf 882803944261713956) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1188972293469052934) (lf 1026927927625547800) (lf 8191246171619522560036) (lf 1188972293469052934)) (node (lf 1532083) (lf 8855193845887406506012) (lf 1532083) (lf 1532083)) (node (lf 1549291054145634328) (lf 900825491073138746) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549813) (lf 129754385612908) (lf 16980549813) (lf 16980549813))) (node (node (lf 954862087519223940) (lf 810743599766863918) (lf 8781713136357328388164) (lf 954862087519223940)) (node (lf 35738222026805) (lf 1026915283644481566) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612319) (lf 9150666041026793046100) (lf 140202699612319) (lf 140202699612319)) (node (lf 140203773386943) (lf 891787501600555016) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 87421577519247) (lf 1117010368419266646) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953551032) (lf 1035937876733116456) (lf 12953551032) (lf 12953551032)) (node (lf 1108016365720617126) (lf 98415418540040) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178789) (lf 8707754992490189996044) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597575) (lf 3195245) (lf 7231970438291049119770) (lf 1597575)) (node (lf 101716168319113) (lf 9298023787849274884120) (lf 101716168319113) (lf 101716168319113)) (node (lf 1974497) (lf 1144031964640034902) (lf 1974497) (lf 1974497)) (node (lf 9372022478413690945710) (lf 1062952878165819452) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 147336437276676) (lf 1026906486276390940) (lf 1062939680603734052) (lf 147336437276676)) (node (lf 1515699) (lf 6862999529118679597084) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 1135017070146060352) (lf 14698569883) (lf 14698569883)) (node (lf 136905708437688) (lf 6051171642093026263048) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 204809) (lf 864793392365174842) (lf 1062958372301406278) (lf 204809)) (node (lf 103916399665325) (lf 8265006123018195828766) (lf 103916399665325) (lf 103916399665325)) (node (lf 794717) (lf 9298276029010826690656) (lf 794717) (lf 794717)) (node (lf 70926889590881) (lf 5682236762817187397644) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6509813785) (lf 1135032459752079460) (lf 6509813785) (lf 6509813785)) (node (lf 1026937276696404162) (lf 8855464068462118993960) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 1112510063635562508) (lf 1925227) (lf 1925227)) (node (lf 3309873) (lf 1062926486464200716) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3539315) (lf 8191246166121964421146) (lf 11074084997)) (node (lf 129754989961380) (lf 8855446045267516456984) (lf 129754989961380) (lf 129754989961380)) (node (lf 14832804051) (lf 7084387489496965791790) (lf 14832804051) (lf 14832804051)) (node (lf 2056437) (lf 990900777659367494) (lf 2056437) (lf 2056437))) (node (node (lf 7600842271574514024582) (lf 1116979578335592478) (lf 990895279094595644) (lf 7600842271574514024582)) (node (lf 4362543157) (lf 1008916278163537948) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766869) (lf 9372026958916594040896) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846119099) (lf 693629116385280008) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 1080971125838446656) (lf 1071978765695696990) (lf 8043618171440365453450)) (node (lf 9298023808194401632412) (lf 837764099965665320) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930430972003) (lf 806221308240166920) (lf 59930430972003) (lf 59930430972003)) (node (lf 3547567) (lf 8191048000041778364428) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 5829873772398985314328) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 1008901985586118702) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314408036) (lf 846754799298174990) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195197) (lf 8191093037137563779086) (lf 3195197) (lf 3195197)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 84670986125338) (lf 4765048839)) (node (lf 1071961176664227982) (lf 6420178592157042720796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951430) (lf 8855446057362144362542) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389599349) (lf 1071977669606621276) (lf 8389599349) (lf 8389599349))) (node (node (lf 12147990675) (lf 102266125246522) (lf 891820485338775620) (lf 12147990675)) (node (lf 16711622825) (lf 9298239962830412316700) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 1144037464077221984) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527069) (lf 8191201120230085984264) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832345243) (lf 126457260564582) (lf 14832345243) (lf 14832345243)) (node (lf 17114325179) (lf 9371729708147047514152) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260036) (lf 1112497968739041288) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244303) (lf 8117414146134136815628) (lf 3244303) (lf 3244303))) (node (node (lf 99517413531813) (lf 774711505085333528) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794243) (lf 1035930180420157498) (lf 1794243) (lf 1794243)) (node (lf 1080994218402152620) (lf 1112518859862933518) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3293511) (lf 882783599270068238) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3162463) (lf 1071934784022577166) (lf 286739)) (node (lf 15503515811) (lf 1080958478770372632) (lf 15503515811) (lf 15503515811)) (node (lf 16040845519) (lf 139651399909502) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 999889283538378788) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13490004103) (lf 1135014318682636312) (lf 8191345250811324891172) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 783720903631814684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869907) (lf 1080973874214862906) (lf 6241869907) (lf 6241869907)) (node (lf 991351) (lf 5682227753418909384712) (lf 991351) (lf 991351))) (node (node (lf 5838725143) (lf 1026916381881040942) (lf 990900776652734534) (lf 5838725143)) (node (lf 68723570860085) (lf 1144008873956327454) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161194654) (lf 9150593984532266614870) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1148553160883421374) (lf 8781641045777941495816) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 122608365592731) (lf 1035951072684589152) (lf 122608365592731) (lf 122608365592731)) (node (lf 1614019) (lf 8265096200508301541416) (lf 1614019) (lf 1614019)) (node (lf 57731273498665) (lf 639588120886624268) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326245) (lf 990868890815528972) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3342701) (lf 846761399320805402) (lf 1335443)) (node (lf 101166412513416) (lf 1008916277895102488) (lf 101166412513416) (lf 101166412513416)) (node (lf 14430150867) (lf 1135030262943416416) (lf 14430150867) (lf 14430150867)) (node (lf 7584211053) (lf 135802303545404) (lf 7584211053) (lf 7584211053))) (node (node (lf 11611119757) (lf 756691608145297438) (lf 8191237177614407335996) (lf 11611119757)) (node (lf 2023609) (lf 9297969746852769595420) (lf 2023609) (lf 2023609)) (node (lf 68725987057749) (lf 8855392024062220468288) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 8117206978352254140424) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 1080966174479351866) (lf 8781650099156684619868) (lf 1269787)) (node (lf 106115557138605) (lf 1080973872335814686) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101313244) (lf 9150621013826612281444) (lf 15101313244) (lf 15101313244)) (node (lf 70926889394241) (lf 7305550241306580729868) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6510092317) (lf 1135033563021803622) (lf 6510092317) (lf 6510092317)) (node (lf 1026937276495052932) (lf 9150620980841263448104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255299691) (lf 135799082123276) (lf 8255299691) (lf 8255299691)) (node (lf 3424565) (lf 7231817309306648477710) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 891797397205205018) (lf 13221601413)) (node (lf 1433647) (lf 8486529178191163850776) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 8265006131814288850990) (lf 16443482325) (lf 16443482325)) (node (lf 2056439) (lf 1062958375723958342) (lf 2056439) (lf 2056439))) (node (node (lf 9530605704) (lf 837761898996252712) (lf 999902478349353020) (lf 9530605704)) (node (lf 4362543145) (lf 1117002669220626460) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 1080980472224153684) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732019293) (lf 6936714436824497684488) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 4093878299) (lf 1135014321366990912) (lf 4093878299) (lf 4093878299)) (node (lf 4362592287) (lf 1008900885806055464) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971941) (lf 1112467182413004808) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227913) (lf 693631317019148300) (lf 3227913) (lf 3227913))) (node (node (lf 55528894308389) (lf 6862891440528599253016) (lf 55528894308389) (lf 55528894308389)) (node (lf 110514207752328) (lf 837768498280611892) (lf 110514207752328) (lf 110514207752328)) (node (lf 1639378441600868452) (lf 1112496869630050318) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3350935) (lf 738668412804562958) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 878294296514854936) (lf 8117414159328276348964) (lf 13355786375)) (node (lf 7583834153) (lf 7895918118056491204636) (lf 7583834153) (lf 7583834153)) (node (lf 9076798001593970114710) (lf 9298239972726016966702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 135804585050206) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147990681) (lf 13423181963) (lf 8191345268403510935620) (lf 12147990681)) (node (lf 4228341787) (lf 7084306415907579953182) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424664121374) (lf 1144039663100477540) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1139548161054703836) (lf 846751505326768136) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12684861581) (lf 136352865214584) (lf 12684861581) (lf 12684861581)) (node (lf 1581121) (lf 8855274917277769089064) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 1112510063367127048) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277079) (lf 8781496932788888633356) (lf 3277079) (lf 3277079))) (node (node (lf 99517413499013) (lf 7822176175558769311768) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925259) (lf 1144016571477246010) (lf 1925259) (lf 1925259)) (node (lf 1957999) (lf 135799216537614) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 8117459183229922230286) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1071934785230585870) (lf 1106053)) (node (lf 2751766537) (lf 8855220865286147522584) (lf 2751766537) (lf 2751766537)) (node (lf 16174932169) (lf 1117009267364134996) (lf 16174932169) (lf 16174932169)) (node (lf 140203773485231) (lf 135800692736036) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11342651529) (lf 878300893853155356) (lf 990882086565675044) (lf 11342651529)) (node (lf 12416622757) (lf 109962706780188) (lf 12416622757) (lf 12416622757)) (node (lf 6107586587) (lf 9372026955618059157562) (lf 6107586587) (lf 6107586587)) (node (lf 2040055) (lf 7305541231908302716936) (lf 2040055) (lf 2040055))) (node (node (lf 10268893319) (lf 1135002772938129454) (lf 999907975907491910) (lf 10268893319)) (node (lf 68723570810909) (lf 8264925058224903012382) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 9150612004428334268512) (lf 1843297) (lf 1843297)) (node (lf 70927023841345) (lf 8781650052977196253192) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999886538786652302) (lf 1117015865977405536) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 9150548923247225389096) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1112479277309526028) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195179) (lf 999876090070286348) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3285391) (lf 7305793443383040573466) (lf 1089541)) (node (lf 163834346553390) (lf 1144024266716463128) (lf 163834346553390) (lf 163834346553390)) (node (lf 8043744303020015894674) (lf 1117024660526923888) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084186217) (lf 107764152860740) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1216014782356905990) (lf 864777999202385950) (lf 882808889648119868) (lf 1216014782356905990)) (node (lf 1564839) (lf 9297996768450533867548) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 8855446067257749012544) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114833147) (lf 8781289765007005958152) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404368998033204142098) (lf 109964250579008) (lf 120954869842012) (lf 10404368998033204142098)) (node (lf 139101174472877) (lf 8855446048566051340318) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504023779) (lf 9298240003512342544486) (lf 15504023779) (lf 15504023779)) (node (lf 70926084087873) (lf 8707502790911056789516) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1297089473536049180) (lf 1135039060579942512) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12027736546106338197510) (lf 9298275998224501112872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 1112519959240359948) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 693632414920163342) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3375485) (lf 8781641055673546145818) (lf 1105927)) (node (lf 7449600047) (lf 9150620972045170425880) (lf 7449600047) (lf 7449600047)) (node (lf 6376054867) (lf 1008916279371497518) (lf 6376054867) (lf 6376054867)) (node (lf 2056419) (lf 135802974634054) (lf 2056419) (lf 2056419))) (node (node (lf 1237139) (lf 109964250382376) (lf 1062952873401057340) (lf 1237139)) (node (lf 12953526453) (lf 9371909845535072895004) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520860) (lf 1080981571735781462) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366109) (lf 8191093033839028895752) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569883) (lf 116561655914580) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341883) (lf 1135001675372658728) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 1112473779482869768) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178765) (lf 8117306059743079727116) (lf 3178765) (lf 3178765))) (node (node (lf 10773348927598900822020) (lf 8855139800492854706200) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 745539) (lf 1116991675178090548) (lf 745539) (lf 745539)) (node (lf 139104127639781) (lf 990890333842407438) (lf 139104127639781) (lf 139104127639781)) (node (lf 3227973) (lf 8191201123528620867598) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 109961364463640) (lf 846766898489557028) (lf 13355901063)) (node (lf 1369155863667130408) (lf 9371657643955939688476) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 8120967255) (lf 8265006135112823734324) (lf 8120967255) (lf 8120967255)) (node (lf 7852564533) (lf 122057804218462) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295670937) (lf 123158389948512) (lf 990899678751719492) (lf 14295670937)) (node (lf 138001528627387) (lf 8855193846986918133790) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025162959) (lf 1135039060915486832) (lf 123710025162959) (lf 123710025162959)) (node (lf 9335178535360133824700) (lf 8707745983091911983112) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282651873420) (lf 1008922874092453972) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575997) (lf 8265006128515753967656) (lf 8657575997) (lf 8657575997)) (node (lf 108203214782563847118798886) (lf 74773770428424) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293467) (lf 8191237151226128269324) (lf 3293467) (lf 3293467))) (node (node (lf 8412526040113757855906) (lf 8486258962213521129496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449731143) (lf 1008911881190768704) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 990890334647713818) (lf 62129856897071) (lf 62129856897071)) (node (lf 3162451) (lf 8781541969884674048014) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 738675008263716890) (lf 1597573)) (node (lf 7046897705) (lf 900825488791437336) (lf 7046897705) (lf 7046897705)) (node (lf 1974479) (lf 1026938374328189014) (lf 1974479) (lf 1974479)) (node (lf 9372026984762366017710) (lf 990895278289027123) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1155211) (lf 109964250284060) (lf 999889285820432420) (lf 1155211)) (node (lf 16443220149) (lf 7084333436405832597532) (lf 16443220149) (lf 16443220149)) (node (lf 14832853147) (lf 1008916280579457088) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 8707493781512778776584) (lf 2039929) (lf 2039929))) (node (node (lf 10671546503) (lf 1008913530995081268) (lf 1062958370959196230) (lf 10671546503)) (node (lf 106115557187765) (lf 9371729702649489375262) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838175) (lf 9371981940512506298464) (lf 8657838175) (lf 8657838175)) (node (lf 70927023743073) (lf 74775381475336) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 2080612377) (lf 1080989264223535204) (lf 2080612377) (lf 2080612377)) (node (lf 11953940565910645915652) (lf 9150593959243499175976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 891789696731340812) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326251) (lf 1062926485121990668) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 8707745992987516633114) (lf 2483134469)) (node (lf 130304812884133) (lf 9150539907251877609496) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241820741) (lf 1144050656337707128) (lf 6241820741) (lf 6241820741)) (node (lf 16175194349) (lf 107764153057348) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671480967) (lf 1026907585788018718) (lf 8707755018878469062716) (lf 10671480967)) (node (lf 2023591) (lf 8412580074508629049372) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441811996) (lf 8855464081656258527296) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816747) (lf 7231817306008113594376) (lf 17114816747) (lf 17114816747))) (node (node (lf 102815008792731) (lf 1008913531800387648) (lf 1062971565098729566) (lf 102815008792731)) (node (lf 139100905906333) (lf 9298194927933650157598) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 9372081028500401651824) (lf 15504007331) (lf 15504007331)) (node (lf 116061638501487749844697152) (lf 6936669403027247153164) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 303139) (lf 1144050654123114616) (lf 303139) (lf 303139)) (node (lf 8486466157489772093634) (lf 864786797510000686) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846282987) (lf 806229005224329230) (lf 16846282987) (lf 16846282987)) (node (lf 3359035) (lf 6936714440123032567822) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 8781650062872800903194) (lf 4764803079)) (node (lf 104465350049934) (lf 9372062965723380514840) (lf 104465350049934) (lf 104465350049934)) (node (lf 122609976631495) (lf 1117002670428586030) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 135804450832476) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 1080971124227833896) (lf 1062952874743267388) (lf 14161240211)) (node (lf 12953526441) (lf 9371954881531346681884) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 1035951073020133472) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852565098911132447113276) (lf 738665114269679624) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569869) (lf 123158725681248) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575583) (lf 8264925063722461151272) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 846775145363636232) (lf 134706081079493) (lf 134706081079493)) (node (lf 3293453) (lf 8781388846397831544844) (lf 3293453) (lf 3293453))) (node (node (lf 125905424130211) (lf 900806797093486616) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695939) (lf 954865387127341114) (lf 1695939) (lf 1695939)) (node (lf 132507057823917) (lf 78072305311758) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162439) (lf 846754803861651470) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061028098481635332) (lf 963877532842246168) (lf 882795693897973796) (lf 9740061028098481635332)) (node (lf 483379) (lf 900812294920142876) (lf 483379) (lf 483379)) (node (lf 6510256153) (lf 1135017069340753972) (lf 6510256153) (lf 6510256153)) (node (lf 16712114389) (lf 12013535336) (lf 16712114389) (lf 16712114389))) (node (node (lf 810733705035399300) (lf 131954482970736) (lf 999906878006476868) (lf 810733705035399300)) (node (lf 9224227824150620029082) (lf 109962706796574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025097375) (lf 1144052857240010876) (lf 123710025097375) (lf 123710025097375)) (node (lf 115457138711704186634747966) (lf 8191246156226359771144) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6375596059) (lf 1117009268907638868) (lf 6375596059) (lf 6375596059)) (node (lf 106115624304824) (lf 9298023796645367906344) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407143297191) (lf 1062947927477813256) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 882782501369053196) (lf 3211553) (lf 3211553))) (node (node (lf 8412526040113757855876) (lf 810742501127651352) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449731087) (lf 1144019870012129344) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332567834670) (lf 1062947928685772826) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3227993) (lf 8707854072781503954958) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 155655) (lf 3277149) (lf 8781650056275731136526) (lf 155655)) (node (lf 11745435815) (lf 963864888458526744) (lf 11745435815) (lf 11745435815)) (node (lf 14966972615) (lf 131954818515056) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735787) (lf 990882084149420068) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1188972293469052932) (lf 1080971123154092056) (lf 891802893152731172) (lf 1188972293469052932)) (node (lf 1466531) (lf 9150341751067296202780) (lf 1466531) (lf 1466531)) (node (lf 1549304248956256280) (lf 8265006138411358617658) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16443547861) (lf 130853897240686) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087519273092) (lf 864786795295408174) (lf 1062957272789778500) (lf 954862087519273092)) (node (lf 35738222026781) (lf 1080958479173025822) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699579551) (lf 9298239993616737894484) (lf 140202699579551) (lf 140202699579551)) (node (lf 1148555360443678942) (lf 8191345235418162102280) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122606218076311) (lf 1135024766928781398) (lf 122606218076311) (lf 122606218076311)) (node (lf 565315) (lf 1080973873006903336) (lf 565315) (lf 565315)) (node (lf 9076870067985174806694) (lf 135798813884424) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 8781541968785162420236) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204363) (lf 3244397) (lf 7305757414586021543962) (lf 1204363)) (node (lf 828755251310133384) (lf 9371810764144247308312) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131956429406408) (lf 1026943871886327904) (lf 131956429406408) (lf 131956429406408)) (node (lf 1974385) (lf 1112518862949941308) (lf 1974385) (lf 1974385))) (node (node (lf 17985282052) (lf 1026927927893983260) (lf 1071946879858491428) (lf 17985282052)) (node (lf 1564857) (lf 7084360458003596869660) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 1144024269400817728) (lf 16846119067) (lf 16846119067)) (node (lf 136905708437688) (lf 6936615357632695353352) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10268893321) (lf 109964250529850) (lf 1071965571556163654) (lf 10268893321)) (node (lf 139100906021045) (lf 8855301933377975222302) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838173) (lf 9372063005305799114848) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590849) (lf 6051171644292049518604) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6510092319) (lf 1135032463510175844) (lf 6510092319) (lf 6510092319)) (node (lf 954873085387358340) (lf 9150611973642008690728) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449976939) (lf 999897532962947084) (lf 7449976939) (lf 7449976939)) (node (lf 3326257) (lf 1071933685718958092) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 891797395594592282) (lf 13221568645)) (node (lf 129753983254668) (lf 9150593950447406153752) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295916741) (lf 8264979110216524578862) (lf 14295916741) (lf 14295916741)) (node (lf 2007267) (lf 1112510067527876678) (lf 2007267) (lf 2007267))) (node (node (lf 1171597) (lf 1116999920575774750) (lf 8707854098070271393852) (lf 1171597)) (node (lf 3825639465) (lf 1026930676673052700) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 9298276011418640646208) (lf 139103053766813) (lf 139103053766813)) (node (lf 9372081034554964132026) (lf 8707556831907562078216) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043618172539877081226) (lf 1116998270033264704) (lf 129750962897000) (lf 8043618172539877081226)) (node (lf 9298010295745849426076) (lf 864785697729937448) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 55531981545509) (lf 630578722608611336) (lf 55531981545509) (lf 55531981545509)) (node (lf 3383707) (lf 693631315408535564) (lf 3383707) (lf 3383707))) (node (node (lf 15235080355) (lf 6198808653873847435288) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 1035923583350390830) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639371844329750628) (lf 846775145766289422) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3277117) (lf 738668411193950222) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9597689991) (lf 3211649) (lf 8781713113267584204826) (lf 9597689991)) (node (lf 4362461225) (lf 6862900449926877265948) (lf 4362461225) (lf 4362461225)) (node (lf 1108007568553951382) (lf 9150593962542034059310) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131109) (lf 1112519964609069148) (lf 8121131109) (lf 8121131109))) (node (node (lf 14295474323) (lf 107214867365946) (lf 8707755023276515573828) (lf 14295474323)) (node (lf 16711622809) (lf 774711505487986718) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 1035953272043389028) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664527037) (lf 846751503716155400) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186381) (lf 131954818244720) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819226783) (lf 7084360464600666636328) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 990866690986631176) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260687) (lf 8191201122429109239820) (lf 3260687) (lf 3260687))) (node (node (lf 95119098552453) (lf 6420223625954293252120) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925315) (lf 1080966176693944378) (lf 1925315) (lf 1925315)) (node (lf 1135039063399415980) (lf 1071955127135223822) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3342663) (lf 8707745986390446866446) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3211615) (lf 78073916358670) (lf 548883)) (node (lf 15503581351) (lf 1116987275789402136) (lf 15503581351) (lf 15503581351)) (node (lf 14966972559) (lf 963886880033259604) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735727) (lf 90166933217316) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 92919001325703) (lf 711654512359882780) (lf 990882084955062308) (lf 92919001325703)) (node (lf 11363716799950966136882) (lf 810742501396086812) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8255152219) (lf 1135017069743407162) (lf 8255152219) (lf 8255152219)) (node (lf 1040503) (lf 6051162634893771505672) (lf 1040503) (lf 1040503))) (node (node (lf 84023517438318590189256710) (lf 1080959577409585198) (lf 8707854103567829532742) (lf 84023517438318590189256710)) (node (lf 68723570860061) (lf 6862972508620426952734) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161129118) (lf 9371954913417183887446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841401) (lf 990866693402886152) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122606218043535) (lf 1080987065200279648) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630403) (lf 9150539916047970631720) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 1112467182681440268) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375401) (lf 8707854071681992327180) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1597587) (lf 3162479) (lf 8707709964190497603610) (lf 1597587)) (node (lf 101166412497032) (lf 1080973871933161496) (lf 101166412497032) (lf 101166412497032)) (node (lf 14698586323) (lf 1144037462198173792) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202601) (lf 891820490371940420) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 774704907278172292) (lf 94568604327966) (lf 882808888037507132) (lf 774704907278172292)) (node (lf 1564851) (lf 7084387479601361141788) (lf 1564851) (lf 1564851)) (node (lf 53332555767837) (lf 8486466149786613104704) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849851) (lf 8190993954647226564616) (lf 8523849851) (lf 8523849851))) (node (node (lf 32437673631771) (lf 1116994971498381370) (lf 999920072146010204) (lf 32437673631771)) (node (lf 106115557138589) (lf 1117002669354844190) (lf 106115557138589) (lf 106115557138589)) (node (lf 1859683) (lf 9150666049822886068324) (lf 1859683) (lf 1859683)) (node (lf 70926621089889) (lf 8117206980551277395980) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 6510092313) (lf 1117024658312331376) (lf 6510092313) (lf 6510092313)) (node (lf 1630279) (lf 9150666016837537234984) (lf 1630279) (lf 1630279)) (node (lf 909419) (lf 1062947927746248716) (lf 909419) (lf 909419)) (node (lf 3473717) (lf 7305604285601620901902) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1351813) (lf 3449251) (lf 8191345245313766752282) (lf 1351813)) (node (lf 385039) (lf 8855464059666025971736) (lf 385039) (lf 385039)) (node (lf 16443416773) (lf 8412580084404233699374) (lf 16443416773) (lf 16443416773)) (node (lf 2023651) (lf 1071965574978715718) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 864783496760524840) (lf 8707863105269526151228) (lf 1204243)) (node (lf 8120705081) (lf 1135017067730141212) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 1144030867007455316) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492573) (lf 7231862342004387381256) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6241361947) (lf 1144019867797536832) (lf 6241361947) (lf 6241361947)) (node (lf 8523358271) (lf 1026915284315570216) (lf 8523358271) (lf 8523358271)) (node (lf 57731139018789) (lf 693629112828510216) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 6936714439023520940044) (lf 3260681) (lf 3260681))) (node (node (lf 10773132748219717271556) (lf 7084252369413516525592) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 647235) (lf 864790096044884020) (lf 647235) (lf 647235)) (node (lf 132507057873125) (lf 891811142040076302) (lf 132507057873125) (lf 132507057873125)) (node (lf 3547567) (lf 7231970431693979353102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 878300893584719896) (lf 8191201135623248773156) (lf 10134610055)) (node (lf 167130062766120) (lf 8264852999531353325596) (lf 167130062766120) (lf 167130062766120)) (node (lf 6510272597) (lf 9298276001523035996206) (lf 6510272597) (lf 6510272597)) (node (lf 8389566549) (lf 1062971569863491678) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295474329) (lf 13423370412) (lf 990899677141106756) (lf 14295474329)) (node (lf 8254873627) (lf 900812295054360606) (lf 8254873627) (lf 8254873627)) (node (lf 123710025195735) (lf 1080990367828803686) (lf 123710025195735) (lf 123710025195735)) (node (lf 1139548161054703804) (lf 8117450172732132589576) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14832345229) (lf 138551888470140) (lf 14832345229) (lf 14832345229)) (node (lf 532543) (lf 900825489865179176) (lf 532543) (lf 532543)) (node (lf 1099008066820014244) (lf 999873890375589896) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162395) (lf 846753704350023692) (lf 3162395) (lf 3162395))) (node (node (lf 125906229502117) (lf 7895963151853741735960) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173398139018) (lf 109964049088576) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 62129856929895) (lf 738675004706947098) (lf 62129856929895) (lf 62129856929895)) (node (lf 3260747) (lf 8191246159524894654478) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 7231862351899992031258) (lf 1138821)) (node (lf 7046766629) (lf 7084360455804573614104) (lf 7046766629) (lf 7046766629)) (node (lf 1695945) (lf 1135023665873649748) (lf 1695945) (lf 1695945)) (node (lf 140203773452463) (lf 1062947929356861476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13490135177) (lf 864776899690758172) (lf 999889284209819684) (lf 13490135177)) (node (lf 16443187381) (lf 1008900885000749084) (lf 16443187381) (lf 16443187381)) (node (lf 14967087323) (lf 9372062984415078187066) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 8117197971152999383048) (lf 2089207) (lf 2089207))) (node (node (lf 14429659287) (lf 837768496066019380) (lf 8707863110767084290118) (lf 14429659287)) (node (lf 11658630518499585720348) (lf 8412499010814847860766) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6510338141) (lf 8855473106447699329120) (lf 6510338141) (lf 6510338141)) (node (lf 70927023808625) (lf 999873892657643528) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 999903581552459926) (lf 1135030260728823904) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1459221260487139394) (lf 8412724196293774934056) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 62129454227497) (lf 846775145632071692) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244331) (lf 8707863078881247084556) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3309935) (lf 8117450182627737239578) (lf 872488965)) (node (lf 163834346553378) (lf 7896161310237346398232) (lf 163834346553378) (lf 163834346553378)) (node (lf 1744981) (lf 1135039059036438640) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 1071964475467087940) (lf 7584194665) (lf 7584194665))) (node (node (lf 1216014783430647814) (lf 878307491057238046) (lf 8117459208518689669180) (lf 1216014783430647814)) (node (lf 1564823) (lf 900825489059872796) (lf 1564823) (lf 1564823)) (node (lf 12839366271999406669852) (lf 9150593972437638709312) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599019) (lf 639585922467348488) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404369013426501156891) (lf 954870336271843392) (lf 8781713149551467921500) (lf 10404369013426501156891)) (node (lf 139101174472861) (lf 9150593953745941037086) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772459235) (lf 9372081023002843512934) (lf 15772459235) (lf 15772459235)) (node (lf 116061638510497148659695712) (lf 8781289767206029213708) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 1297089473536049176) (lf 1144046259834699888) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 127008023060679) (lf 9372062974519473537064) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726115) (lf 98415686975500) (lf 15906726115) (lf 15906726115)) (node (lf 3424567) (lf 8707556835206096961550) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 990876589007536154) (lf 1006706695)) (node (lf 7449468943) (lf 9150666008041444212760) (lf 7449468943) (lf 7449468943)) (node (lf 6376054855) (lf 1026930677881012270) (lf 6376054855) (lf 6376054855)) (node (lf 2056403) (lf 999920075568562268) (lf 2056403) (lf 2056403))) (node (node (lf 1269907) (lf 1008913530189774888) (lf 1071960072790016060) (lf 1269907)) (node (lf 12416622761) (lf 8855446047466539712540) (lf 12416622761) (lf 12416622761)) (node (lf 1135028616763703452) (lf 1117010368754810966) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68726792364093) (lf 738665112659066888) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4093878285) (lf 117661167083606) (lf 4093878285) (lf 4093878285)) (node (lf 8523341855) (lf 1144008874627416104) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681093) (lf 738665109102297096) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195149) (lf 8191093036038052151308) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927599102173188) (lf 6198817661073102192664) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 876611) (lf 1135006073687605300) (lf 876611) (lf 876611)) (node (lf 130307900350637) (lf 1112510063769780238) (lf 130307900350637) (lf 130307900350637)) (node (lf 3260741) (lf 846754802251038734) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 109964250251288) (lf 7305793448880598712356) (lf 13356032135)) (node (lf 167133284139048) (lf 774711505353768988) (lf 167133284139048) (lf 167133284139048)) (node (lf 6510272537) (lf 8855301945472603127860) (lf 6510272537) (lf 6510272537)) (node (lf 7852433461) (lf 135804585246814) (lf 7852433461) (lf 7852433461))) (node (node (lf 12147990661) (lf 125355869429860) (lf 999906876395864132) (lf 12147990661)) (node (lf 138001394393243) (lf 9150341752166807830558) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862871) (lf 1144046260170244208) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139544861982818492) (lf 8781532959386884407304) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 532537) (lf 8412580081105698816040) (lf 532537) (lf 532537)) (node (lf 108203214755541699262988326) (lf 98415418343432) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326235) (lf 882782499758440460) (lf 3326235) (lf 3326235))) (node (node (lf 8412490009117514285188) (lf 8855193843688383250456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302181903) (lf 1080969475228827712) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574767) (lf 999897533902471194) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424597) (lf 891790800135438350) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 8707601877799440515098) (lf 1138823)) (node (lf 7046766601) (lf 8265006119719660945432) (lf 7046766601) (lf 7046766601)) (node (lf 16175079625) (lf 1080981569856733270) (lf 16175079625) (lf 16175079625)) (node (lf 8855513644349823500462) (lf 990895284127760444) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171595) (lf 954870333855924252) (lf 1062939679261524004) (lf 1171595)) (node (lf 16443154597) (lf 8264925057125391384604) (lf 16443154597) (lf 16443154597)) (node (lf 14967070931) (lf 1035937878343729216) (lf 14967070931) (lf 14967070931)) (node (lf 8658034793) (lf 8781280757807751200776) (lf 8658034793) (lf 8658034793))) (node (node (lf 14429708439) (lf 1026919680415924276) (lf 1071965570348154950) (lf 14429708439)) (node (lf 106115557187757) (lf 7084387480700872769566) (lf 106115557187757) (lf 106115557187757)) (node (lf 794719) (lf 9150666047623862812768) (lf 794719) (lf 794719)) (node (lf 70927023743041) (lf 8781713103371979554824) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 4362330141) (lf 1080989267981631588) (lf 4362330141) (lf 4362330141)) (node (lf 125908377215173) (lf 9298167911833444024360) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960349040680) (lf 891811141905858572) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178801) (lf 1071933684510949388) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 8781532969282489057306) (lf 4630618117)) (node (lf 130303739076749) (lf 8265105198911463276568) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852433477) (lf 1144052855360962684) (lf 7852433477) (lf 7852433477)) (node (lf 16175186156) (lf 107760730431556) (lf 16175186156) (lf 16175186156))) (node (node (lf 11745222791) (lf 1026927928028200990) (lf 8781541995173441486908) (lf 11745222791)) (node (lf 2023575) (lf 8855301932278463594524) (lf 2023575) (lf 2023575)) (node (lf 123709890978005) (lf 8855473088855513284672) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816731) (lf 7305604282303086018568) (lf 17114816731) (lf 17114816731))) (node (node (lf 6862900449933387776138) (lf 1026926277485690944) (lf 122054381469790) (lf 6862900449933387776138)) (node (lf 7084401006900703232156) (lf 9298239963929923944478) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772442787) (lf 9372081032898448162936) (lf 15772442787) (lf 15772442787)) (node (lf 3162371) (lf 7231817308207136849932) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 1144050657881211000) (lf 319523) (lf 319523)) (node (lf 7896134315035445444742) (lf 109962841129006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1126030764565946594) (lf 738668407637180430) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3391803) (lf 7231862345302922264590) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 999883788262293530) (lf 1543626759)) (node (lf 130854635823270) (lf 9372080980121890029592) (lf 130854635823270) (lf 130854635823270)) (node (lf 122609976631447) (lf 1144024268192858158) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 1062970470351863900) (lf 1728691) (lf 1728691))) (node (node (lf 10537345171) (lf 1116999921246863400) (lf 1071960073998024764) (lf 10537345171)) (node (lf 12953526425) (lf 8855464061865049227292) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 1080987069293920352) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 7231970428395444469768) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10478164998020038606860) (lf 125357748478052) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114341567) (lf 8412499016312405999656) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 882803942382665736) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326221) (lf 738667313292935180) (lf 3326221) (lf 3326221))) (node (node (lf 99517413499043) (lf 7895918115857467949080) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794255) (lf 963872586382098490) (lf 1794255) (lf 1794255)) (node (lf 139104396091565) (lf 98415820996622) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211591) (lf 7305793436785970806798) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188963496369373188) (lf 1008889888743620632) (lf 8707745998485074772004) (lf 1188963496369373188)) (node (lf 417827) (lf 7822176177757792567324) (lf 417827) (lf 417827)) (node (lf 8120868889) (lf 8855446060660679245876) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 16576938088) (lf 16712114357) (lf 16712114357))) (node (node (lf 954848893111255172) (lf 136350985707640) (lf 1062957271447568452) (lf 954848893111255172)) (node (lf 1126003273486450842) (lf 954857689606422558) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862815) (lf 8265105231896812109908) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634616894) (lf 891787499989942280) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6375596047) (lf 1008923977362178134) (lf 6375596047) (lf 6375596047)) (node (lf 106115624304824) (lf 9371810772940340330536) (lf 106115624304824) (lf 106115624304824)) (node (lf 1108016365720846534) (lf 1062924286836965384) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244321) (lf 8117459182130410602508) (lf 3244321) (lf 3244321))) (node (node (lf 1368103) (lf 837764098891923480) (lf 1368103) (lf 1368103)) (node (lf 1695943) (lf 117661167353942) (lf 1695943) (lf 1695943)) (node (lf 110620845065368920025317422) (lf 1062934182441615386) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3277145) (lf 8781641049076476379150) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p41311 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2086410839aa53300dc0404773906a1dca94bc04701354a5612e8624a527085c8dd5291a50a029a947c6d702ba1724946d16301514a2e2e4928990562022943c289050e00ca942d1630b914a0e10a81cea50300dc10f91b8a4ff048c0d7809b042609da93ec6c90b911e9640a87a4a4f7009c00c80aea4f3014422583a68aeb080c2ba482b902a20aa288c2e30255143628883df0a1949c61f083e90a1547fe306860707dd270608d8466937b1a5c1b291fe8e171a5c38542f986561aec37742a1850a0c9415082f9009e077c06b8032929f0a14938494b937a27044a5870f129d270638d8727138126ce4d9894713721cac4d7525b837a45828f7c0b500fe1d863b088510e91066692d819923de264a464c8b511921c9c4625277814e49d63ab88530e9601fa3f9c7f307b549ce16d80fca4e30d8c17c526f8eb249b6040926b908e1d328e6c69523991aae34a86aaa4d30974107861aa4cf1d8c932c8531049254e4b5847b113603bc4a952438142027c921493b927612044a346a785ce1a9a91cc3e3084e027404f80970199486608f819290d721ac49d923910fd21ae90c886b10e148660d79218a4c71084499521f813e0d6c90f5261884222e2178c27d025e0bc292fc27d05e14976050809f24a70aac153819290c3028404f925290bf218442f525b8332251a51fc695147d496624981830269495e15b8382a4ab491405347d390a61f4a929c35d07060aac0c95251a2ce1d52927c387249b00fc923d2470149492e2168468a4930e1c0539247873249163af87cd0fb5490e1b3825d24830aec0c9523f8fc2211c3b2523d87ee0184054916b016948ee1278fba8f5b213c3d647bd90c21ef2435c1a710d548e60d181af117548c6103825d054e08a2481d231120548de19391e8a46b1a1408252338d2e1824117523191d21c6c47f522f8416160a352c6950d4948b634a86a6a4571a042ed86eca4530d741c152278cae1bc28fcc3690c3d263e8fc898f135e1ccc4a151f9a3f2489c397893aa44f1cc4399898e932f1a044cb5215813a485290ec35f06f91ec61b2921c8e8b1d143d8428f84f60a3a912c6970d6a1c1a911c09f2443027406651fd814202748fe49b393661c9c3918942936726cc398894aa43f0e0c154825ca43b028414286c106012136427884ca4371a043785219834a22d290bc6b50ddd48562ef8248932f176c37747ab8f56212a0ccc199132e1c9c49d41998e4a1ccc4a54195832a0adc0cc5213836648463ab920f90a61df2906c6810bb61594905c6550dd9482634286f0a40f0d7c1c15205a0a2052c7c6481f9076207a901c6950cf6480415486a4907b1a5433f82db0d491d1e3a3883d0c81480629a85828f5721643d551ff8d821c2a3d9c7470f660a8a40dc861103547f619b8174a3f71ad433051f9928e1cd44c951f7850a1a5c3608660a3eb0a0c15051f3813a00a400b81f903ee0cec12451f1813e093c1288fca937b26e44de8715128d47be39689b8a3db16a42e442638d6a1c22130c261056a098a8f5ca0f08f6281237bc49d02811bce37b86450de52dae53d8b6706162daa8f4c2850d760bfa8f3c69b022e10b423351e58d2a19ec51f51e38caa159a8f0c28505f11aa634a86a8a3bf1a0c37a4b9596f62dc423d8b7496e71a545ca456f8d32083429e85808ad32dec5b9847116e10e162b486470add0e061c282a7070147765bf8b750e322dea354c2e50cfa1aa28edccbb1a461cc469351d9998234e438a8d3aa3af1a1c2b251d586be1c2a8e9c2e3045920863ec859f0e871d0c41051d1a35e46c48e7c8270fab211c3ea51cd85c21aaa3fdc7d310a61fea8e5c04d07510f061c783c0a3931a5417286aaa38f1a6c30383ef0862140435f8467056e1c2a8e2c6450cae11428e1c2e31483045c095422f84161612115c22b055208ba51fc2e50d5128f651f8a3d148211bc52351c185ce1aaa5cac2e70d512e3e8df8b95173a11bc5c751bfa37e2e4c2388b8ca37f11d423d8b8a947f28dc51f8471147128de23a847b146d46f610785350b01258e33d86a291a7234c2c98962a37700f48dcc0a704e246de3ab88530f4146d631b91aea36721443c951b1870e152c01d839a8e83029c3ac87410faa0e6a8d7c54b0b8d46b616a837ea3571d6c8d4c835100d469e1c38553073546961c3855300820e6a8d1c6810cc11e6e3a1879aa34300c40148403233f16d41f7519d80820e1c1cd81d523371f643c5c8150f15466624f8660a32f057425c51958c7a16d42f2479590a61e528c9c0612323095c05b518f816e45968b28794a31b128c1f75161807a4584053518b8806187a8c4c041042a461e02e8080a30b16bc12882328d4f19e435351838082085c2a781d2a3030b7c1c1517f90b220fa3eec8510fb945f63c388530e9545ee31685c6a2f316a42e3517785461ea443087b2a2eb1e4c4288754a2e7018405b4c058ae630128b8c36b0d6a457a8b7c0b722db0f4c119516b8eaa45a64288760a2cf21443b7516590a61d8a8b1c82b102a1d728b0c1d30eb21e264238788a2bf1a5c27f870aa2bb037c0758032a2b70d9436082fca2b3104406241eb83ba07ac019515785be04aa8aac6970c2e34ce1078586975b45546998597175945562c4858d175d454e2c48cf2a2a3082c2c0514f822e119a2bac5310ae945360ec81e70065) (q (ReplayFast.packedGroup 6 0x2929d5c05108964c529d4c03f07314e9e22b8856a74b004411953a380ae02d29d0c409077d4d1e02b9190a62f102c03980c4a5b7093c05c52d98b52093c11a52598a1e471e360836505f5454e12b9172946f060c92c8869800e02d242cc5a704ae180242bc0610765214e05b8009046521468b4884f849e45ca423c81d101a1b6a422c0571087093c05b4841850a4d1a410c387104120fe089812a907718348e34835870e4c5a3a0c3870e8120be20692da8aeb1a442ba46ff890228da2bbc6910aed0e661c38398873b0e1c1ce4397870e0e5a1cdc38707351a8634686a08d1f1a3c37f46fd8d1e1bf21d8c38907610ed61c483b48fef162c8a9428d84f60a321d9c38907651f3e14292d88f871f3c3e147ed909e1fb23b6c84f0ed91f3642787f68f971f343e5479d8f9a1e723c6c7cd0f191dde3e687768ed71f343b547b990a61ee23c3c8530f0d206641d8818902b216441f480d90b2215a3dfc8590f7d1ffe40a88688f9320543e4410f906a043a3fec8350ffd1fd642387fc8fc3211c3f0442b90a210aa3dac8510f69004e42880128fe3214441747ef90a22032320c8450c811fb642086408fd7210c320442b8fea10aa1edc7ef07b51fa63f683da8f731fac1ed47b78fe20f6a3dac7e907b50a8e3dc82a28edb1edc151473f8f6a0a8a087c76d021d004e39f8012a73f028404f8194a2e70fdc8b9529d808e0ea2353c6950d4d48be34c922e938310cc4e042638d2e098a900c6992401475634b91d48def028437b51c18d2a47024b1c69512c546f634c91bc845f1a6411741438142050a09fc0a1027d05160508144828f02840a343c3871e0f0a1dec38f0779456604f9158818b027c06247078d2e1c1a180c28506010bfe14282fe8e131a5c38441418142050221ac391086902be04e80ae8d471a54351470d8d2e1c322c1c6990b0534ce34c8d328b0f1a642c3457f8d3215fa8a8c69922a1160634c85808b0b1a642c243bf871e0efa2a0c3930a810e961c683a487570e341d543a9871a0ea20e4c2870391453e34d914e88cb1a6c232446d8d3611b2233c69b08cd11ae34d846a875b0e341d646538ca64a728e5c38d23954e7621b84d2902720d4409539b8fa61d2a1d6c0530892158c1d6539988120fba9bdc49b26f54e5e22b83db07661fac42987de906f205441b53958df618029c9c04f03ed1d0601f85530e814e46034806b05814e3e2d38600a71b473c2e3538b9ec2152c7b4538988e601fa93cc38d24f11d4e3e68752a70f1a0437753858dae12e294cc05d25314e0e092852503714e0602e9340a2ff0a8c320917f0f6907f612481f583fa006c0fa537f885e12a29bec18505814dee24c8660a6f3003409c5377807e1d02944d2890b954dd600e83eea6e71e6c3ba47bb85461f3c3dd5371826e1dc64298770a63302143c0d3190f014dbe0168102a6db0b741bd536b8972483e0dc8803a41e200a56dcadb015a30b29b4c24903f90e9e1c683a6a6cf108c49a5365a6c63cf40a78f64a6c7052c0ac9028a6c3087c042535f8e961d5e4298756a6bb07a4115535b87220fba9acc38d00a60ea2993c037264d4aa605092a8a2b70a148ad4807900e20d43eb5357892e134a9aac6bf0e154d4e36b85c8a6a300dc10f934f814e46dc13b4bb9976a2e7c38c8bb8a69b46dc139534b8de6092461b534984922fba9a3d2d909a94cde1ae933703354d160568bee85fb0a141b182fca6871d5c429874b2683049403f533f884a330a99ec157029a056c7a1533b8a4e12e299cc28505f94cde155837aa66b1b4436b9000a667108c55b52198a120d9c90c53318cc24bac1c983eea65f4aec0d8532d86e209ca3d3c7cd0f4d4cae14a81f2a64300549905329885a1982993c21f230d20fe41f8640a54f4a9c561531fa63e04e2992c04902c2035c0825323804607da990c02303e52ae623c8ab8a63f003411b531d829a4b0a412c82510a64ae298dc5430b8d4c6641a874ea62f00fc2a58740a62b0e341d653138a4a12da988c379261f10942108ca0a61b108c64e530b843e4c260928084a60f05f4982c51f260704940d9474d804a0fba043c8470e9a0216043800101094c0621e924ea5ff455c16f92fd856e0dea97dc74d108e1e8a923c44908864baa1e7c03f079e13542688149086e491a979c38d25e54be60899156a5ef1d6c95d81b8a5eb458c05552f380a20eb2234c5090d36047c2344a17942e0c3450c52f1840e097a977c7d30ef90bee14282fa8edf1dbc428877a94cf0bac53347838f9a1e0a976d2eb07dd492e34d924aa5d716f42dd8660a5d32f640568aaea5cf015403f52e586e206d2971c24915254b8612780b2a42f485c28752df805e0fba96ec12301fd4b6e382850ea5b31aec17d52d78726198296ac51f024a06e2969c24f04e51f1642987c4a5a30b7c1bd52cf8a3212e2966d1b310454b2e09482c0a593147c0da52c7871a0f2c93c52c590520c643e3c8350f8d4b0e17583188ebf1f343af52c18516048c07e52bf86f206d295ec12503614aee41a8780a5731e8413947938f2621443cf52b790a6200a95ac69b08d14ace34186eea563056c25c52af8142035c37b52ad806e4a8a955c15701514aa606b84a302814a9e0568bfaa54b00dc05352a387a64a42950c69b0d2e144a94fc69b0d2e142294ec2b10cba160294dc2250135) (ReplayFast.packedGroup 6 0x55f60cf8272aaf745a43cf529b82524a6aabcc24f22d246cca8d957780125482a94c38f2a5155d63e89573a2d254faab8c021013555be251819aaadb07bc080556b80ae55a696c824f0f361da4059556780764f22ab2c3f7231d558e3b187d3073155862da8620aabf1dac3f952a983164aa2aaec3df01864eba9ecc04d27b154b6344952caab703541605559801202028c4c03b2311532612694c8aaaf0bec36183eea3a318dc8e85555887a5462aa9c123020554f63da953caaa300e49eb554f88ae13a2aa6c0412a9154762d487f30eee1e74a8e519ba336074aaa5c03b2a9310f49898807073154de3a98080a31354dc8c455478ee21e54a8ed51d02695516250849f2a0d550e0208553073955062489312aa7f01841fb80b48fd31f843f4553d90024c4a96ec03b07324b7403f553ba3524c4a96ec43725b954e69898801100a459c3ea813500060e62a9bc74b0aa61f4c1cd55358a3e05fca99c3fb00c2115ca98c4e9102e54be3b594a0a7b3035c99293d9015d54b60f791f4a9ef0494a7b552b89d2114c1df552988124bb2a93c257017154961278230aa47093ca90c5a90465547e0a2949302815466a8c8398aa3b0034119551b87fa4642a8cc80727c9545e36785270979545616586a0aa270aec12f551189aa134c34186b70cc10d9636083650e11543e1b18144aa1b1ff43f1550b8f0206caa56c17f0a3652b2a84c4a7094a541e2ab855d0cc154168d483daaa0749948bd5501a7ca5284a7fc76b101553f60bd83fd017217fc41b8768a9f711bc1d954f982f64e8aa7bc057295d4c4e21e9312a9eb083429e81c8a9e7154c8bd54f1878e49e2a77c04308964eac07f81050d1204a48fa54ed823e11aa8bdc5a722f51fee1cc87fb090953ae2d491b4a9d3124ca73c3f90f6953960a5849302fa13a440788110ee21f8409a80070765538e253836105f5538604a81f8a9bf0564a3e54dd888a51aaa6dc473036553660c781910581535e21992b4a9ab099c5a654d382ca534606b8144a997532c9c053d7a70201741f9845727ad533e1f781450d860beaa66c49709a1532e3a587572759117e22f8434a99305dc06254c781b2117421a54c583c600caa61c2a7032d53060be8493026952fe2d78232a97b01bc03882c0a76f0fd49db537d83124df2a4bc0d7292e4ebaa5dd46b07dd525e0a28189292d52e68e38512a96f12440bd81350ede06ca9a1c05726854fbe248817b27de04d2a3ec38928f94ef69de8762a96b008c0fc54b3a5d646329afd35f270152c68b280b8a9030e3ca4054af82fe147ca56d4a1295706cca54d2bb0ecd529e3a491692941529609382c0a94701dc16054a187f605fc05a549f86c60beaa19c3932865527603083f702f6052c8b5c0b522d60292a4dc6e5089a135aa4cc5b5231b02848c654978f9e135aa4ac4d7028a524e1b187cea9235114330548f8432461aa46c2d902554ec609293b0a91700fc2a59489a8da029228cc5190969521e02480aea90b093c0de916ea90708fc02580aea90316d49cc547f88ae51caa3ec43d249951ee1fd8183017151e605080d701fa076e0ed8032a8ef03f434580fea8eb085c92d547387ea15cc1d85471807e153ca37c0a728db49141cd546b8b7251a62db8660a8cf00fca155465a87a45caa31c0fd01fe518634591f4a8bf0ed412685710c3d50aea1580a6a8bb1f84402545b8f4a09c2a2cc45707654f462d781bd27a1515e2d792a528ab1d7c3f954538eb249ac94c5451a6f619842dc83eea89f0adc1314107806e041aa26c5430735512e1c683eea893196c233544780a20ea2a22c0d90869510e01681f6a88315849ac485190a21d22a1fc3b5247e45ca083c43d07321f6c3af92a48203041c00c8100a87b1d8ca1dc757014d50661289418a873155c2ae839f26f6135ca1bc5d507dd50d62528660a867178c9adc6e50dbe4dec9ad8660a8630d843e753e180a24f82a16d42d264d50be8c4942da6be4a92a15c8510ea950a62b093aaa84f0e341d483a707de155c2ae842f09421982a12c5ff106220cc3ca87e1230a508e00483b490a71d743aa879b22d2214aa10c03d037a02ac8ba9184a83f213ca0ec7630eae02a2a0dc0530ac24c52a0cc6312501505e29a85808fd7155440c87ea903f0f842f242a3903e0a8aa0ad1750465504e03782c0a82310b4233540f81f607d29a3c3fd268d50369cd8398a7734ee4400540b892204e29f2c48b27c950263ed94078ebe0292a02c7dd0fa1500e2a7839aa8031d649359186a7ff13a49fec8130fc54fee34186f0a7f31f743a453f7801202ca9fac04902094fce3ea83988233046408e8032a7e345a405a53ef8ee61d9c05a53ed886e0e629f5c6c90b954fa636786390b994f9e0de8232a7cb145c25b518d881a46329f1c6870acd4f8621b9314a7bf01b401953dd8d9e18e42e453db849e4e943b180b6a74b1e542d4824f274a1ee29ecc0ff0d1207bc16c91f4a7af1d243ee83b2a31f093c8c792d8a7ab08cc3ce87f2a7a710f41ce53d184b208ca9e7c48b0fe54f362058073049a03129e5c03f279310f41cc53c7838600ca9e2c4470cc14f0e2e493c187b212e29dfc55b0ac619829dcd16709224ee409a53bd89161ee29ddd167092204e49dcc00f0f694ede2b983b4a76b17fc9d9c8370fc94ec602b807ea75f035c0a053ad806e))) (q (ReplayFast.packedGroup 6 0x47c2335679824a27aab3bc3c5074d59d60ac9673897259c6a03880aabf757ec055566f84562d22b36c8050faa0e5ab35d251014959a60ac94a3abf602a203ac075294556860b495a0accf062c0a356658226142a559c151146d2aae5598abb060a2aaab31c04d2629598602e807eacbf016c3d9565d805a006c081536f809e4dbc0fd4c11985611fc608565b80764ec2b2cc3790371595e29481b8acab0d7c968565385f605129ccc38f273145fe298917eac9f052caed564d80e6102c1df564b822e4ad2b1ec2b7054e04aa8e1c0cb1ed5254e1c08ab683fb1b940fe8f2112a6592c8e186810cf258f296fd2df028958f604b84252c9907f64a9964b0246470c37486e50d0a1a0c340807b03fa437429591432c7a53dc063901292a71ba434086830dca1a148e1964b12a6593ab28c0152969593e790964f2ca107f67908fa5006e07f2b28cfa5006e048c0fec0a70eb249ac042821503fa429293bc057006e49dab27c12321ba58f4024816f264a134c0829069092e033c8a194c102fa459c3bd83710361254eb2591c30dd21b9486e86850d061a0433c809712a63e940b7963d07020dc455b4953812e59349d59107024643740ab803f01561d743aa87590f4a1f743ea964f224a59444a980c9202559460ab803f01561d6c95d83710371254e1c786270112025c28f89532286107424b83c107de0dc4139860504ae452ab27c03f21ba0e64064838120260dc403083f729f63272b26d607228d592e342868302021b9437490dd0d021b240a4964b214a4eac0b78165220e3e94834804101561d743e483712585592e8e186850d061a040278103269300b40fc51c38dd21b9434286830d02470c9a45649808e4c52b21c4532c770fdc42b5349ac763c84b219348ac8f095c1385645849e09ba9a4c09921ba0e041b89348ac8705bc080563ba756441c01d963b0e961d5cb21563b824a58eab21c101029205bc0528fa4a3871ba437286850d061a0404a91c32756441ab20c0870eb1470e86e91c32c7a055c7d2563f83064e8ab1ec14d264a41a28e1c1231e4258ec3a792bb0e9245a43a58757007643740528fa52c7a031c20b84212026015c1b894a10362450c0bb84972386142ab1ecf210076048cb1d874b0eae02947d2874f25764374063838120260dc40d88ab702f605a4834563b84260212b1cc6eb0dd21592b1bc171020158d626496338d061bb2b18c4ff06d61c32b17d62f1f7e3f1c2a58fc8ac5f58bc2a78553201558be7f3854d1fc958b615a8382ac5703cc0718032ac1f119c37f53f183860f941f5804500d600ca5e7d3bf0623014c98a430786220c1c547830515250c1e188830706162f3a5fdd60f1712163c5c24bcd80ae4fc4040431195222f341888bd897af58ac5fd8bd7060a2faab15d62b17b20c345e7562b86120c4c5e64115822a04440195629807601fab13c03f014d58966e080571ab14fd6141828927e9588e10b8ba4946f459c8b483fb146d58862a5839aa91300fca44561f823600cab0ec5790785586e7ac85531f39586602b80b2ac2f1abcae086db101a218a515ca2b2c2e28b423a8a30ac2f11e423b8ce094573344515848119ad585615286a4991f0c541858c8eac27087c10b8ed8aa2b19aca8a56118f7a2152b07c59b0b2233c2924c03f249158361f483df2c171a6434b861a9a1b015c0404d0380ea0f02680c04f01f933fe1f283eb056601e49434a3d8a96153470246ff947a1bfc67f847708e6340a67fcd0108fa343237fc47f0dfe11e467f555b809e040407f82832ab558269c8809aac0f581cb048ce90b3233cab04c5970b3633aab03cb87171216545c156058eaa029ab01c62d0b9158060bb850aaa7754ec3ad55ff90d204d2afec153092204d2afdd1ab096d57e6248814f262557de03083b4abeb0d9c12f53f7849e09cc3d0879f0f2a45a49fb9520abe709cc3d0879f0eae45a40538001016553f612b94fcabe3052c05455ef807e5652942d285015557b640384ba8f971f2c40555eb84b24282af4c3f308ae5392af3c399100e12daaf2c129052603f2af1c75d0ed2029c00080b4abc316a411b55df80ba0ecaaeec1532bb700fc05255d9907a07caaebc70d0e0e0a9c32286a4abab182cae9c20f0b0157462518142ab9f13dc8ea8657229d573635b86b907dd572e173812aab93005401181faab8f094411a5581807a1534ac05377870e4ddaae2c6b324bd570e33784b30db50dfe197837eab831abc37e55bf8c8a192427b8467056e1c2aaded1ff0e1104f609e82fcab7756ec5c48b850b162e0aaddd5bb0b32164c67355bb99e2163467555b98b6a179aadbc6b50e154b3e24592ceab6b060c249955f016956ce24b840d07dd56c601e80a6ab5f000405255ad8a9a45823f4c3890fd156ae2cf87430fc949c61f092710a120dac38455a98b6a178aa19c5b528660fba96ed26b25b9543ea8793aeab4f1274a4a8140ab4b125cac355a387d21792ad0c49d09a5567e1f484d2ab3b01240b780aea78b113c9e2559b894656660b093aeab2f00dcacac15901494fc69f88748ab27054cac8c491096d51a62f585e50d6e51a2a82d3e509165412ac7c5b90b6e11242218660ab1b05ec05a478d8f1a20b23f4d3b70b4e1fa2ac5c21922c156260de81d2ab0f103c2855585a4ca171aac1c0372b03171cabfd163014d) (q (ReplayFast.packedGroup 6 0x267621684649313122ca73495f8b4e18a42e3493f837a56b2498d401014d24ae10b9588923f150c9d5490da4f2432a47bc5432882437486c88d98c6e45e2311c32b2861187631183e10c391eaeb9787ab2a29234e06b813e917b0e3c03b93c6914b0fcca2c46198c2a18641f748838d621b6a430c675051d1d16050809d0cd74cf49b243e385a21a821a7c3ed07c6027c9348260859f1ef43d441e5853207ea097c8f7013a027c097893f0cd626843a289a50e4e21841248247069e24ac1a588a5121a09842f681e510ca57044d4888306d2267412e826d040e23620f2c09f126204bc49f866b13421d144d28727013a21841248247069e229448682610396199416787ad109a5cccb9786a1133a247c30581e50846234a452c26b11062672430c74507da257c2f14745825e24fc04e809f0e8a218412385df133a09aca704861825e24fc33589a11262028404f8861047a177c4ce87311fba40cc135817b11792186097893f0e8a0794b8c833d114a21844ce826b033e22f6486924311792186097893f0e8a079444197188e8b027446c826d133a177c8f982468cd704bc49f809f2392236435582a9054e09743a2412f825e47344d0412fae0a247c49880a1013e0e0419a831f0666269449588a50d6219ac430921f084a22f4486899d025e1c8c91d466b914a269433582cb13121c9425886db2e42216ab82c32d070124c61818931070224fa498c3032e0a247cb85893111b15c16182972892630274181824904da26742ef89a5061224acb82874584ce24321a7c7b1135224c44d286af013a09241238303063e0c940e5893f123e0d3c1628671051a1ea43a2885f10ba570436c88830c5a2672a70d23112190d861b0825c92bf108c4af4883813a00a400b809f084a03344c481ad035e2294441833929c15cd6332859b0d415cce0e589a52e660ce448f82c50ce20a32b99c36d068609b40f288d8ae6319c4147572f8cd60a32b96c68523e95cae170922cae530c4c495893113495c9e34f8f9cae4b044c0c957238cf21a8ab90c7ad051d5c160509704a4bf1ac492f468f8d5e1a3ab8fc36106015c761b08620ae3700a400b883d239207e2b8cc09d0052005c12481fa9263028419591e8924b053cb554915915a09b446049058606028448b91e106c2241c48283131229245e4928917062624c29bcd1b322ce08d411883d926f152c6406884aa7a30ff4a5893d0ad7b0ff4b5e57178dbe1682b8ac3692b6d5a7e248969f24a202a2b89c3eb014202740ba80fb09a15c46359868e8cff165ca4440b5816a04d216dc2db0cfe47d2a2fc3f728bd5c3e19d84d6ae1b1f1c3ad40b587a202d2b85c09d03ca090ab84d39f115d5c1e935807cae0b0d848f057038dd6179ab80c38f0722592a90ec2e12439597eb2f8ef52e0203247f35701acbe3bd4b8080cb1ef15c06127910706f2189caf9827302ee05ec0bf87a1207a43e43ab84a3015205249d756ff884a31528dbc277236e02a2b7ec67d16e548fe91f93b6adf71dac40b56f989220bacb5693732b8d5bde1998380adeb02e4abd8272aa9f122caa756f382b202a2b78c271059a09cab77c1732da15bb60ae80a8adbb06f48c2565fadba597ab70c6e90cc15b3e24b84012dcd597eb7096ce821305dcb0c40d181a2042409a405980b2597ab75c07300655b863d087572dc24a947bc56e989aa134c1f786e90dc6111496b56e78a56143ab72c1bd046d5b8e0b080aeadc3031c7f38627220e43fc1bc821f049e09d4b6fd6cb0f455b761bc9106adb34d1c12b96d8ac7f0fecb1f52e182f64b82b6dc8432db355ec13856d180965b42b6bc24f04e14b8602b92e0adab062406b94ceada70dc40ad9382ada308ec05743d786e60f5aae3c5af2b8d5b3e3138277043e43fab66c2e3044d5b2e9359308a537011494d56bdad7a02dab64c061276d4eee17585af27755b1e09181b8ad8b052405456c387ce00cab60d47708a203fab5fc72119454c8e00a9322ad7b1da441b8600ad77008c2b783c0876b0fd41da53b587ea4ed41da56b98bfe5ade3ce8838ad6b0ffc1e4806d07815ace29a857ead634fe40415191892205ec09b51878e9245a48c8477580ba461c9fc93b687af1b4c18c43d587aa003c1eb96ad05d61dd4b57c79b046d5ab6175815502715aae0bd81b50efa1dec3b89169017202cc1e8800702695aa60ad92e4ad4f0a640f956a582c64aa2b51c223038607cab50c0d5024e040ab4fc15302691a768d580a88b43157c2ac86608b3b1a7441e85a10b3a084c2a181f4ad3b0ffc1e652858dae169c942569b840614c42bb5699882201cc2bc83c0a5bf028425382f725bd5a5e017814490af0fdc42b56958b5247422d6c5a70b5a1faaa2fc06122d21f74a2f80b6853707dc0fa81c5053619828d3c5a905d60f6c3db87730f3604e400695e0a33b01048d387d90f3620ac2a981bd0b524674af085cb05160ba43648346aa5f4e9c030952f0fcd4ffe02e845727fe0ecab49c491029e04d2b48c15b0a36122c9c2568f82ae02aab00c3c5074954ae24587ef22d2146ca50817f00aa54aa42bc7dd22d2018442b80b508a65802b46c3e90ba2135a1dac05d07695a2e10a8080ad1305ec9fb568786f2595a9cec14927395a1635e95bcad0705240525681806e0564a6548078732201c25a567f82b2552ab3ec42d2cf7) (ReplayFast.packedGroup 6 0x121abadc01d006207ca148c29103e95d661f085e8aeaf1a248fa57558c8a19542b557538d36047c160575182ae056470e539587f24e52ba7c6810ad55d3636485ea88c3046c230519b8082466a9ddc155277556d61fd95b4a7df053c9f75479809e51e2a5bc14f296d53961f994e4a7a309649e8569f82a65a7a9ffc3f327fd54be1fb952ea7b34f64b31556580c25592819c03b2681216631688588f5700e481942cb85961eaab73c4972dcd5ab624896aca323053c8c8571b92c65c6ab9ac7232e690f5600883d4a74f0fdc9d3568f806e5a3aaf2c0432bc933fe1588cfe86ff0b541bf54038082500a215c03928050e2e1c5842aa73b14fc9ce56a180865a82b51c0452d455c461aa9710ad371634b4d561d88125872ba5c67d0d49572e08b95caab8b0d54ae245758b1a15d29c6d38d07355d26207819106d20312ba0c04d074d5b0608b924a93831a6c4e056af8ae25ad2b53c29903e95a0e13e827f0b5e08da0eac03f03a958a61c783eea2eb029c8ba8236abef1d742d796aeab4f044c0cd492b807e24ac8ba80a6aa770de413955258dd623daa05c62d0bfd0756053875d0f1607529e9c48b09d14e7636185bea55f0564941d53b2bdd49462a193d288c3045c23096c0a47f054caee9251050209f4a0551f9a3f2186a66bc69f19ad437629a9150a1b3013cb5341d584fe09ec01e81d4a1a74ea49ce95daa197013405750c182ca4aba85ac3c7253941d61e5929ca06709fc13d92829fbb09fc13d803d039d3bb613e827b02ae3bb27b7c6370b8d3bb61b88316925709f413f9524921b0174b1448f7893a05ac26b41fd83fa3bb47ee90b507962434ba08f6f1fba42d40fe8eed07964a742a190d92de61d74415878b11ee41d401e892a9fbb5d047b781fd1dda00fc91f95a71fba4374af780a5219605240a580432066035c24e8141028a0d8c86f90d303360fec1558113023a54bc04d946321820e3ca3c50df8a56210286ed7411ede569c7ee803f21b21d543ac91690fba1f54b4190c107ee01848b9839b2bee52849db824d0a9615c486990df21ba100431e85b50c3d5a0e1ff838f0eb21f5491f97411ede00fc86c839b2752152c21b843d21ba432cb4184970a56134421385df0ba223b41f756838eaa45a4ad38fdd21a60fec0bf92daab4f07f40648eeca47f48fc0fe8eed07924304ba08f6f007e05dc0648fdd293a05fc81990d32b4e128c3ed93af0ebe5a0a91fc1fd1dda0f24860923f2066569c3e89169019254fc7ee57478a3e115c1f984e8ab4f035cba08f6f275210dc21e90cb02ca569a91fc1fd1dda0f2486097411ede00fca4e9746a32701841fb923f23255d1e0648fdcae8b15cc4105743807e50eaba0c1fd01963bb2b9fc3ff077d4e2620383ee87674e241d9573d887a4f92b9dd641014d5ce60708032ae6f13041f75515886e49223c2c057294107f63c290b5007654547b780a70eb249ac3ae879b03fa46140049340ae67122c25c572f84a24a02b94c1592601562e0de854f2b1507f6a8a8f6f0f0a42d486f81fd0c7a436441a90dc83fb437c3c290b52a2a3dbc01d925503f95c661f792d787224b5a0fed71921ba16d42018785216a54547b7803b0736150c2f180a70eb249ac09293c926824e0404290cb00ae43040fe8fdd071e1a8c04f83ef2b66436426090d30b32165c28f8d1eae43087cb65d6cb0eb15c66a8a8f6f0f0a42d401d80a70eb21f548d890d8aa2b545486580c71fba56743c290b5247641d411f90dd2d2a4362b85c5b5047e5c1631e85e4aa2b1e1485a803b27921f6c3a9934100ae5452b6fc7db0ea64e02a53c057294e4d024d0c21f134246c2a4ac16f01ae1274a4a9598acdf1d1c42a55c1847e17a249fc16125511e1649f87852a2956b633e86a2aa6f0f642e34785a1b2087cb6f90d9043e1e14b6b5531a8be1d22a8ac0c71fb9521603e800903a51e163c2948521b94bb61c68443097e4bb249fc78521ba24fca42c63721b124fea4290c1078a0ffc7b7803700f6029c3ae80cd0e8601cc1e090d90ae224fc10f90750b3e523e2a19358a90b3dbca1690d8a8b345ec2a19446927f1e1486e8219127d509e1c4848b07e61ed2715c6f90c351e163c290c100ba38ac7b780c71fba0fdca13874922d2210aa13d30b21b138ae3c290c11c56434ca1387e70ea64c9c86c54278f0a4304716c05d114938aea1390cb006e1e148608e2d1c56125c200852b21b250a483a948f04321d2c3a487750f0e215c86f95891fba18f42a1809f2865509ea1390d30f0a430402e90d928b2437c9db87df0eae565aa2cc0370f0a43041c685b5231a40cc0a980a50eb249ac99354278f0a430402e90d9114a1f9c3a993268f0b1e141e2944120ea085403d966e8f0b0f14a20907528b20ffc10a8039219638b47159485013a01348e580c70a86175c7ee9589284e1e1486994e187f654aaa42c3c52882090aa2cc44b28b1132621384c90bcd51669d594591c5a38ac2ae855728d64dec1ff9677002e512aa2cc38d0cb6110c24c941b20ea436410c83ff078a59dcb008015002e0f04a4083ef22a2175c5a45401808e0f1c1d3519ba3360e6a8b7c21500ae00e48b753c782fe0fec28d848b2a614d9606b8146a67b00dc9d85269886e4ea291dc03b23e7085402b916f810226a63a491690e961e54a4249a5849e45ba4d0d5370fb5)))) (q (q (ReplayFast.packedGroup 6 0xb02c03c43d2bda559ac02c0d908a1600e17595c6b00300349ea57ff885a03fabfec29502015fee9668f10aff31b5c2e657f784a216bc0de93d49b77153c6dd47b98f7220c2bfac6d702aa12e2b51c2492d455fce3ee8e2caef31b5cbbc57f182ee4302befc42d229e03f23b7c14d2fbe1dbcbc857c18c5a5f02907c51b2d22056c90757ef829a06c2bf6c02d1a015fae2d383f50f6955662d383f50f71466e01d91a50aa608543ed919b0ea65562bf4c4912a951c361af870cafcf1f2c18d57d98c72149cbec527d82d2127493e84d6afcb1b0c17f57e38afa0f0abf0c14d2fbf0bac13c57dd8fa6559abedc16f09a55f661bc86cf0e795f5e3ed8753261129064e0810501fe0b6452057d5838a1502be9c177036d5f461289760af9f084c0fc57cd85d6053455757cb829a06e2962c37325891ce61bc86fb0e714f0e36b815b27855f2638086c6af8b5f140fc57c782de135abe2c02d02095f0e1b897c184a209cabdfc61707855346082802d03f520760b094d0902b205440e8574af7b3da4bb98f46aaa706cc0679552af77122cba3577faefe4692bdcd77d0fb15dfebbf87d8a59b18dc96657b786e20534bc2979788fa06c2094c1292f2d5e068d297810fb15ed600191672d255ece3ec97b1905653aaa89c2b72a255ebe8d99520af5b0a0c14381f8af570aac11457a985120a0c08157a780065a4abd2c5a50b915e8e14182870c9619742b281f8af43010c09380d501fd5e7e2b9968c844b0ad40cb4223844a088c160579d889a1982bcdc16302895e6622b84e8af2f0a5468057958fba4edabc9c25118b55e460be9784af1f05c4269578d8b524f9a966c54b0b524b34002938caa7310f4248814f2a71469e2488155234d5e2e4159178a59b53ac9669520ad1b16bcb46578985d204ea995c045044a4caa9e6c27302ee4f32bc3c2992c6d5e160a692e4af07096c98b4e0d88163832bc0c0412eff154cbbec82b0b5245e4bbdc79b0f16562413493e6aeef1244bbb57798372200c25e52c58c721b4496285c8a90b1e2c9359484ae1f4c940b0849d2b3a5c3ca4a5765aeca1732bbbc14f096d5dbe2d4976eaeeb0de429081b4aedf5dbcb825771893a135ab86c2512e195dbe96693e6aedb053417595c726e609e2bb5c82b0b9513a60be849309d15d96bb18276a5175a4436b928aaec749943d0576186e20534175827326f21e7abafc37105d6311239fc7bf0e7d5d4606b81631a015c366b792cd29e54d962519364ae0b154c2e356d5aa220fbab46c2510bfd5a0e1ae837aabef058446955df86f209daa73c15b0a365a4440192e4a9a71fc441154c58dd24deaa5fc1570369513624e96d4a8871274a6953638a4e49561ba81b4a4a3019c03983cc83e307c4a62523f8032510a7eec139028a0374a354eeda6ca05d2731c03f02a659c4714c49102a612e2710c18b22b2387601081469c330fa42f34e0d8d321a6c03983c29be317acb4685e89bdf05240ab93632552430a6eec42d08a1374e05592450731371601f815105d657dc0554dbf8922122c7614dbb837a466a6b7c1bd297d356e0ac93e49aaf178c1f484d09a830fd4aef492b89261ed23d5c48b0b5e539a13fc05d276d09e6249817d026d07561418285068d04e614482850289004e0098139125609fc01f9251014e37143ae823d0f1636fc8c18ddc802710140ea828104fa09fc01f8387014e1d743aa87590f361f248b380130faa0154bb282312d060f6412680c502ee04ec3d5944d080a027c77682791a8237c4714849d0c7a50ca3d5c27d2eca0f6409c803f014e1d548b38281070e09fc0098055080a1d743cd8231049a03140bb813b01921e2c0ea823d0f5605ac6ab47ab9a9e1eac6f74d5783aa1bacbb285a5093a495426a8a8f884a178a0eac03f014e1d643ea875d0f92075470e80c92ace3bb46ad41d5807e0e1c13f82810272029c3aa801300aa1d6c95d87ef0eba1e6c3c5840504fa08f4547923f2eca461411883d307b2169412680c9018a05dc0ea818b1cc61eac6a741d5849a355c3d58e191c1a18f428d81d50c41355e0ac8d571ade3f7428d826703692a3e01f80a70eba1e2c70387ab2edd075637c84ec827324ac71092511b8a075409c8dd283ab24ac71092511b8a09ec91f81591b76058cbb88a8f053236fc0ea85432ed9494601f9760827324ac710828104fa00fc37592511b76052c052875522ce04e41ec9764a4a3545447b431781565c3418b4e639c0e48fc6f74e21ae0a49447318405013e00fc71080a50eba1f24776803f014a1d548b3828104f209f46a0976b0bd21b7c37292d707de122424e81391be13886731814b02924944bb183810c7a101404f81571be25dac0fe8e29093a4aa42f4837907de388491286fb12a14946731803f1c3a5d4405287590faa494401f80a50eb646a43ae87c91dda5dac2f486c903fa149cbaf52558a861bac92a4e639cc65c162a193769cc7398c375976c9cc700fcb13875d0eb21e6c3ea8399087a09fcbb291850b4a5c14731577381ae058c027829902095dc613e827b151e0c9c548576f8192359abb6c5e92ed71694bb25769894e50d292ac03f11ee10dc92a839caecf062c860576584fa09fc8bac03f22e95d8e13e827f007e17942d29174adab027c86081652da9387601f8e1d2ec33bb4b8680a6aebf10f425e575d8d3e) (q (ReplayFast.packedGroup 6 0x4fbc00191ee8f3b149cb2c47778eee1e7498f591580e6102c1e0590f85620a94116990e8e9b027c208874d22b1644e00291849b77085c6dd5911850e0a0c02781f8b21f0a1c141804b047e07cac86c2af04b95bae04f828705120e3cb75590b8b6a56ca3c9d18504a21e4c13858ad813e62b26d3cd8b02f6369ac81c2513205642611e8340b20f052ca0f40938126023c019557baaf609bac82c285050663b45535903849e379ac80c099126963d6029823d31e963fe0b680aeaedf093cbb758e7854a0acc141828931cd63f60568a64af1b4594bc658fb849e2ef2c7cd8f9034a067455d58f9943e06844e758f7aaf64cb2c77c04d047e63d2c06c44b27e912ee1ec84baaadf02741c6804d250d39be1428289301937f614282891bfa63bc73741d582e207526d3c177050a0a246c58d9102fe051c2518da682730abc1598285051204fcab78138aae755cc3aa58f5850e0a0c2b081faa3230bac8c858f380a200ca0eac6eb03a94f7e1438289071e4f7ac78c49327fd4fd60b793f4b1c30e3c03698e0b15b019cc5658ef8946051ac76cac3061a2abac71c16b31c563ae15282b3025502360468091250d63a60b88342b1cf04ac07e58e5848202bac71c49d027163860219286b1bf459cb5658dd81fe0b6408258dba8d21b942f55837b06e3b8a007c14b001d63660ab814b20494fae2a193eb09a162d634f873caa17542c04254e98ef606ca007d16729d2003ca6053bba2ce5a749dd579b81ae0bdcbcd566b82b662d2a2ac14b092659ac1fc80a5001e5152c6bd41109ad284e29d85808beb284c2fa8a428ce71d6c8d48525097916ae8d584bc88771d54339843b0b561ed2c6ac17109ad634e1748eecb1a3612c8d780012f2a208ac67c22f2d6615bc0fb58cd829640dac65c38d02e21bac93c844b275650e4c64c3df09ad631e01b935fa6be029ab6fc5432dbe0e6ac62c031273a0fbac61c759318349ac81958bf83160312c5ec79b2a41561e251818b2b0d62ee17481469c3b387406258b98fc6204c27358b78946062c0a056b183164d92ad5c0d72f354cee248814f26751fa61fa87e8876b15cc31482190a9a56ac1da53b780ba0864b5893b6b16b1b5c25e58b18a6e16faa11d8b1014d20ce2d383f50bfe20c441987950fc2508ca9058b3a8d6619ac58c001114962be2a19588b15b0e340239286b15700f405556b9a382346240bc51f08ae3422274c4e90eee205a6b7c5af2d7235bac54c4572e8e4ff4a3958a78cae1bbac40c11708d54dce22b817d09d2124c0a68811901e20443b887e1310204d2099d37302656296327856aae9f0e4c1f385e72e9e1792ba2c54f2e89628e0a68f68b143147caf4587382b261cac4fc14b20a962760899462b1371b7c37285d92e312f8e1758be29d073a0474182c0a44f1924913589988ae0ec26f7c1591bdd33366668a2f08fe33cac4bc6eb3045625627c8466adc31b8cb705893888a036407f54d185325342c48c15902963b025fdcbfb19e633bc2c98b86a9a3013ca68588f8d0e114432d856a826f04cc09b800d07b208dac46c3750a5206d2c45c6c9299962260a58157205d60d6ab7814486730ce4081575d8a465d72869d8350a561d543e890d2b10f0fdc8f75563886e558a434c17b10d25a4ac42c15702b2431aa68c39b0732150c21b94d0b10714acc16573f80da0f24b9f5881800e22923f5c5b30fd55a761759880ac535a74b1483ccb06b10042959834a923526c26b86df292162061e883d3263d61fe1749364a59f1b4c9674d0f88ae147437d8d0eb0fb0fa426b58338b5e60cac3dc03f30f34d0c05258778da612f2c3ac3fb23dd4d5e2959356b0e7052c829587187ee0fec85c586fa736559ac36c17b2d2561ae1938104b0d31f6c3a99340b0cf1bac2f446518ca211426f8c6eb1be161960bf953eb0c70d7c3105497886e525ac30c163275d617e0bb816330bb12249d75833807e60cac2dc283050e07cac2cc15702b23b8ac2bc2192b11615691686a50cfa135aa49d0c12886524cbb858538d920c6ac04c2833011614609291eeb09f484405255e185d657840068132b09b133c37a584b8b4e152c314938cb0931b24c1357f3afe6559ac23c3fb0f69611632b86ecb08735ec6bb82c0a3df015c8f758418d2e1872bf6c2992fd960fe016801b020960f61418285067d60ee1ec84b4b07310f4889583789163b92bf6d7ed21b160d624b8856a8df150ca37583387fa0964429c853014d60c6bb48146aaef029c3ae87550f3645a4abb582f8eca1f849d35577aaee02da6e9c03f087a05746e9528582ba4a12bf9d7f30fa160b63ab87d321a560ae0ac933ab053052c0be9774a6771b3c99d5553b01605f4aa95827807e134426a84370292374ac12ca2f084a28b2c11c49d02d61352ba8c2992ea160861e4911ea92f059424e9496876701741d9577182ca5dc2a66c52b29995ffebff8466b03f5a6c2fe5641842a5904ad8581d8a3e5e62a6dc46f29b5606e0a581b2b0330564b99c51b2e65605e1759378b02b0ba41268e21894638828d7c5a70c5246bab10c03f2c411f3e1ac83230f9d24ae1f9892a8eeb087c3ba566b829659acc0558138ebe56c2c08c393038a00cac07c52106f206daa9dc6392a752b7e2cc8adeb01b12740a3580b829653022f8c5f109cd16b618482728b5716ac2d6580985aa) (ReplayFast.packedGroup 6 0x45a41e78e0f1dae21a4c94908f210e14ac709c3c9084d383e8c8875522d20f3c422443ba3221d548b48235203a651c76b87590faa0f3c7078e13325e10dca7c8fc7302e031c7ac843b3261651e1e780c91f8e05eca9355eb807e57aac97d3a9073257ae7ac803b1ba7032c76b493f9dda574211ac4a3014246443aa9169046a5a94c308fc702ee374a11ac4a3014246443aa9169127e3f1c6e981772b323d6420082349ba70f3c05c953f04b2421ca4090a0846b24fc7e3907123221d743cd90c126ca423c1748dd30b4a16d4af58234927f41c48c8875d0f36103cbb3893f2d62423c7ac82e91ba616942da823504a242826e9c4a30142512c6e9907ca713128c050838f271153c68b28238a32346447ac94f12bbb5bcc8475191a32253c4847800300020f3caee901d27de5b160638fc6ad2f05b483855dda32200d4b7194f1211e46440018001000a0f3cb798f59015a57747e393ef049e210c80e876309461e548c282310466428417485a52d2e4632aeed4f1211e5bccc9754f1a32238547088497329241f4ca38f59006e3b5c2259279275653c404b85572d8a5772ca4c03f328e3d62c9fd2c71dad521e1209486a3230f3c0538f59018e032c7e38ed7328e423c024993f015e05b40b09071203a4644a7c593fb28e423cc9f80cb1dae031c7e38057079e0904838884306e2650c3b3593f82b664fc1209070b28f100470a8e11328b125c295989b813a56740b7989ab28345a4a8d593f8292521ac9ec2512de60de49a6578f8a565e3a21dc4910875620e330844708690b2e18682cab0d3005403b9417075146463b18771232160ae2d3862d26a55b9e316932cacff062c2875659aace00ec02b9868a60b150c9795247a48e6462951c0a7007e49e483e521fade61d743ad882b23524f741ec982a879f4c141e78fc707f6425c1fe90a12546428c1fb9087071e0fc41bc80cd00da0efcb2c909f0b6a18f48c68427203a13bc27c84f702f65204310921f116959661e78fc707ee421c1fe90a12d6a15e49828f5921461704a00907d007e029c3ae87a5049e54ea982c3cf1f8e0ff48509305211e0fec84b90a307ee421c1c783d30a4e0de41279433213e16d48c68925203950ce12793dd2ec654ea982c09d25460f3c7e383f7210e0e3c1fe90a107f6425c1f8852b321656cc21390a3213e181c31396e702ee4ab61bc93f6a5470f3c7e383f7210e0fec84b83c9078a3b5c83e805700764a8c7ac93410e961f4cab38399211e10dc24b852b2fb54a8e1e78fc707ee421c1e48ed7078a41f401d805707f6425c1e893412cfe1d2c847849731050f3e1e89433255a425c0638f592cb2032498b8ed702ee00dc053875b25760f3c1e2842120fa4c14924967f0292052c21b908f09a6127480e43cf818e0f3c84f92a3084a091c8518639180d4a8e9569097018e3d641e7909f01923b5c01b80a70eb64aec3ae882b07e20f4c213862721464a8c36893dd30521b24838908f30464072c99d27900a2423cb3b84371ab559660638f59079e427c12680c91dae4a943ae87a52a76428aa00d0b527c65002956d2ad211e0f3c84f83d3018e03247ac8ed72b2e1d7441593dd21454ab6b2c9433079e427c1f884970a56031c06484271eb23b5c1e2907d304e1b2495686392145596631383cf213e0f4c1e880c70192108c7ac8ed7254a1d7441585c70a865964847967f288e41f2b2cc62701923b5c1e7909f018e3d6495686c932665332a19d087018e03247ac98c71dad0f3e04f83f11c2a3844b2c908707e60fd4063909721423d642da863d01923b5cb40908f092e642cc8c852b28665d3c83e85e1079d5966c9f909707f2428431e809f290216d41e88e151c22031c0648f591dae596480e849d094a129c84781592b2e1d6c8d497330d92178ca83993cb27f031c7ac9941327e423aca1d2bb27056506ca08073071e027c1f8849732160fbc85085b70ba6108c29583c121460944aea8529178965060638f59071e027c1f88e151c226504847849707de16dc2958427078a41f492483cf086e1b94a639450b283031c7ac993f82b2032476b9597024a1d6c95d879d214564f6989907cb27714ac24b86eb327305c426a57bf8a025efac9bc5050c4164d69c1908eb263423cc65c6eb29995966c0b80c71eb264c404f817d326a530400196590eb64aecbba90a2acb3385470895db2cb241f4c65908eb26b64c48b3877b01924c1c76b5817a0e2031c7ac993106e264dc3aa87590eb649ac95d9935006e04949c081b1210e05dc98b824d302d64deb47993581923b5ac4dd89b09a964ce21b844b249241f2c98c14b325f031c7ac592d82ce5b42c95c20d0a7a160ac94c17b2a7d649e054875d0eb620ac8d493c1a782172ac35c17101ae61aca2155dd808603fcbd094d7292110ee0a983872bba493421d9488b24b0b84c91c67b0d49205635186ab0c8e0aa42c046918d2214c440a56538846179a111c0d7025202843289921238a01149c8965301ea049c1608223038607e4019868725ad594e06b91c528ee5d44228842f2ca519463218650b243197c3258450b23f158483a591db23a647c65b871f1a4d647e38e873519916476398872f0e2e32ea0f2c04f03c9646e2db8540b2330e34ad954b5808a52d404d44fb89f613c41f759178ac2014c0fb565982a6029298fc05702f6))) (q (ReplayFast.packedGroup 6 0x7f2498c4bb1dca087c498906f2d9656c2498c4bb1dca087c01b9441078a24c485c45ab86f207f225dd0cd179a430c0ac85ab219e12ec1e5948b215916ae5e690c302b2615c3398525215a0f2c023991f074e41bc21b85ab2b6112eec2b8bcd21860564b79875d0eb620ac8d484bb0ce642b2b01c5a72c0512ee94e80470a860e9c2e584370975615e866917d215a0f2c94e8543302e433cc8f947520dd605e5e690c32f371b3c0fe52938c62095c94956c987c2178ab62c63b2bbd19ce21e81590ce657ba8becbcd2e52430a041c03900ba0494041917d30ad532e4b195ad25e5525e225902b80a259da5e6d4cb02de032c77280c71faa525c815817b2d8a42b4866803b043e2f3468683d30e9647443e990cf2806520c83756c5a92e40aca6580c71faa05ec0ca80cb1dca05bc024959d08964eac93c8a4108420494866935d09b2087c4eb868116e62e3aa93c3fd2a4d532e7b390cd29963f54a4b902b02f606540a596c5215a00fcaed948b293a1d648679489217249ac2a7838f07fe41bc02793b11dca01b41e488b914d60efc4e080332d76520431e84c3084d5b16a658fd5292e40ac0bd844b00a249e4b3b83cb30e23b9401b9850a997525c815814b2d8a42b4064844b00a23b94b3b8037299642e2b62c0c91dca5b14866565786f20494b2b56c5a92e40ac0a59697ae42576a997d32f0ecd558e30591bca92f558c7ea96c5215a031c7b3803f2d2e42e40648ee500ba4d043a587d3292e4ea2ab1d69721725b14856849d01625b2477280cb1ece00fc86080d702ca543c0bb819b2a7e558cbd056c9ad2e61c4b6290ad00760494bf891eead8b4b1c77281252d8a3f5493b909f1ecd5b16b62838d28995b16b4b90b9080a100c7ea90d123264332b4bd443093a02841c783ff07de1b0c17d836321815a4e1de8d032821586e27c9410abd70adc12e55ddabba43fc31d9106abbb18e431b9102aaf720f407e5577ad924ece9d995018c5215cc2d383f50bfd53e6307945986d21c22a2bc681241615b2a04c65f2569428e84391d9212f421c84b508fa1464764843908ea1471c5c38f8711198d425e3958d3ea10f1cc438d9086a11f1c5c3878cc2a10f1c9c69e507d8e1e1c6465c50718566197c233501d8e2e1c7c5fc4fc79ee2018479543cf879e586a7acc03f28120e7276bc3cf2cbe374e2a68f50879f152c2a78f5a84f3093cabd8842816f515c83e90a31eb202dc84b9071203a124c0be8279211e49e406583c51dae147c9ff908684f309e43b380b7212e41c480e817d21463d641e780c71f8e4e8c6e94279a0e209e480e5071a1463d64a2b907d016e425c1e781610196432c0638ed71f8e05fc9d180570ece4aec84f9071211d427e225970ea0e302dc84b817f21463d641e7848b0a365aa4838824127b6427a13cc14f016e425c0be851b0916428c7ac80490ee64aec8d4969304f206cc0da84b72e66033c0918309086e5a5c07f5457a1463d6405b9097079e032c0638ed71f8e05fc9d18057287763043b250a3a876515c84790a320fa1d643ea93caa877428cb13907ca147428c7e380b7212e53e4a2c83c5210e4e9ca1d87dea8b3515c84790a31f8e02dc84b805128b153e6a2b908f21463f1c05b9097006a00dc76b83cb28b30e9c21b9190a8af515c01f8037327e41f2a2bc0b7212e428c7e3817f28760f3c96dc76325b54b5603d80cca147428c83e80c91dae00dc05b909727ae421c1e280a70eb646a4c9950a381923b5c05b909721460564847814b203a510c86082e902ee00dc053875b25761d64935875d0f36049428f9033261206dc00482670461428eaed875b2576032476b80b7212e428c1bc92d4a7fb12740b284d2a547184c1078a12a323356c0ac950110160004850c75f2b29398e253979a9c2b22949fe97469c23011c06b8165089653bc707d86b11ed21a62a196628877598c86585e109ad08d62bc93e28263011c94e83a70d0e14dc2b340b7816e3d64b62824f046a427c05b8f59079e032c76b805710861d8c3b2879524d654840029340816f04c476b8235213e0f3c0648fc7016e10ec83e40b782623b5c0648fc7046a0f3c02383cb20ea0e9c34385670a6a5ad4843806110d202dc3b1875725465772434c1311dae03241278fc6887757ac1d9c24f2aed04c605183cf00f64a9401b875d0eaa1d643ad875f0f921f7493587d5257610ec83e83870802559c924908f086e0ecc24b852b299a134cbc790870d9205240b29071019a0e3c80e97b706e2027c1f783190b4a04c43f9443ba54a1d64935803728ae01ec05180cd013e08d484f92a50eb249ac01b98170eb64aec3ae882b2c9a645422e812508765164850443b846a427c70a8e110af2428c90f83790a52423c0dc84970a5664640a49510846b08d480e8e0f211e124421d907d23221d64935875522ce45a43ae879b079e21a40a78fc70192031c76b8f59006e605ca7c863d1cc64282c0bc3c528af4e048434e63a8ae00448c24e0f846a40748c8875522d20f3c7078fc702f64b6a707c497087641f42008235203a3854708809f2896563cc659816887757ac11a901d23221d643ea843b214216d431e8e0f1f8e031c7ac98170736150c2f186c90dd6423c85185271cc553e620091910eb64aec21390a30a560de4c9a4e0f8876428431e8401046a40748c8875522ce) (q (ReplayFast.packedGroup 6 0x4e1aa50c17f30e950f601f943d29415f6e22597daa1a7125c869595b893a34aaa36c03b28da4a92867c06107ee433acacc6a312c619e42f15957ab2e056497b4c5f98aa1c8462f595582fe549aca9c2050065654629c8032b29f0c2c430594d8d7a1c1a6f8c1711be1652e31e8426a5eb00fc97a91aea33f027c208919e83af0b84c2a407d807201f20e8c1d7000a07429ecd94b27b23b4aca5c217042a3c22a02c5530a9a43ba8d2d3a7280a4692ca4c3f326e5204628f849302fa0fcc4089798a3c719148f159478a720722640cc81060a32e2c9fc4f929d94f0632d86550951086695b92652781020e10c808286ff0dfc081566d887a59b425e4b41967e2c6c2fb8b409967196c3238450995f044c27f8196995732cc655846f195d64d62c88ba69a570e3cc9a4bab82fe05ec82c4ba3974634ac5d2858b175534ae2cc85931a552e8e2cd858f0b2a2e8ac9ac3ff07dd0eee4e0803307760484235593380f604aa832c1fd05d64192c98c1cd016d521e0b69486b25f0ad41538226934300ec4d053b58b5e18c49da478dab121e348bc5919871a5514a5d58cb904e45eac60c77710151e060a794b702f6000c0d987812761555e2519599103a0634c969556a8d3510411f85612836108c223844f28d16226aa285d728955c6636f85d10dca5c62c2bc149249d605e251936530c24962bf5c5b5081a512abeec051071a10041e59075074e1a1caa2844729755ed61e29440aeeb188430d820f0b055d3e24b93ab08960e34200978f299a512c34095cd0baa1bba96ec7d325b950fe1fd8159287d5cee028950707515cd60a58a370eaa593ab85c17d0296484cb2757078f0a1d943f08e2cadd305fc9ff4e2787be389ab51c03727ad5a2e03094aeac3714acad7c401084d54aec16874aaa23096c8ac550f876e161415d924aa9af0a0c16b82c0a99f0d740cd54c78e3e34a28ecc405084d255e4b5847912ad309647d88cb04d2238a60dcc2518362c0c2728c2e984b309458084dd1619309626f84e11849421e84791d9210e3312a4ac2a9057604aa1e3c047078e01b404d524da49a50e610a93d9843e02da926cee7042e3b328e1c553016d423e37c908ea0fb1c6c83e50df871a5d3a495c3891255436e0b093d890b30ff442c4ee58ab23b9286ac0d72a1d431e24f94c6a17b19f46ee50b185a25cd2817c11f2c35046e08d94d69fb305c4b744f6b892e437a774c0a1299d389e1c6943885375eb414d4e2587d25442420c6bd07dd1f9e10f80868def1bdc77488412162389c02687e7074e10dc7129279218e149486a821f010a1d3c3fe8f6b090d1f9e71287e7218e1bdc77488412162435410f8e270a4a02143a8874f0e861ff47b58487086e598c2a185a30c7607f27b5c69f03f91f9e42090b108961bdc774884121620f1485e87e70976125c29597db1c4f1bdc7748f6b006e435410f973b1c4b1bdc0928ee89207085401b95b122c21d6400497068def470c42090b11c4e38940648fd90dee240c81750d18a4a528a481c0a31c4e21048588e2501923f6486890db0806011c1e583a720ea1a1c1c6806d2d6a0efc29a857d085a19849758249049e4934250870107de07f41c089631205493625d846702fe0adc08f921584ba2be2868d0d5108242c402383cb074e41d40648fd90bda464c85e806d2d6a14d486e941728024a5c07a96a2a05f507c85e4841870e52547b5803f108240bcc4495db249a1d543ac8437087a49ac86390d1217a0e3c1ff952b1fb228dc9d884bb1dd214ac24b94cd07925ad421395af07de485447655af8c4e15c42d2860529fa436aa95d4951ed62104c4495db0eb249ac0648ee9024a4d8486a50d1a92a3dac42098892bb61d64935902f007e52749c08fd901923ba2420d4951ed654ac0a4988521a21274a21950f108207f41c08379261e18ec86a552ba92a3dac1c395db249a1d6c21b843d2576431c9fe90c10a5605dc25d977503f95256a4a80cb1dd154760bd8525087a124498995e72f6a2002a4ad495218e5964a8e549581963ba401d81252a5610dca4a816f018e40bc7ec817b23de0fec9ab84baaa575034a8ec0c71fb1503601d940d276153be06b950f04454ede01c93b6a6874d0cacb543faa564f1c3aa95ae8def011c0a4838d21a26224c4294ef0dee4eac2259443014204a40828363272207c2868c0d73111433e310861b049a15c4a1f47e780ba22943f3876b219e3f64a9f963f02ee430481750cfa7ae00dc0638f6a8177093c1fd8183274a54743b1800b017543361c497ea9b933ef46e48dc7277d42b654b8421152926960008005134941be0bd8a6e9fab00e4b454f67847e5672772c1c50af2646a428c65b0acd12ee25d8f67219a031c0658fd51dca087c42890ad007634343a587490fa645a48d8842b07364d1c867906f0a865c2c86850b9847e1792428c4bb1ece031c7ea80cb1dca015c86688512396150c85c874b13524994837944111b2433a85cc4bb1ece032c772930b2199214686684bb1ece032c772821f018e3f541e290b9024a214404247938c621e4a9dac57304a24ed28bed1f904b9430e30d91f926a92f369a397dd0ec512ee25d90cc92630054b4983a6897712ec8be90ac897712ec77280371262433c31b80a7285a1d7485c882b078a2f349ac8543302e17325e6d0cf179a430c837854d27d2) (ReplayFast.packedGroup 6 0x2fb20ffc381063a0cb447288e70cde023c181870f0d5e570c42d884d07c62f6c2c9847117ca2f7c69683b72401076e21a866f09660d541c0832d063a0c0c16c86b103b6481c5ab870f095e570c42a87bd10be30ca0edc6b104fa1a3433784b307020cb418182d103b60d4c17887c10f862174441870f0882658cae781ff0eda043460f841f17fd11061c0832d1872107c60641db87020cb4198830305b214bc91486b103b62c34ae19611088114be16c920688831ac438795c310aa217c6198b07083e2bf221ac0f5107a0e04196831d06060b645a58c1517ba0b44358843518321c3c22084ab0dfa1efc431971109b614b221ac0f507020c741968bdd04fa20f460a868d0606658cae7843503fe303c57f835305e2043439f444181ea0e0418e832d17ba1ac441e8c150cca0c0c16c8883167a21521aac0f5107a0e04196831d06060b643348b3f06aa2d2c60a8bdd2162199439194b111050d5616c838106060c74196883d01ea19a459f866f06aa573c21a84410e4612bc858884b101a220c2388bde895f2d145448ae6888319bc41e808f07020cb418e830317d2308413e86b10d2610a458482f10f821f0c3e687ed10ba14bc36e85c10d120a6422083950ad910d61af84ff0e16398ccb643558cde20f41c0832d063a0c0c21a8be9187a1c441aa96170bee17cc25744358e4610d442d8855109a1ef442f90b116ae2d143578c3305e22b9a334c62701ea20f41c0832d063a0cc45aa8c3b182e2fac168859b0cd22d0461f87170d6621243504b4187020cc407a832d182e20f461d95cf08e2308a59fc4b3169630545ee90b10d62212459ec7bd0dfb0bc49148afe8d671ef442f838106620c0c1aa86b305e25714b8886fd025a136ccb68b41167e64d42f98b3c98675714b88812d09b665b221ac66f086930c61d3856a983b63347b94b91815e033254cc6bf2331023e07a808e9207053c8374625849e24921d5c6cf0a4e30b20e3c5a92865023e1c0832d065e03c4057808f175a0e04196832f0662071c6058c1309662a620e3c0f107020a645d683ab038e65fc312997f038e0e0414c83ce811f240c1c080e1038e023c196832f063a3074064996511a6032c5c84c1d92060e0414c81c7011e0cb416c8c1d018e2b347aa8e97042a2d3a60ec903070203840e3808f065a0cbc18e996511a665d45c8cf2f1e8605ec5824903975a03c41d583810532071c047997f065a0cbc0578f8f1ee6154c7aa44359106570c3578bec838f20f45d6808f32fe0e04196832f063a0b6407880e105322b340e38a9530e6234cad59965017a10d4a7a95bb02b244c20e3cbad01e20eac1c0808f065a0cbc54a815917220e0414e829901c203c4051832f063a0b6409182831cba02dc9029405120602844698b0b1e120d740e34b9185b20e0418e832f065a2eb407883ab152a0564047838306ba234c41a98cc95131ac41789611110529fe1e78625b146374c7bc44b18d322e8c72e44af979664d461944ad895e189425884ad14fd12be5c88b9f095e2a22585d5ab1cc650d2312d96f150114f61f696c2886b0fac1f2803283b72c343878b0a811f03840ed8381065e0cc4047852b229e10c4c6b408f85b2023c14dc2b90705023e0ed80f507020cbc198808f06be14ac9aa84d6811f0e0414e838106620cbc0ed80f533065234b2498c930fa1454cbf832d063a0b640918283086a0e4c04780f128865674352829b038e0d741ad83ef092e02241c98033018a14f41e186250c7e2e8c05b919d183a43dc872903b1fca052cb454c1d816e3074830970b227930762a98c13186211c460e519d9f3a46747bb41c787260a0cc049391038e00ca14dc2090451023e32a83930cb6011414d808f33070fac26b4435a6f610d2cc0d92f0705076e1c0832f066203d426c408f808a023c0ed597f87026604a46808906620cb4cbf997d0bd216dc14c81c92e714816902998302b23d1acc1c14f2409660616c962cb2ff0fb42f4597d87ce17a2cbdc4010a1d0bc61a982f091070c3c4415835913622740194acd812a04aa564cac91599339e2c195ba958f60d456347f78fee339acbcc1c50cc165decbb815b029a40dacbbd0ab029e4092cbac2d9019604aacb9c00927a965c61279760b2df2e342598b9eb2db0d740cb57e380ee1024bf1596b829e3eaacb4c14911a5628e1e78f76a05b40b4c518f46a05b052c0ab902cb2cf659c816814f2189659e0ad814d20a165961ae9926959329f42c98ac8886b10d43638660b2c71a5c1af9808b26b0d6c34c820f3011649e69781928fef1fdc678859519dd2eb604b91569347150c5d689a297431c3c5d0583594fa16645664ce799d6339c2c78ce89a5f60d409f4d2d841a649a5d6c5990b2a23724d1c8df1362165c4d14ba397462eb469799351a59649e1089738970b2e1c2c68cee95ab2b545c2859119cd2e165c18ad58b12165c5c24ad38dae649a53aca7515aa2b4c2728adc95ab138426f8ad494eb29bc53684dd14e965861db92b4b2a707c4bab573981e25ce2104c20932a557d610395f4a8bb5cf4a2e88a4a9d311dcb1d4a3782f628dca745343806e4d0aa99c17f0a36122ca99595f87d2144c30a9458b2bb16f41f750a1a142202ac3ac3bd077e14d41088661282e129c2de9398af8f113c5e75387892e0e3404e816f2756112c21d97c72b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x189c1da85ad0f82360c3348d450b4e171c4d2c823105a45a43af951b11e3000405347c1843e015c4418db332064a022d6cde71a961f046c584b3a54a458c8bd43b590c60c2c25785c101160ac415782650c4e197432582b3076a12cc02585430aca640cc2d956f0476015403c83c50b5a352c3e6c21f16b516b63e68d831aba0ff4abc918f10461e7c2d685cc8f9b087c3e643b5895e189c29783b511e2153470d9625110523c625785c10c9619742b3852f32062d7a1dac5c10c9619742b38de71a9637042d383b523a2373c42a8dca90c712bc32947c3895e189c3e18db31c3638dc2a988628f87095c1fe85a70bfe20c43ab92650f86364ca798d988617108c1578659095e1c2418582b104ca189c15282b31cf6377cc218e7d04ae4d1c3b487a504e6109462f430bad6a0c2c2578e7b1bbe3924473c0b70be75b743cd876922a50c2e04582b1055e12bc13282a5008a1bf4c2d85dd0be639ec6ef97a31c46095c1e583a706e20dec32c864b050a0a0c6208c45061a0c2c629984d153917ce04586fd008a616c2ee85430c4e08ec2f94863895e189c4258e813066597a2f9cddf1cf2212c6d5408b895e194c15282b1045a5ad410982af04ca189c325808b147e108c2f9990310bf31645df8c5d0bba162c62b408b895e0a94158822d04520abc132865d0c96217c2b2838d03d212bc144990311c6022c0f5485f8c4e12bc10982a5056208b432996b50be641d4473886310be46bcc68882d1b9e1e9cb2348e7a0ea0ac415782a505663a0c71b854b26ee032c6d945f39cf6377c2f98e489107095c1fe96da90c7372c2f98e2e90bf378c2f98e4c8dfb0114bd646dd80c265022f9c06107ee095cb6d44af8c7a12ba2b6c379168d12be36e85f305620a94257856d1cf208b437e821f1c9a217c70b80c7007247cc6f1485f9d0a0ac415782a5050e0a0c02581f32dd608ec12e8de3049e0df437b837316b121768bc9267108512be15282b10dba08b42f986270cba192c35284af084a031c211885d0a5e159cadd91cb0c1228f45d48b97174e1c646c296951c79217615282af07060ac411686590c960a1c14282830396012c25981f32f4602b411d86ef10ba36140fe821f06e22daa42ec2b305120a141578d2f05060de442e86d1320a322c1858c7890bb196432f8dc92d1237ca42ac3c5239512be73e82a505621b7411685f30c4e0abc1438283018e108c6ef838306f2215402584b303e6150c11d824f095e388a42ac65d0c9614bc2b380b716ee472c2a98e349093462405b46fd85620ebc152864b0d4a08b432e82b10b06192c15980c7084601e4add956f0ac91b7606585f28d67171c2a190748be71b7431e85f30c4e1bf4359821310ba215412782710f421e7c3ab879522d2212242acdeb243e0de46ea934f007e4b1c6e546b38c4e17cc31e86dd0dfa0a1c14186b3008a5e8c0fc83cb0a860e9c42a885d9b6e362c6d392ac90ab212c6f5921f08963752359c6270be618f436e86fd0c9619742b390750d6602dc6e08d93147a212a359c6270be618f436e86fd0c9619742b39075054a0abc1c188550d66377c71a855310951ace10b86b290ab192c32e85671b6e36ac76b821706f22dda3e1c0a72b6200fc70246fd9b5e378c742824f06f257cc0bb817b02fe37f236ec63d0be6189c37e8daf1cf215b436e8de28dfb0a94158822d0dfa1f0c6a28d4b109745e4411882d22d246cc3af8849934a029a3e1c7c31092362a3e1c7c31b5621269528825af161d723e1c21f0f851f36b6d827107a656143d047c3849e45e43dfd76304e11bf63e086fd0cd3150c15882af054a0accc21854d0a9635643348d5e8dfb1bf46d592a50eba1d5441585a90f7d1f062a18ddf0a9a152c6e086691b951efe8b485c90d921bf473e93dd0da2396471198e31bf258fc735873f8a56125cc9c46fd8a8615342a586fd0cd21b746cc46fd9b261b7612792808cd3014cbd645f38c7a17ca2fbc79527cd17ce2f9865d0c960ac415782a50d4a17dc2b28669019208b4bd1852f048e2d3c5a98425147a2d341c18e7d0e662d1a334c0c9003a0054325865d0bee159415286a50be6104404f82b1045a19a42118ce72b765934302860b07de456428190708d6728f41238b4e8cd30a94158822d0c4e35dc6d58e35254a16a43ae882b2e0a644405b45f7854a0ac4c56822d0bee014c297824708462d222fbc5f30cd216a42fb466988460ea22fbc2b1054a62b411686270a8617dc6bb95831b5517deb7598ad0c4e0abc152842307060e9c2fb821f0cd236dc1bc8b6e8cd350b49a883791ca517de6a28d85243e112c6b445f38c4e36bc74280c91afa39e41bc93508adb18f46be452fa8720ac415782a50566610c10b8d588967012cbd644af8da20dcc41285cc895b093cbaf4441849e5e3442743e38aba6462047c08f22ad03c687a8ef901e242020edc14b20ad03c610a84ac811f0e0414c838103b620f40478689065a03d41f18435011203c221ac8f111e611ec47f43e3871a0e4c2b540f1811e038407880330a7203d434480971861076e16c8acd03b50d561c182b504510d4e25195aa85e30f2c1c242d1b0fa5c0a0edc381065a0cbc0ed8bad152907fe1ad838283b70e04196833103b62eb460541db86aa20f41c0832d03b6109461a41db886a0e04196831d05b2076c5a281ff240e) (q (ReplayFast.packedGroup 6 0x120446b4885839a22fc0ce88849127224c44a81cd114d11b659f91d50e1a195c35e939908da28aa3a6c35f07060b7430691810846488c92e8b3f23aa1c3435e860f23fe1d34012801d0136033292ec35f230218341c182ab05ba0b84211922324ba14042128a2aa4bb49741f39684a4bb109420e850b18760e4492e5223803e005c04d9222a4bb34ac95a460da8020d7c1c1925d055646041c0833306fa18343858505273647fa306c60d0c0e1c0496f8196a8030d7c8c0838106660df4384939b0d7a1afc1af838324ba30ec38653b38a160fbc1c792b4a73700bc00e80fc86fb0b54196837ca6eb494cb41534f8c36083c31053318ac21792976d92b0b060e4c01952b39e8e5d447b452ada2365cd482651b78a4e61da8b2c445089a4cc2421c37102ae46da1d9c24f076616a400280010466459442151f5808256228e1c54b238531660208c58a3e7011c1d340bb892602ea403c43d100d47762d49290a2ef1d74ad85161847a17aa709c63b042e384a858c1493122055c75d90b122c10b4637582d0a16345dc85893771d7945de8588ebd2a2a45da8ddc1bb2f9d467611e98b2a2ef150c14c804f2f0e041459e81110a21458675d90b11d7a3ae48b0854f1d8945868588ebd007e0e6cc0987daa16335546a8838d2756112ca4b854326ae3afc7628ec32a5e3a8c04f84051dae41bc75c95b10eaa1f744528009042e4582837d3ab18664efa76bc49b2b9a135a168d703183e0b42743c49b09ad3a1614c983f1ac53a0e37086e72836158422399791ac53a0622786ec9cf7347c6908727196939e64b195ad262939be8b485a70f6a002ca8d4e4da76651fa70bc2172e8920862a788209c27093c8dd4e05a6f65b526fec69b0d320ef26fcd5070bc534a69cd93609a4f349c6948727197537de2bc97d49be74dec22192eb2895374e15582a703350ce619c80fe9b9f01442258e0e9b935514bf54da785aa0b740fc4d939ab2179a6c1d51f23d135be6ac823d32f9358e11e81e49abb05b4b684d598dc21b9c96b451989161b3c28c4d2fb25e4db2696d1f505ae0b545a34d0d842a00e45d44ce7ab9a4aca63cc2b5054e08b262fc03f0dd651bc2f14c598a9e562262bc5032cf5314e2da863d32b13116251814096cb169c5b249a5934a45ea620c165093a430486a819a987f538c4694c3b88020fba619c0d91847013c0b88299088a0412610c401093e0fba60fc3e9293653725d6c03f1759305e318821f2db1303e02b89a097db093c9664be592c61a7c5d7407780ee15f41e04bdf8c7a18825edc57304a235ba419c57304a220ca5d6d45f2c092ea602b8d0d0ec2546a5d3c75d0f365b725cbc5a926a52dde22492ec96d741d429a940096cb18a4ac0408180ba54c40404b63b226029a5b0c03f02a61244af34b5fb02219821a6c27b069a45dc5864b5786d21ad4adb82630de2642c3774b4185c25d2a59fc35f26a92cf614c804f2f892c36338831305192c26198837c82430484b0f4affb29a48942f34a89a9061584a0d958f099e5702434c43710d128f607f8103053205d2431c3ff1c251fce2d383fd0fe5217e42f817f02fa37547378dbc90bf376472b817b1cde37da425c2850512128cb3347cd82f6053453347c1a11e428c66546698c9658522d6c0cb321d12be2c6993086171094672408b81160324257830b0b5a39ec74382a50c961a9415786590e12194c1588d83045a087c334841f0d3e2d4c5db8b9d0bbe1c4c5dc46698cd256ea185c2af0cb212bc2d6870901160ac41528383084a032411687cd0f8214bc027830a8f9b0a9415885ad08460abc32586a5095e194c12f825110bd1f06152864b0d4a39f41bc91dc8cd317745a4430b86165eb22d6c5ad0cd236bc2578e8101161f047268e790f8603246be47c3806e1dd23e0c08b095e194c21199148f1b00fcc2546fd8a364f4a334c5ad011612bc15882af04be032421186691b6609446a282b1054a08b43e68daa8cd3022c21184af056203242d48627054a1bf46c182510ca608b43348d77322a171c6b188230fe2540237ec08b084612bc06486590cba16fc20286270b524a943ae882b0b8e150c3cd8755013e0ac415282870506194c11699150dfa5cbc72496dd219a02dc244937503f11bf6727942d1cf51ace2a6878c8b5b031c04543b5878a6452185c5dd30b5022e15882af095e099432582a50566218c185990301160ed43e08e82876b022c257886306160ed4b5a85ad32060ac415782650c960a9435991931c9a367c352885f30660f2c71746b381960ed2045c627095e022c431830b076a5ad42d699031096032c2e086270cba192c51e91af0d66159471786fd0ae61f0a359c5a70d6528f6411882d0fe265043af95010002029c6cf484b85620abc1328a3d0dfa150c065884b1b6528f62e0865d0c96159c70d82170a9a2d7a2d6c863076a5ad4185808b05620abc25782651b9e640c2578de70ae62d845e382171b821bf42a185dd1bc65404a818830876b218c185808b05620abc25782650cb2192c15283b50b5a378c6a5821f0e121a946f5990316ca217c5b1841f0e322d722d6c3b510c60c2c15882af095e0994313864b054a0acc51e821f00ae220c74186a5320616b251ec3b510c60c2c15882af095e099432582a51b0635f412b87c18d4a16b6211885e876b218c185808b095e) (ReplayFast.packedGroup 6 0x3247828315049a09bc10f9120862b0e3c1b880c91e0a02047c48157004a0f74062817725790916c8088d081030f9c00e80cb01020c5412280c707020904c7283372ca6179c31e832f17520e3c46a943925f10c56040948711b509164758081019608fc11588d12872501478e40819092357406380cb10920cbc040824507ca00bc1c781fd11d602b46c181452a3e0ba418a894d12321b5c0f789410b86251421284d5266a55948894d8381962124197824503fa23ac0568899018e463c1c7814d1d9641347dd80572876213a18ac3e5005e226418a8d8312990cbe1c096d104760cbcbad82dd18f20e0a5d4c2dd330102060408849a31e032c424408181963c841c7912500ba463c1228d5d070224d40638423202625140408269287645ca040c03b071e44941f383dd01022ea48a54245848a0dc46ae81fc848b091446dc37103f9091600e98ff0196463c122816d018e236c8528f212476404a46dc01d005e0e3cbc0908b1dba3f3402e884f0ec64b743b24849871a0e141c7822b109250149d188daa80b087c10b8edc90933c748908849228d4e8e8e19404a31f032c1c6918f018e3faa8c7c38d1df20e3c875805d231e4104c94876524d63f548408d5d03fa0e041b8814d2961463e1c6838f21d60fdc02e83e5003a0584acc881d015e05dc17493a30eca49ac7ea9081047e463c88354bb834a068c49e52958d320ae415e8697252952c644c80ad11d552460fe838106e22512a02c54f21494dce890883522494be67828eb71e3a464c79152b3907a040a92bc47d08fe2e72658c4570842256264cc393071a0e4471e8e412dc125f64bb897d192f0e441c7848108ea21ecb258972992b1a042b24b61887a2d8205ac00d0012459c8b480b483db103c04f84a132b9077e0ef81ed0065308e019932b03e20722034c06d00d24ad260fc2ab24ad2f7ea978f7e961754342424ab5b1da0c141898ab4913f30045ff8475181113a60b88e8489931924c534329805e05041948146896f16d42018bde87db52a497241999b5a36ac2ac855f096e4dec2648f8309d2227c7a383ed09aa05c47b481991f2a24a628f994883330fb46d6855f1b5612dc2ac937b09d21344222946b09aa05c42008f6906e23e844b183810a52066449e83ee87db36ac6d684b709d2227c7a384c91f06157c2ed85e10baa1bac36f8fa11ed24b5c2d0852932923e541f68c20913f15642af937b27fa0594222971709a913a62648f831b5a15642af8dab096e4dec2958fa11f2a115c2748f47288643040b289bd327e52442228c1f0b42398c7b48375113e50d47cf86fb070232c244fc41f0702326a274c4c91f0612dc2958f9507e614542b085592f32124c0be9373101e38547b48771000e05c414c823d2c725e241a344c99b5a15642af8dab096e4dec1c783ff09925204695943728a252ec7cf85cf0bae111461194cd2ee23da47ca8aff1e8e5f941758fa112c61bec64b8c950e463262264c4c90792027c06643ed87da12dc2f39703280a02847a38f6905d60fb42f391e91f4224b4497872f1251132600f84b71b5a15642af8dab26f60ffc1df83c108a6227c26482991ed213a421385db120b134407d84d489d302847a3809f1e6614542958f9507f613a4bf044c987da00a4013804f03e6437431e994b0bce13242668104913f02847a3809f1e66178411e81ef1ed2093c1758381120912de2b08f771f1a10f46d68dab0ab2157c2a183970fa21f5c8b491a90a4a52c409692b31e664be425b815b1ed25ef458582f30446596474d44b78142035c7c685251eee10f40278dad1b565cf425b8f9507a2122462290d502ee4e8c74d822302524e4444f81052ee6654a97cc52525f14ace7c685251eee10f41cb87d723524acc97cc14902c659b47b486d31f414ace06b812d1f1a14947bb843d25523e54b9e848b02b612d47b492b32f7a1b2414c823d068e11441a482f3085e088c97c8140a96352c47c654bd8202601407e54bb805e0364a5d54b19e8e4814ac840b582f602d29c4c46727124ad2a1ac40319b34d3c900861a89c3137c2708cd8a86712842d04c2fa86650d46178717185552361278fe8a897258c5fd54358e3a1cbc61e5433986a30e438c8c28a80b17542ed9958968b2f9c5a2826d17b1500691682a704c54ece6e483a8a7371a7c2948ce0a71f3e4c0a78f4ca6570e4cca8525d8b06161429d8705081a188260ac33d18292e165c28ce892d704bc4b3859512d5488e1fd848b27b546e6316888304ae00048dc51eb812a1442667c6b50cf21bba60ac4cf27f52cfe16e920695a319ec2b24acda3d611f42408c1491bf4cac0168128917f128c207967e91670e7c34384bf114f10bc2284895823e625233ac2e30ce9224e67d8ce5112611ec667489399f6329c6728481146a06b40778ad08ceb044c5664577859a14c410181cd0cea0a343d487af103620642ba85770aaa099c2d383f5271e534c2e44885892e1352437c10b0f651d3642095bc8c1b52f40624017804e005c07e446d8c1a0d7c1c0833306fa1d34120823b08d921b62788b3e88db02741af838305c20aac8c08423084a1074236886d0e12195c35f86bd276521b61af918107060aac16e82e1013a108c212846d10da1404515486d8c12109421191ff071a0e14add80b7112621b4459819d10dd21b644288df10da))) (q (ReplayFast.packedGroup 6 0x182e1c9838f0c1634ca4a0c94113861c844cc49418e5a1c544cd48d191a226ec3998998927320f448cd5ad2382040a484c47112fd23f64df8715137523e61b5826291df093c7f048eb9ab20e023bad1e50ee92346393872d132922de304857e914713dc232489d8b12163446e48998d2e1ad496b42c5858a2c32424c25129191dd61c9838d00620074aec867b0ad5137e49a896d0e4e25ba040c081136a26c43938944848b091438f872b138509164db871513690206040894d0e462522040c7310e5626ea03fc731132900961c680810eea3df40128ef909be441c7208e3d109201fc1f382451ab2179c31e91030f8644223bac02501022264750803b1f42137c7d28db91b6e212403f83e707220f741c787751f4e18f48ca8cd90bce437c35a85a09133226403f842311dd226626f807f07ce226473e8e7f228e364c1224899807e01fc1f3889928de179244cc02509be2124a168f2090af05fc8b544df90920094040838d09be3df4750803b2dbe020426f8849004a3a841c68f7d23123d7c03f803103ca091226fc849004a0e3426f98c71df1137e03f88ef007e212401280a726ee1d043ac8543084649ac47e84df007e2124012885727023b7242bc07f00620792424c081071a0e3c7c490eb26e60e3c012838d21d602047c48f051caa394c03f83e7048a35642f4854328d900961c7802522420e3c04080251f120e34875884928e2422a424c38f004a02047c48245071a43ac01f8e551ca62124892946f1add21261c7802501023e241c690eb007e029c3ae882b29d6448233fc3f707650cbe3b887952bc10096012807f084223ba0fdc2dd03fd00960fd83e5071a0f74064832f0a3e149401290f5200244bc01f88572c090cbe03f88f4805711d44ac402587220e3c015802512da0ca423a964b12b10ca643b848112d9009600e80252382472404d402b83f603241f280990846025c01595ad0d4619e4268402b8a3e0f9c1c683dd065238f4720910321fa3fac8c99109219e1c0403f83e500560f748b28acc86530f94c1687630fbe0ca41fb80612a7e53ec0d0924e86530f9c1f2802b07ba37ac6f6900f13463f64a44815703f907ee33f851501020e347be81fb065236e46db83e707ca00ac1ee8fd9065d19fe040838d1efa07ec19480c91e72020433f852b2a5e3e6a33fc0811b7236dc1f383e500560f747ec81fd07020dc449e41fb8102032479c81fb2a5e3e6c295808103f636e46db839307220cbcb709822865f07f41c083710cfe4d9c4a241fb81023e4c292838d1efa10f41c680811efa01fc1f38031003a0e4444e84510d161a0c34385e903f63e947af855311f10ca67c98f4d271e226203fc07f010221247c98525065e10f41c78f89113a0ca4750803b30de4e0244ec97708422552194c07f010221247c98525065e10f41c78f89048a0f941c6801d072200bc22888b728ee048c44e938f065243540bb82231ebe01041cc87fb0fa2115c8b48f9b2a7e234479c489d9146108444e48b78292058c7a68899aa3a032479c4849848a05c4040807f048a0e4c1c88db91b6e5b841f284d5071e14ac232838f01023e242958cb11f3501fe122807f109210dc1f2801d005e56ac0b1832502092126924832e8673589c3ac926b007e4e0203fc849065e0ce492480c9086e3b2c44c832f2c4e1d64935803f048a0074017807e86730cbcb1387590faa49a4197803f2c4e1d649358899003a00bc1228339024659841f28393072223ac4848d871e1e361445b490981922122475c32f1132052ca3e48d183160ca244cc38f1caa394c197824507ca0e4c1c89249086e226488988b7adc2635244cd729065d21261c78849065e4924c1c832f249210dc1c788491fee3954729824507260e44b7088f7299a4ab2424c32f2c4e1d643ea82451092226411e8fcd2806403a44cc849065e589c3ac87d5202658848074849a8ce0cba194c3e5065101fe02e807f02460ce2197c245065e0e340408f7d01520e3444c8feb071a0e3c875910301023df43ac926b264e212244cc24511320cbe1c680811efa390471e815902960cbc87a904125ae326422688f691330e3c1c690eb0102507c7be484981923be2197c38d01023df41f383dd0292052c96f9040862b0184a1e4245865e0c540fe8081070209141b8867f019a3a8449a842100ba0e340408f7d00760f941c883dd071e04949eb903310e63e6c3a7964b2b0e4aec2858f4d02ee5fba33fc08106e2032479c867f0842025c49e88731f42464c24086371f4e25246298fa48cff0dc449a4245865e0e0418a81fd06e2137c122832f03fa0c5426f80c902ae0e34134867f1fd650748b9467f84d200fc33f9465201d137e1c081fd06e20204066893506e2055c1c6802507ba108449e84df0426212477c962724921d743ad87a5257609bc12680c502ee5e5a424d4532d1d137e1b8842102ae0e3446882691212030445b94bb09be3be401b805d24ea5a3a26fc87308422264a448543116e234449e83e5006200741c883dd071e592c07689390a1624640fc84df039a4272197d491070207f41b89366862b07f418a838106e24d9ca484315871e02047c4838d21d600fc0fe815701560dc418a8ff70eba1e94b22838f071a43ac0408f890cfe448218ac38f01023e241c690eb007e07f40ab80ab06e21d6c95d875d0f4a) (q (ReplayFast.packedGroup 6 0xbc4c3964b005500be47e801d08ea2662015c48111190096017802b08420092017c02f003a0b841af839286530ca48988631226d0ca63168637226500be47e802f005501fe15592fc805f00bc1f2887a805f0e341c78097079900961c8838f11c225f443e899508de592c4c2401d914600ac2108423004a01fc1ee8911003a228c01584230842009403f83dd0d061ba446b401d914600ac2108423004a0f7434b86b5065201fc475801d005e1bcc35d83370209228eb9586791212228c211802a9147009447e88a291d723ac47ec421005523ae48e86b511d6240447e48eb804a247434b802b084601fc46888ea923b009448e802b08460f7248ec0250056108cb9588a292370a941bd48fd8d2a19e496b48dd866a0e0246bd65510f923560b398e491a30a9458648b785d6559244cc257007e51921eec8d7137e22dc4db439387060202194c393072223f2166c0952d9900c6aa191cf2e0900ae46a808b059a00c4194802b11a20202015c03100562572194c93512ba0f744b8402b92da0ca44ae838f08f62554b60802a87bb1c8401242cd80620f74166891b06be4604213808b11ba226248dc2cd006225744b880250e325cac4b648d580620f742134031884a2354018896d12d225c438b8024806310944b4803111aa25b40128731167e24d246ac03105ca042c916896e806300c4166c10b12dd00c6018896d003a00bc35382cd256500c646a842512d200c400e859b123a2584085896f004a1cc438b893512e20d7c6b7891b03f264c248ec42512d2009408587310e2e25bc49a89710d0224461af8899054a0e0a484c89912030a9491648fd85061a1433048f58d6a19e4378407f80fe24f44a4872f1289228e45189b11279238643e897d2e0211ec48448dd8d0619e443e46678cce162c35048d791ae1c7438b899491af360c4c848d18cf2226245bc7170e5e266a44ec35d0226649a445cf191dce1b5c784488185560aec116487d92fa21f423f847d132921f6440889d111521ee468887d116e21ea468c8d1116e11dc4bb48d192fe11f44b943e587ca0e441ee838f08ca231e95a811f0a1d230e03d83cc916f11cc237888081030204085894c89bf055426f48a987d249c2451c5151fb1227623d8c96816b052c05a46778cee0a3a443c391184121de1af8b0890bf05dc42f4873b1de2a22258c6950961206634b8a9885930b24ca744cb86da132a257c71f095d1ebe1f9981c8eeb125cbc746ef807e0e6a365c40332951b061e591f28d5b10c462b4077881201da348c35f04c5042e364810a8c17052caa94555855258b2298c6333279137e8d993ba8997423c85144af8c4e425a214c14f2a390f9e1c4955884fb0fa47ee424582b64d8a085c10b004a091413e89010e4a23d2085c10b004a091413e8ba906be007401796f706fa34ca13ec421048a25b401284250e4625a2122d1cd02170204122810b0102108449a4245804a02044d1410b927a470443995ad08fa24da040c02506da020437c8951084a0912040c02506da042c26f810b004a23441b6841f0101042e085802504fa1dd41f3427d8216009413e83e7936a10844b7434d903615d2166c01d005e5bf4ba584cb24e509f608589c3116e26b441e91c91246269c018801d11c207e4257410b804a1cb4463834d021625044da94f90c8a28fc461410b869a1bbc46388a907ce14c420f860b12e2228ca7c86450d5a1b045b98a3f11aa25544b0887712b2249c4b282cd040619bc0858693085209f41a5917e8a630f9c012872b07260e3c1228979133e228c8aa866f130626ac8e486930852227429888dd107a248413d81cd058a1ea43d7874710321b2c2aa43e7804a1cac33d8b730eea09144bc88871146364a1a6c6ef118e00941a688d7115247241f38245083e25c21f3c0250e560f9c1ee838f114632c4b1890a50d5a108434892030eea187a348c5ed12d223544aa896112b2249c304866f085209f4348896491af009439688d6869b231c012872d069a235e4a089b52392230e461898b0eeb23f43ba48c38a86235c018801d107a22dc0fc891d095e2632454c38d072219f426588a908a10d3621288c7004a1cac12289111186228c4c18693021a0d344cf91e504ce23721a6c0250e56472446e883d059a080449081cd069923f62ee8ad089970e341c884cb1bd5231e01288d106da37b2377c0250e4e437c37781a911151bbe0a4802521be234437788fd0e4e32bc0cf88c6a1bf052400e802f21be5bf441e8104a1bf052400e802f2af532be1b58caea14b0dac8af4951928225444a6871312793f664d889510e3a25124dacfd9136a1cd44cc4fd98e561cb44c848fd87ca00bc0a28cb102811bbe47e87270e36270a35dc683071a0e4422843278d0a1aec19386ee9cfb1a0c91a4ad187260e3456849b19cfa1cd438f899a80ff26c403f899093631cd439989b09cfb26dc39089909cab19f441e8a3f03f1268e4d1808091470e441c788a29bdb020420f84de9bd719f422848ab8cf21ad437648a9804a0f9400e802f1156135c39388a92dfa55ea6c9c4731305360e38c89b09adf0cc48d64d5986b6618a699c0fd05be481a658c4ff137922de1c9838f116d32661ad825f05520e0a5d4cba91932266c387899899331c6439289c2975326ec4df871313292c3615783829347252439284251279) (ReplayFast.packedGroup 6 0x1c8b554bb80864d8a8e7d1cf04dd52e60bf92e4a9670e0457d54b186e252fa37ed4db0df952661498228a923090c2f5548d80ee479c1e382290556119a9cbd3971d3551f60ae98ab23564f92a3dc643314951e6baa92df0e163362a37c20904510a4611e8290a8cb12440a995faa8b712744c852558a424952967d3132a92200400198de8f974b3c3e583d6a8a71cbc56054518a3e1dba48dc2af123551360ab941ea87b048423547eb8b621faa54ccee9153150ee1bc8527036950de3a987db29a150961bc8527196950761f99898a80b0de413994c903694fbe21b90d182b24342994d3290eb94e8ebaa93a2a777521c9fd53a3a78212a4324856aa72f50e410b8e8ea72b0ac4900917ca71f08a41f253858e0214b29b9c0d901ae12a29b3c0970dfd4d8e05080d700654d4e2c1917da2fa187a46bc21f02b60dc446b5351847e4b721aac2dd06a94d2634f8b859a3e10846794ad595aa2e12998c0a12a120fba994c7a52d894c9e28d876ea63b18ec5a853198a4a049450f4a87950a2a0c2ca8a86a5fb650c3a752f9a8722e3a976c2a5056208b4c2d52df856a48048fc52dd8ac2465296bc9ad179d4af62da823d26614ac60a990b0928b25944a252ad961a040a944ce63278a5dca2f4d41b089e111ca3585610bd14a1e0ac8157219145863759160a4f7046c37f5275889a5372939c69f06f233cc8e68ca0a4e354bc7ca526f98665dcc731979ca4d3112c6e794928dab112c4d6906e86931bac0b8823d05320d1c1a4835906011716a8f97588a931b542a485c4843b08741bb8276a48f1244bfa524180324d22852c5b9214948ee10892eca46b10c423252078a861bba901c36b2a21046608c819aa3ff57f40bb850ca3e7035c0814d41a7f235028e7c21304da5b1c04d51b7848e2a5a8d6c169093a625c26a85d924f6547a22cc4590f75469e93291ec81bb03740a3519f8e0a18828ccc12513fd463e17590b2a31b125c206929f248d45fe1758ee6a2e70c0c1b8838116dd45be1b8931ca2bf516c3a8515d9d9e153477a515582f60bac0a68136926b49e404b8934a29b12241f75147affa556a4aec54b12b944968b790909c5715c471550df8dae60ec9a94ee9881a3ba2852c4a107dd428e20798bea12f06742424fddad4a5ac4251818b29713f6611e96a69dd312842de83ee9daf1e0cb694e8390d259aa713c1611f71385e15f82b903264a82702d52f1f2d10ee04e843a8bef17dc4274ded8ee21e5409b4deb881a125c94f809d12fa16f40b791652b3d364e2a0937a9b070e042d58c9c9adf1e54b6e900c9a67125c20783ee996316a465845f7849e17dc3b14ce78542432a658c6d7009a5d041d484370a864a24b354caf8712122caaf98649937407cacd9098992f1b5c9584c5782c230ee06b8c23a1aa25e2610c50f2ea614225d4d15304ae63da5abc3712f952cfe128952096333b54acd8eb8961b0064ab84b0982b646da57ac96d2c1126ee4dd912c8b570dc42d54ad184d22ef254cc40d2c1646641f74a8982b65f9cb9949c382b665aa4dfc15b029e3aea4ddc17702f6566c82a49b781ea07e20efc97f0951007600e81de936b007461141ed803a07b24d8c01d286d26b600e8ed693570074702474d803a1d324d3c01d19cd268e00e9736933f007461d4119803a0462090c01d0241266e00e8b56812700740494999803a555a104c01d0411045600e8114932b0074b9c4991803a467a1ddc01d0775263600e949889f7007427d498b803a642a046c01d011907c600e81f0930f0074a284619803a18624c2c01d2c55260e00e928692ff0074ae6497d803a56ca4bcc01d1dd125de00e94b292e700748c64971803a51e24b7c01d23fd20ee00e883a83d700740f543ef803a0fba4b6c01d22b925a600e914c8067007401945e9847a3a0c2f449658eae1e545b1496184a216bca12495d887a0e5a118c01d289a030c860413b849e04ea0c1c3b10b16120a09dc2eb0926060ca3d87630ee21e54118813a92b305dcc2e43d58b5e0944b7c849107aa6002118c00d046125561b3924104c9254636282fe929b0f548d349498082385a4a2c8312d19250634c9840927b0d7cadb4937a9b2183249ad59d089605bcab693aa887749e4225816f2756389c21d468b82ba4e12047c127011d07de0fb81f5038a1a2c3304927803a035cc7947b98b5e09443dc939492470da430b826292430cecb96491d923a2bb45888269164d247648e8ae904d62bd248ec26704da2c62488d8f9034e068c0cf89d292130284253952892031a1c99448fdae7e5ad483a86c121ba479c1e348eb82de567404e849d0541121e2ca8486903b108455b42a1803a035c024881d028243540cd8dd302260474a3b82a101f923866518c9d08ea326a46bc12526324e0a451c06107ee4fbc001949c911b1094679487d88a65cfa43dc01d02ca127406b951f21aa43040248ee909aa557427e88579ba662740cd4841aa4a524a374c01d06ca642c4de4211803a083410880328d772fec8de96068a0b00749aa88410e150f96b03920117f50f7622b83f309cd0e4e8e1937687230e242459396871f3c6c10b8eda871b14149aa410b87fe0f141df98690779020604f8260805f18dc9a8402b806e49bc9d6402582b2215a00ec01d0102042c012801d00562d044dd402b803a23f44cc8391071e)))) (q (q (ReplayFast.packedGroup 6 0x490299ac0330cb60722721d3351fa5017e053875522d21d7441b87a51c86017c887565dac56029ab2ad477114e03fab29d7e3138222f2300c6fb0c0158ae3ae962b0ea91ace10b86b2ac934d34054564784ae55dab22d24b073e28aa9f4c54d27d158feadb8a86a99330d428a87330e4a30bc5fb8691186d39163798e630dd9017e722805e8007054cb4f80032991017e02f9110abff0104aff56398dba1f429f5d3eb26294b6617492d8968b0bac5a255e187125782a8dc25707fa16bc4b288530ec6546a5b4c09d16d158c60b295fca94f00eca53545d80025172b16d439170d58ae3d2883722d2017a718ce0d1c61589606b9811146d046608c90c0ac4705f4751562182e22cf2b0fc51f29a5585e24e816b2c2a4302964c03f02fe0dc40ab80a70eb64aec9645615a1aa569cba84119893a0284027816521aa0462b08c51f2f21581631b8276a9a70fec249814d29a65e12affc5532f72550a018c5a7006157f69d790d52f42066aafdc2b3056201e44c1485d90ba208c00497aeaa370004a8d4e2b9c56139a9d2c43d2321080e1de8d0304054b6e24583fb25b51dae1c3876b32a94b6e0bf93a525b557863b59152ab8318dcae0402587f600921d6c44b0759009601b8024abb33f0c2a68ffaa1bf3ac42a68ea490d35fe443490deab9f085c2a681d2ab9b11e466a539780420412673c2171dfd2db6a1c939696d30584bb48ce68017122c2d492230016611a182cb6916da0c145bc55c393825f7c082469d82ba1a7434548518c92214296bcbc904ce2fda1d6c3ad2cc6156c9bd804d013a05bc520944525ad57062a69622a9cf05fca735277824a49daadec1250a3e1212addc209044d56ce24590d0ab571da405c53d58b5206f412793d4a7a75bec9e94df7a5d637da97ed0f70a9a41ea969d4f50775477e0bd9784935715342a5907a8547113422289aa84072704bff405f8c5a169c12b83fd134a46e4a8d885922a6549cb7885ff04065a6c02f835705453f5602e815b06e24bf47ea47f382b250823b5c76b0fe51bd637a91df0ac64c525cbc371172e20b43d392d2a3db20ac8f655998a9610f4bd98396ab231c645bc972b175d563e8e68d1ea98f1584bab4d239a461c3491295d7154d2a9655294c7197156166fe8e50ab0700f4b39557b8c6655c61bc92b984a2259495c487b82d2520c43d556fb0524844b27556d807e59d2aafd94d0e0e1afc1f7555d870216ac65a460184a218023dcc48b070e18cc1fc87b88c0316bc30096dc98234d34b134601ad6e1802566cacd182134ee61a871b17ed2a1ec8e8a872aba1ccc3908d3aaabb2a1cc8e8cc50e323302aadcca119e61c6c67b555987d2126c24c85a10bc549be6798cf70e1e33d20a1d76902854786a9891e101420fba8cfc41104b6467a554d7e51551430e1ef90c29fbb18c4bcf4a37b1c649ba1c7d439071d0b460a58a3683ab07541684bb792c62eda63ec40718f91c76394871c954b1cac5524ae18d2e2b82480c40f1fb917a6c7a85e88f631a6c48046e98f621ba2493c0a1124d21de16a887681b7127c06d40f189b203c2aabc0a130e915de2c68576947b013c51e555381165c62168c17105a120ce316883297b718c45ed525d856a49725b5cb6b2d6926660508998a94b0f84caf4941857a0ae412e894088bf0284bb483ee81b7036c22f54538c8e19543785433855a0af41164bd391262f4c8fdcce1193a1c6c44951db81d24902847c3792d5541f69208d009cf73394671870f19c1238e47488cb04ce238a693cd59211d32062da86e105ea3202608cc111411323e6478fe302f640e2647c17f02fa3eb259bcb3b16721c3c59b4c7d88c6599255ccd1f157234825dcc49f28650a4616e8290976f20f48e481f495b32ee43898725176d1cd656c873515c61ccc55f47358e6a514a56ccad915ae1cc455d4a3f907a28fc0fa4c719a46348438a8cb497a71c64b5f4acf94ee2a6c1368a9295731c3c691407580ee01d255acbe117a60c145fa4ab1939e2ae4560430d861a323c638830f18f92ab620483672f052a8e5568abf150a099c5514aad955a09ac1348a7a955b29e41368a9c9553471cb8e91e0954f39ec5538d250e6232e2553c72b0e521c8c65b471d8e6a1c746654aa58e221ca465d430d959e2ac41868aa892eb2ad45528aad06122a9a43fc975132611fc43f4ba197722e845ce4c9386d61412616cc731859320625097c898eb0624a884c739a4e41f46928715196d30b661681fc988f0c4c6408c928627311c189830d190d311e639830918e9310e6238c69061a310a847d34f04ba1882843ccc10b1632fa094d14f274100b602797ad03f200b40e180fd025252921b3c36b06ce1882570c68323f52a1ec8e91db1a3e1c6c65a47c18f822a1a56fcad715b21c5c56e47c18f82166c56f47c195c6165c57044afa11e1f0484384af0e463322616cbd3185a0c4c5fa52cbacba5a8496554ef81ae013ca77810480eb5d4c03a93a08877603421d55318d8a0beaa8ed1c72e3a0beaa86c0492dc5542615d84672fc5540e1b595b68b6716cc2d8864086eb00247ea42458da609141ba817731760c62a7dc17f02ae4952832c72f20c9009602b8024a9c7459cbf0490382f6240c0568b02a9bb124486846fd8eb646a495d87550fde05640bf83fb0dfa356aa69c77d0ef61dc48b495fea993) (q (ReplayFast.packedGroup 6 0x110c31882572dde464c60b8d651dc221ccb8b8f00810f17b404380cb080e02dc7588215024a2e940424407acc6101c0658ea51f7e0494a1c8631010a1d2c3a887d30f4a46c47e497c3290e3ef2203c5ed258e101c05b8eb10072110c7f89381174b35bc3a54407acc64b1c2f68ea508860494a1c8fc1010a4fe413f408798b6032c04380b71a1a2e9404e85af0bee4f4477f817f02f63c442038ec4974b34347798f1924ce00c40bf817b086e3c44762852b2b41021e62d9663174a0ff412b86312326021c7689187235a521c76651ad86e25bd28c3c09d02fe05ec76a8eb9080f14ac8d68406974b08ac1c29187110618c410b80871dea153c5c184231749461e12b80871d9e4b3476c4087824a50e4043934698b717b4065844311cf316c05b8d0d11ce3bfa62dd6632326305c7684045808a3e3479782590bda464c3188f7f18b6305c74b4c5b879209847c98c5b0a525bfa5efc3fd00ae461a498c3ff12620f02410cbdf1f150116410804501994e7e7b082eb1e7d49c64b3955f19ed0466050849d02326314a214d0387fe0f149ac8053021659dc2ad842d08ce0aec2c08d0298ab3e249eb8f9a96b749c47c14a15822a04aa487cc5b16b609b46244045808a17b44878d8f142a5cfcb5a806d07920984128890b086528567998f2d12c315cc1fa863112c1243e02285ed121e5cfcb5a856f04c228541dd80a1273e095c4588af582fe573a50ac3c907fe37f403696b52e7e17b422e978915e9243e48797911f063e043188f8932aa147c1bc869f0df61da43ff873a921f590c2f68497080214ac94f826118aa109c04b97971b3e3e0c12b8631121e285463283ef08fa49d4631579788020ff48c9819922c216bc7b48133046e3d1a62ad7971f12095c62a579784ae464c7d08c558a52108c62a5643808a17b4b2183ff2e7e5ad403683c91bfa5e24219c56f00660eec2198af4af1317b4040825712152bd629584970ade194c4cf8a130a760aa415a820b15ea3892b21d2c72c865e24bc8d1932f2d590e24b84010a56590c8c99790af133e14bc48f82af2f454c7ca56439f3a590c7c157919f0a5e26bac8f70904320840665765acc63a6aae7c17b1e89461e8c390328267053409955cd88823e025edc41d0836342a410d5cd1e4e3ccc318821717b64b1cb5a8f2b0ae220825edcf331e5a0fd45ed4883842e18c4ae78001110557362f697652f1202dc7c183ff00da0f24b5d94bb2b9a3d1abc4c5ed0c625e241ff96b500da0f24b5d85712976598c79d978f8b5e53f2bc4d765282920860208820aed73de479f85a729f9573e10b82570c62573abb2d19311cd58c624e9630aeb714ac4424087810e1d92baac52b26ae269c44240318c5a00c2b5ed7550a15454ec179152ac8718b42d3825700c2454cb5e87650df21f84b218508a3f72384449872123f5110e1ff809d10aa013408583c52cee5aec221812108ce101cb0d85cf0c7d348e37d8d22ab9f220c13880092b9e1e82bacc2572599101e203849707dd5d5647c8508ac8f3de4b238f2aaea75f0c7e95745af863f42b9ece0d1b415ce67a896631eed5cdeb5d94baae5f05dcc3f4af9b1fa2be2b12c0a12c495bb624e96ecae3b002400095cf8f0e573ab8cc4a329dd57b60ad843d2bd9121621e8484a9df058ca775717a65a55e43cf56ed82d2135236ac1710da94bde1b892f72dd95c2e0bd981a800705ec00154159ea6598c7c14853ade65054429570583ca437486c5415800a5052b80c05101de0e9a5e7c50f0a1a127c5e7485d849e21748bc56f99dce15347664bcf89422f3ab16d6ef270e0eb2a6ac22b2c590dd6a6a8bc483a70dd40e95305a2f210dc9824869a56e4994434562bac564a92b71c4a307dd598e10b81bd0f25563676f97611d795356a6a8bf4a9a3093cb3153cdaf7e1862922d68b09421fa28c7d18f207d30469968ee290c30dc460841cf829642c202cc1cf00b21ea44304deda79a06c22f8c7ef0be1262692294d0846f12740b28c3a82670bac0bd8ded0ec656340048007026608da2f8c48b0be226224dfc9bf1dc6053476056df82a6493ab6ad0610a9e407ab66c32f0ef9315e2d48c56ad8f06f4a0a9626ad870e0454355cd82f64f429ccc9512fca4e62a79cee92d161fa2905ccf32b9a28ba585ce2d08ae2c2a112c2bb044947fe22593fc9bef10dca0d4bcfa4962f3a62bc14f092253ca3f4cbcf277e113c6fb93c48fbf191c90545fb98f24bc2206c4a3081a315a1f3c3890922169c1ed877307ce20c43ef85730fd251cc2fd800708a61be48ff56238eae1dc4bd39594a98f05fcb1146c580a24bccc6e94c702091b0e36186c492eb0c1c2ec8974ad131574b4451e185f61b0c8f056bf81fe637441f56b7888e119a611c4a318455a2e22390c6ad1351ac99854f3a9e6325ab42c4a318ad53ce17598c08d8b1b141f74223853208f4bb9816329de088c659976905e61b9c1a35267a9e6499ca9354ef853253bab0ad61530c15a0e8e183852d0602b45385683870a470c582567f977a02b454e56758c5a60ac12b882d0f4e4cb2af6c6d70aa6550caf687d907b25daaaf6d5ed2a850fb60ad851b07d92ea63168ba8927f128c49f5667842e1534bb243ed82fe0fb4caa405f80be3fb2947d28f07b21a72b32c2491599598e128900cacc310b426851778aa65df48bb40e181c2) (ReplayFast.packedGroup 6 0x4ec25d4c0cb290e3b7c7788eef0a3e05fca69887b1d792e96a4380cb1dbe0fb477849359df6464c784490ba68e3c448c98efc8be712eca2690e2800702c4001951b0089000e0b493470bda17cc001804f2a363a4c7bb91550c6216bc1ff96b5079201b4b5d857126c653f479f46dd870218cc628400382d217ccae797390a4a056400186dd016e464c83b46dda5261b74c55400382b2010c12b85ed07fe0f2403696bb26c6000c80b908f2101000e1fe9293000640ea441c3fd02fe4f4ccaa483982b20dc4b2496f30eba1d6c3d292bb239d17ce05885f3323e03322f9c2570bda573c2f785f32326546ca0a45f38bda095cae785ef016e20e42f98f8290731fcc05b45ef8d82111c1e5907507fe5ad447e8dfd0ca646f448583e282d34d1c2f781691072032c77a4839907205a42f780a3268e5684429c0cb1ddd20e60b485ef268e59d441c8d5d01963b7a41cc0cb1d9e220c77941698bde095c9a380b110a635740b480cb10723c2c37b852506e20fb40ad96ab1e263b1c439c401133120e606580b102d2357412b934707fa17b431688391dc60dc45d496f51df605dc0bd8d032b363b0241cd6750c5a35749a383fd1dce464c770883910a9214e2f780a3268e56844298873124f032c78548738bde032c2f78853014656849a38ed311063c22429c0cb268e14944298ed92cc63c62429c62d04ae0ff42f680b104c221742a191cb0842108c63248398a862172418c831107220dc3ab87a72bc655f405445ef8bde4d1c2f680b110a6546c7bc862d259a0ffcb5a83c900da5aec2b894bb2ed5214ea8d8e928bdf095c9a385ed016217bc0228853126a150c4d28873258e0f2c19491312326443c1ff96b500da5aec2b889272f1e414a439d3471e163c64a4b8872926b4d649d59075078a24d2429c0b10bde01144298543134a2e949638b6b21c92e964298543134a4d1c7858f19292e464ca784853a75641d45d245ef8bde573c83a85430ab6214cb15951b1f3a36bc6d891870c624a242d796b51e9215c4a7e48538a4a095c1fe85ed016209841248bc5084a2f2431686311f3a16bc42945ef8a4a095c1fe85ed0162573c83a8b6b2d6609841238bc5178e10945e4862d0bde214c8c354ff82f65ddca7f9526ac570ff4316885c84eb028c0588274aa631004b7153b1809a027442a83ff078a59dc08596bb088e04841f184668283058406b81412a6257da9a3d3470ec61d943ca926b32264ec2b0ac07b2b9f02c406655a1816256362558274aaf30de4abb413382663af2abbc1250a4a655aab0c0a302b23072aabc0a922c6257aaa7d7691a5537c6c3392751be13b46768952f1da953c67808b651da1502e25284a70b42568a9fcc2bf055a04aa705c0a11c164d8a92cc4a324b24d929f9d3f3145e108452253f38c4e108cc1253edacd64fb4402800527e54fb6b3598bd10114f2e200888707c54ee60a7817b27725dda9d3d67127c94cbe7c091931f292f365e68f12a59b3dc4b238f76a597169ca0545e988025d52111c5e904454af60b196148deb014c37a42a182c20a8293ec3f32a9d1ce629087389213195c4844443a382110a498c3c51261430e1f490c29fbb0fd47ee4eff8c963bfa43dd48710f549ee31e92bca457100cab0424582b609126f9cdfd2aad1fae2d487ea889311246f9439187e60e42150c0a1054107debd681f6a3a30a1c96547398c661ce2484c64d121124de20789369cdf0ff473749498c6225228d6d6392795461e7ce91931f0945567bb91931ee10f9e31483e6a1cb44c48c9910e9ecf25fc3764eff8c86192432297c69cdb56b44b183109c17045403c4707a44a1c1c35f84d0926b24d47844e0787fe0f2403697368dbb1d5436e90e49adf110c93d80fe9a1b0484b5b4c5b88320fba5efc42712b6338c4bf922b0dda1a0c1d24ba5a7b217b41948ba5007a5b647858d6b1ace59725d2d0911c16381cb158ed295f3157422792f2926b3becabb8f0a90e7464c7804771806e47ba221c83d2b5a0402203c9d5084627421d6c37104dd09d6025804484b30ff42d78259037a53c405c4087860605ec0a68af926ea59fa025c08702d209d40258f672015012e0b4804b04ea3f940658eb100765bbc7eb85a70c5a5f44be18fb50f4249943e993ed24f909d60b4804b01963d9c31896ef075a0ffc20386f71d660dc4128821f024a4d8497d8274880f18c42d38237080e474475382511269101e7e797d11f59012e0b496ef009637847eb8873201618b4be8909f1f69012e06585ed0886012c203823f10e651042b098cf0d2a50cc2118ba2880f032c2f6816908865bbc1d6c631075a087c09280850ea21d243d287dd04fe5d121d6ceab10663aca0b4c3ad01962e94b7784070ee205a4a418bdf1dce3c641b895790f3e5f023b8d6ef17be3b9c762817b2a4e1d8c3b8879522a9101eb778ef3215e4d1c09283710ed21e94203903b02d2520cbe090fe880f0dc40bd814d080d2e9606583ad2dde2e9460bc8eb080208da5d2cf672dde2e943188bdf2eb21bdcbe88ec6974b17b44248631182e563249ac631265a5d8c8d74407a65e549a1d6c04b013a17b449a8407088657ec12b8ba5268e1da43d283ad2dde392c85d88732dce44721d6d3470eca1f849d3816f24f2112c20b93571cda0eb25d2d6ef1af63b9c77f887317523c62203c9350bda))) (q (ReplayFast.packedGroup 6 0x216cba04b198a5602840b290c1288654c49fe85e9030e0bdc92588a892f354bc7c3432782e230ccb70975a8337100c050849d02ca035c860944321aa25e40cd82f72b4e0afc8b28101064e5dc2553c529154d020e0bd817f17563b0c80d808320892b6e7028f84953b585c11b48618a56100c0508860934b30ccb7049598a4a2422101c403009a21541e28dfd2cee214434393e32a524f0429a81611be6453c1014931905246a499d49278dea2422485c1250f01242636b815b1962108456d46f592fe1bd242cc85916d5239e2de85bb278a4c5244cd4ab2a7d220e69c89af1ecd21f636b979a90c33ba4430487b88961dd2430c49d014245949fe485d880214ac4be83c92d6a1814213485b92822dda42cc6c1088e0f2c83a804708065cfc0368dfd29e6453c4e081eb0135214e89688a322310b46001851f2a5e412c781812505a1211e82e91191e2a00dca4e48319e1a1fb60a5803730f11b76001933d1d91180e90980a88bff12acbb994ef086e1224868456787ee035c00181592de632bc91e875d0eb643ec0bb87c92576128cc3090b30aa30914884454782b20e9c21b95172cd607f21feceff08060f1481589091bfa111c3f443ed81420fb44b98ee90b764f121f6d2f300a2035c4b985bb0ace1a240819495328e382a11ac05108060f148158dfd0752113c2238977046a24c213ac51527d5095e0bd96230efa5c2a09ed1ab2de5017e6e782368007017c9a3813d290e0fb4001827504ae05eca9387630f2a032cc018ee284af032c7604003827a032c001843d0a4a53fc12b85ed0162098425583ed00be04f4a4393471d7626fc1b883812cfd0fb602f813d00060e541bec0b104b3543443d94870196050411cc4011749050606b816100920a84b2a963d2b4e050209ec0030162151c02f8003268e17b4292843d29fe04f442982391d1a096479d823d1e8e464c7a096b50ade5c1212cc525000610f4a7f8dbb1e8d08e602f8853027a000c2558257072a0e1c05880a101ae058c09c95cf2bca0df41f684a306a654c462290d529de0ba42d281772a4e1d8c3ca8259047236540dd88e686fb000c1c385af06f90fb61fe8da904463d5cbfb985f27a10df61fe93bd32a904f62928003087a53fc25582570bda02c409e866b02ea546c79e837104c20e0454e413d8a4a095c2f680b104c204f41be84250b560e04626437d83fa16ac36e413d80be214c2f680b104c2573c1f685510802128c61d82570a4a0dc43b580a12a62176420090a5027a10841c08c48827b4964626813d031a0df462143ed8a4a0fb22a8c55101ae214cae780a100060ff425d85af02b6194424486030bfd19461c3953c8c0717b499780432d6a22f450945ff9a564cba2a8c5ed0162098412b82430a4a1daa1f6d15307da220c43e8f62891f1094257405f8162123c051958d00bd13f627e88ea80bf123c02f9347124e1544065848e8aa31494001843d29fe123c02f93471d8e1544c9686f707da21cc5e64551891e017c9a38525000610f4a7f8ec702c20e1c1fe8ed927a22564bfb448f800602c424784ab0a8d123e00180b1091e151ec198044891f017c0018525087a53fc24798331e91123e247855100be000c1ca80b101ae151c37b829929de058cbb98e632ea2579425184a527e204e43288cb30cc2049c34182c105e6234ca6783428a8f149412b85ed01620c0c13082490ed5123e2928003087a53fc2a8805f04ae0ff441888471e9237ec6ff901f235a19ccaf781591eb241243ae94a30cda151cb5a883707b2123c24687ed0ae2216c30185ff0e221b62423c5ed016209842f68003072a095c292843d00be20c437b8e6302c602841c383fd048e2f145468bc1083605646598f5b0b7e4534bfb48318a4a095c2f680b10606092c130876b978a10845df455180be000c9a398331d39017e02f80b10096154402f8003268e032c31682570ed6499ca938ed30ed235743d28c108ed705dc0bd817f1d82566c783455180be000c2d38395268e0ff4292843d27721dac01896750bda032c2a88d5d1d7621cc25d45518092027475c8ed516323b340b080d71cc6100425196bf12160fba02fc0030c5a169c12b83fd0162017c2558045007e589c4d291b910c24a4444c88310eba154496588590f4a5a6c357953b108d017e001862d04ae0ff42f680b12b9e2174022803f113220c402f96af25952176001862d0b4e0ff4292843d27722ea4c19885d0a963d1a5d4c0030ed61494ae78043072a308c0b18ba929de0a6424484a32b8639bcaf0973f0eaa57bc7c04ba98c5a095c2f680b104c2091c5d44c238a4a18b412b85ed016209841248ba9979210945e2476b89161daa27ec16f2dde125cacd80d71332547c27e96ec921732cc2df48e7a72252ea429d7290005197632e93e282d355ccad84003a68e02c40b4800311ce242c0258852921705a4001890b08022e94473948704ae4d1c255852532ee032c76f8ebd06e25aaa5d2d4872d0924d606b8c22921705a400188e7268e2e945d448e78bda239c5e3890b04ea032c9a3893491cf032c024809d268e17b40588c512bf63594a3488e69acb4d1c6bd91931ac9314604e8401214a012442a83c52cee042c2b085570f6208aca65808b1aee194c5fd490ba90e17b45e380cb0a4a4d1c48583ed1106115c7704bc787fe0f140858dfd20e2) (q (ReplayFast.packedGroup 6 0x1da60ac80a90dfa43dc83d92fd042e2a0a231c2f5002e1da405884631e7e3de47b88fc709220fdc9ed44638852118a005d54300161f423b4c0170a4a12ac3b484a329de0e141238a7f184e1084601476985ea005c3f4876915b51fa67ba95331ee11da65f68b5a85eb005c29284ab016201b41e4807701aa0bd40ac876907da05ecb11877d28762d84883476982b2010c29284ab01521d6c8d4876902f6095cb4f97770246033c21b809b147a52640814769a43e1b1eb94904087db5ca481e42f58162005c25580d507925cfcb5a82f507d90f1e0a7933b100650ea17ac52508c605eca9c82f5078e3de431b86ad09f2337c4ad8605133d118e8a68f4887db02c400b84ab01aa0f240ca8af5078f14945958425165a0bd431b8f492a723de217acf472a723dda06ac3c900ee100c6fe973f01ae058c09c95e51bba08a4160818d1889005e0588017019902d64b985bb02c604e494483ec80d33c1ca978efa805316ec944401780d24b1c05a801700523e3c8879873283d00a600b8069016a1b041e592c7005256b417a990701aa14a488942f5a0a2415c31b869f111a4e6a06ac17b029657c4c83875b22264aec95f4029a58e035200bc069016a4b1c0148f8f1cbe005a014c0690d8241d43438b6b079601b494d86a52e7e02d49638051016203540988463002e0abc32c8df527be39a40c983830dda05ec4644017ae7e04c423183cb0d8241d43438b6b00da4a6c03b84031bfa111c96388590fd24bac92282c10e020bd43638017067a23b200bc0290532005c04a90d9066a226c499814b06f2415a098c6c120ea2dac1e5973f20e2479c42c83c703d223b206acf431f1a05ec31b93f706f23e4a05ac6c1088e41d434392c7016202840b1813910b2024c1a9897705d2391cab28e60812702840b1813910b21b0483a868701ae57943528447079601442018465012604c49f1864f265614d49c88089145610948fc409382c604e404992bd07d24a52034c0b100d2033203ad05b294e3b1a034c06900ea3e3c8789131007e51c4848824f014e49243ae8755086e1e6c8b4977320a605ec05a916d017101d6058817110c222bc03a80d521ce641c81e40d5816221840b884030ed2125c29580d48ed300fc39e9735293a445a39ed05b2a5e412203acf491f0a54bcc948f970ed25d6c3ff8f9d0d923e941bc85290c765c9c39e406980ea01a43828921016240dcaf8875d0eaa1e6c05a88ef2a412486b1388350eba1d5482886e38f360e4e05a952280eb01a405880d702c604e4af286e309463114a7790d500ea1c141c98d648e0b3dcc5f68f8c80eb5ad41e4869900e91b8e0b180d72bca02c409c822908c32084230883521da54bc8704461996244a2114c0432d6a5cfc34c857d08c2119c16084a521a901a620180b102e2218445780690a2a11c424b80d58eea5d6c70b84450dc611a438280d50a165b0492582b3183e21ac8b240d58dc605c402192532452064c15982bb01aa049c8b2825d01fa0a64490822911c511c628f8c1108e24136c839115106a438a608cc11207111c6294851f1f3501a645780b110c205c42018471092e14ac3ba975b1c2e111437184690e0a413428580692d82492c60f8910a09b100c430904c80d3111424b80430a1622ec034898322c9413637181710086494c0c982b301aa049c8b280fd11e60a6449048a1a09a54bc82f4471915e02c44308195114211c40bd814b16b618dc5e08b2b084a2cb25e0c42108462cd2238c171016221844578043158e06547a2908f02e22f042218470978305c4210809717822c0c1968dfe88e32ca45958b2f084a11c459692492bb92f062108423012e2cd4b1b8637086e492481d48af816221840b880432d6a5cfc03683c90d3215f42bc8bc120ee110c1c281952b8641c44e08293053a08a49bd809b01ea091ca7a84d3006610944b58bab115d2286058886102e22284872852b236d2b1e2329881312522865638171080630cc8aa84970a565d6c2348a971142237438286190e9a2aec54f826b15ad4556058886102e243927a2cf452a5e3d02872c0b1032a43948a9ca6f084229aa823d14d22a63044a45952f208d454e0588c8f247a40d28a6cf3f17da3d1a872c17b211f05fc6088c8e958f02c4430817100865ad4b9f83c90d3215f42bc844317820e145639077aeb61174b0d808b2dc12b1e0b880b1032a570c1498229158e2eac1238a62978305c414c95c32c36022c193486188061274c71819b17822182741d2b70dae3a0c10c501f8c6e599a80dd9290eca1d9c3f092bb2f0a53a40d84f5b8f4209c244ec16101ae0cb418f80fd113a57da049c0d70142014494482992ea2156c0e2809303f13cee10a89a900f93aee923880323bd377602181272f4251dc6ee412980da035c02184a52caa025c0944e6f820a6374b964e0595de2c4c1338b229bff278459281a914dd0bde04e944311d65c3c20684a305ee45926fdc52527e537ce10a807c9bd70284cad4d958dfa5bca6b2c67f21c132c6a97910c98a3314488a46158a56125c201861524325b3a203c9c5175618dc20344698a56125c23496ce995f05fc22b8b0098a319fc7ca4c49a5765a1a621cf010bee3b62611c3712ef130467a2905b106a41625e6c5ab178b0e045f74bc18a564a7a5d4c52b1bd52dde01d817b310d216e2018421084a) (ReplayFast.packedGroup 6 0x18dc6284017809e002c0588017019604ca147c0b10267050412781332ff63bc2099c24f0b5205fc1fd80b90ec649943ca952300220a3c0998ede851f093c2d494eb051e3b120a0cc1702c205045c8429f8a4a4b6c25d8b9718ae18dc82c4017802e573a13cd6f30dfa12ea114cbad2215080e0058bcc838f54bc25d4017809e002c12780170a4a4b6c25d86d7172e18dc0e382030ce617ca101c5250fd210f49f641c780da0f2441c8f9483370dc40ad83811525042625d98712a660ecc7b140178016092412784030162005c0a4819b021208dc15782b110be065490a419b8e0a0ecc05483fb0eba43b4bd89128821302c40cd80b1032a002c1248bcd0792411c0bd842308422c1c58186370a3e314200bc00b0492093c058801705120a1415982af0562217cc9392148107208433f83b307f6442a00bc00b0492237c00b8461079208a43358a94802f002c124824f0162066c00b847121ca40b431b85ab07022fd42128bf6802f013cb5a973f0d3215e4ae1829f0b560e049bd8bbd11d2184c695400b802e01240b68d5d0196639c04184db1752002c0e39439024a093c1f690910a4a02143c08749193645a408441c7802e357400581252872093c1f680b70c6e457c042400b802e05b40658d5d0092639c00580830456071c78c96130406310c78083d300c209e41bc8f2084072ea40658f0b1b023c6404e8ee920560f1442a968b089e4f144bb86a30a6a3b1c0a78ac8838f005c0b680cb1aba0124c73800b01062ea42d4824f040614940e38edd08824f9c3cc91a91e0a100c81583c52d1610dc2278dfd2eee25dc7654203849e16a49ec8ed31e124f9c31b91b30f3e5b5a041c00b002e05b402480cb31ce35740af820305ea049404183ed211254cc84c42f59e26310c780817f07b25d1cb7d884e8407080c092808300ae3574127922307da42141fb9439016e18dcb6d4083824a0fb4024816d0196639c0578d5d01620bd40ca8083211a420c80c851f02fe63c2041c16d009202bc0658d5d013a02c422593ab10b62b1c2a1935d287246fc73c808315ed0bd6058909f0542423484184890a3e5ba2101cd5d019602cc768415f813a525c10140bb9da6525c76840b38b52093c22093e71dfa1e6c0bf83fb2b55002e00b8d5d02be002c05980bb002e057c00580b30196357477a8ed91b763c62059c5251aba02cc092965905ea0fb43c0901687db015c79d42f582da035c1a98c4505d205dcab540b38196357417a83ed1d9e3af40de85a9049e05ec0a784912a46551c3cc87630ee602cc003986c87db10f4aff84291d710bd60b68049015e032c6ae80d706a631144b982e9064a05dc2dd80fd292a072429e80552ad1002e0af80171aba002c2ff80bb80ae0494b2c8f3b20fd002e0af84ab002e05b40658d5d0162002cb2c80bb032a323c11583ed2872053c53040bb82da012405780cb1aba02c406b889d05425954b1e9495059a569c12e88d305d250e4127956b14f2067c5ac400b82be12ac00b80cb1aba0bd40058ef11d7a053c05d400b887a10a4761800b1d710bd60b68049015e032c6ae80b101ae22741509655094a58f4a4a95a704ba234c192932508a21a1c3bc91c305e91de61278b17189e067c550415f802e05b402480cb31ce35740af8ba90ef244947854779802e01240b680cb31ce057c5d48d5d01621de43d68803206e23bc83c817b2f1a5862401d65b23361d2480c916925c11eb67698eef2ede18dc784477982da012405780cb1aba02c406b886106a631144b982e9064a05dc2d29325086e55ac7698eef0aa60104bb795432ef61f620afc01701963574058815f08c621842ff8057024a1da40bd824f2c321d94935965b1be641fa3b4c075207917fe00b80cb1aba3bd47898ed902fe0fec12781bd01721d8c3c391831e31118e78590f1294e44aa147c3fb092665ccada415f8162057c0ca801702da032c6ae822b051e0494a1c83ed02f6275cb1e949504ba093c57443eda87204941f6903b294e41621f6c057181e02144d490168727085c579428f870a032c115828f02f60e4c231863707da06b49fb44639e223bcc05b83fb09260e1c9ea43ed8c6e2f042219607084a2caa1c9c38514e25a0c17ad15d1de50a3e75e8bed1d89057e00b816d009202bc0658d5d013a028c18180b1025a035c430889d05421294b2a81232c7a525416695a711a60c949928cb308a20724331868726c6285402a82c327b20bd40af87790f5a0a3c575819f16cd0bd6a578a83135644a200bc0b1002e0332049d3431de1005e00b80b105ea0e4c04986c1086e056429283ed08c61244a514463a0c241a412796f306f218ec9a643ed8d8210dc86883d10765024e3608447089e100c0b18139012625dc251929f084a25021c9c01705ea0e4c29283ed1e92093c49283791f490fb6360843720ea150c29283ed02f60f1cbbb8fa1101218dcbc543ed838e3d321c9c6c1088e113c05880a102c604e442c809306a625dc1748da12aca36c217ac01705ea118c2ff815926020e4c87388a307d90e4e0ac930102b202a43ae879b0eaa0e4c33f90348bff005c23182f50162058c09c80d702c6579405081590086149425580b10bfe128c62294ef21aa05dc123946f0c062a5c091842508422504b0445ff81ae058caf280a100865ca42ff838528de1da4873953321f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ac092807b03fa0a7c292905702f605340d891350fce1dfa14fccb9143e58f499c8c8706260c3c0768aba8497002c0b4801700f6020c206828f013a3ba421086f30b56049414f930f049618e437b429f801605a400b807b01061034147809d1dd2108437985ab024a07f4125cca5143a58f499c8c85061e4d144a94169802e002c20180b101060274206838104964e1c2d586f3019626fc03c8169157632e4056829f23965d04ad7970112c603ec515883b18590a7e211888b017655720b4c403270e0274379804908421094ba0844f088e05a4a6584af0d2e13ec14f95fb25d505a63798169254d092e04180cb002e002c20685ab051e1bcc03c824b1972222c2d580bb261a5572125c6f30b56108416d930f0496329216dcef91e1e10a4765429f89f613dc30883bc851f02740b785e8849718e437b86d31e1505a6790887d1e1d02ee31b863b1e4102ce050874502ea225a041c0b1019a002c1c080b3001616ac0b4824b01762fe404182db0086035c48c4169849202ec098cbb717f102ee5f78097084228042408bf48167005c00585f304920e042d580b111d225f430a98fa810705d43358a9280f314a42928f0e80d3109455f4017801602c400b812500d2020c05980bb026201e414f828f0016005c03480b30176020c0b484ba851f02c4005801700d2020c059813100f202ec04e812508061bd4147829fa22e44ac39e83f7263d0a3e058819509760dc4092807b051e0a7c0bd80ad13b24bfc57d429f853e413a147c0b1032a12ec1b8828f029a101c97f817b14d10a3e4ac904e80f301ec05d84bb024a01e4a1c8169010a44ac3a7819ba5765b4a0b4c371024a50e404287510e9e1e9495d82772da618dc89440798092058405782a1094e0fa486d8447089e035c04e95fb08064a545b493bf038a60442a091cb0422108c03c951d023a57da098c00b002e01a405980bb010612ec04e807b08060f1442a81690dea04c49cc819b015a5c040928a028337012405781ef061904c6024816131ce0ff205dc049013a01ec201927908964eaca4b816f2b3a108c21093f509b229044d6935d2fb6567c24c960d19b24efc66792f88167005c04180bb0262002c25d8069016202cc024807b028104c603d90f92cb2118a05dc00b010612ec0348017016223ac05d81310335080e0a68a6925fe27120cdc12500f643e488b8b770ed104c60cd965b02621d240bd9169208a0fdc422419ba07222dc8714131824a596c01d874b0e9e47bc3e992bb07ee0e64bdb9044817702c403488eb032a05bc0058083013a005c25d807b273202cc3e68768816702ec6078bab016502ee81c90f70c6e65c2059cc0f2cb641643a5814d065d020e0348049002e049403d800b0a3e05fca53878529ee1d943b3814924d61f8495d98e71c5a06dc1b89361215e020c85d815f07fa659a041d497217501a6b0a8017802e020c09880cb02d201a478980b31da901a600b8083026205a4065800b017601a4a998ee129ce3c020b4d02b10aa19740af40bb82fe147c06580b1095649e49d5949724d2567405d842126ba0654a978ce715e104c605880cd0016005c04192c720ea04c40b484bb03363e5c88b912b02ae11820cdc4bb0a86066c292815b15a657347ab419ba11a110488541698016020c09886c1133a4b1c00b824b02d21bdc1e983710336443a0b4c00b002e092c04181310d822674963843702d20dc40cd94e707f60ecc7bf419b816232bc22b933717e505a60bf81692a6646447b141699eca42dc0b4906c8107005c00580830196066c25d8f131de23b54af68f071e263bc476a8553016223ac0ca8ec304560e14788817b0725066e00b80830196002c058851f02fe066c76c86f71dea0104a698ec711d63c2c0ad95548337020c065804900160a3a041c0172b9e002c125819b0dee080c0418f97289a445a041c00b01620f4c04185f3032a17fa0cdc00b0496080c17882f509760dc433f815701521d743ad87c925761dcc29286d703361a74b548319091205dcc694773a11a43b42a994888cff3d5c7ba95ed1f150bd628f817f0cfe365417a8705aa5e42da33fc82129ce14f2178c2030016092c05885f3032a17fc178904d18210bc67ab8f7515ea154c57e82f1160917fe0bf85ab296517ce20182368a7b54bc7b142038016092c1e4820288e342347c590ed28e244a217ac15701524844a584075a1563d9483694712189005e00580170dee01d417a80cb1e2635f428f817f29a654bc76383fd1e010bd603a8017001602c406686f7258e04c4238910f2a5e44aa03ac00b002e1bdc02780b105ea032c7898ef50282147c0bf94d300e90bd600580170dee0bd47898ef525923a721e9d5331b2a3e12041c0830ded0bd617a800b0dee09241e9808308e3056c2308f851b2a445a230d533283e3e5a1e9c40301622a74058819500161bdc1b88bcd0e7a05ec57d8097084201fc4ec8b0308d611dc58042f580160f241248202826705fca70877b2d51020e8958f8f259243c200bc04f0016100c05880170106027406581332bf60f4c37a82f500d10f4e04e8403089605bc42d962d2b3e4a52099c4030016005c04180cb013a525c37a813305eb149448492db097504cea4b8f071ad23b8c1fe813b1d81020e00b800b0162020c0664109b1c22162041d2c70262020c08492db172e) (q (ReplayFast.packedGroup 6 0xc86485252e5242cc1e5854684f33e8c7c88f6d0a4a1b5c0ad8279051e12f213cc15b06e2202440587c90f060c64b9796a884af092c2008017046d092e00b800b0006092c12b928704f20a7c89b8d9522810a7e00182f901521d6c95d91a925ca05fc896966b086e10f436090fa84f3000c13c90c884af3e8c12b8f908497092c00b800b0162010c06b816521823104b1880fd1ba60474a3089710232105c04d424b802e002c0018123049612ac292829f1f461bdcc4292f6853f14942558123053e4a1cb79921f0eb64aec46d81b8853f14947b6815b18460a3e21b843d0d823dea12bcf6d29ce3e62125c123002e002c00180b1024e06cc7c890c9250e0dc4054875b257606e40d8851505f205dc2009258836712740b29443188243547b5408f8792000c91e9821291643a200bc00b000602c4047829f002e35740b680cb07da06cc292825702f6053c2209253051e049478f83c704950a3e914828e888302c4130824f14c9095e0018ec9024a095a0d9c0031e1a04940d943ed801602c400b816d04c2032c6ae829f011e000c091963d292a5c9416681b30a4a095c0bd8903029e29942128a6104d229ca12bcec907da40820d9cf0d07da424a00bc29f011e002c00180b1080e06cc06680170a4a095c220817b2c4612445b0877d28764fbc360910888c3214c47e90fa8883000c8338441283e412a220c04307925ad4036809b21ba41d416d431d886e1b0212bc0030016023c14f80171e9612447d1831d04ae3e1a18ec0030016023c14f81b30162033400b8f4b00860f24b5a806d0136437483a84291ef50c367c89055320e444212bc3f700c24f6a0d9c00b011e0a7c00180b1019a0c3422081230006101c18e846101de1b0412b877d036605ec83382db1e95095e0018757256e118c12b95db207d118e7a595411ef5118604a8123000602c4230817b1e965bcc3ad92bb03720db4130831488c306cc5378a610efa10943ab8a7304d209b4b7996ab1e950c762038f9120aa05ec301430d81620334093831d0016023c14f800312aa064c1ae830d0883149400bd1371f22005c82a430d82ee02540918003080e06cc18a877d01de1d5c360830d088210f47bd8257207d11067c8962721e5101e203814f02b23d2a203d89f1f210c76058831d01990e4e126891d084a2c941338af0863b025c00580b104c2000c14f8169032a093c589429f811e002c00180b10142035c0b1829f1aba012406580af04c20c7407e8293064a0d4c17c95bb049e0e3c2968b5c863b0a7c0248163015e032c73180a1011e002c0589495063a0d4ca9883250b7e4e749928cb30a6e2154705431d853e058c6ae80cb292a0b34b1e80b1009202bc44e800b04c2023c00182f92b4e0c54296824f162a067c62643159546109455d8a9f04ce2a0214fc0b1019a0c54ba880b102c6035c047800b008603f4130824707260d4c18e829f049e27ec0d48bbc853f02c4130829e8727002c058826100060be4127876a862b02c40668e630142002c18a9075072662c4a984393862a1b0483a80430162058c09c8e6301ae0284047800b00060e4c044932b278a36d40ac8e66872723f43609075008602c40b181391cc6035c050800301124cac9e28db5283e394218ace630142023c005839319660c542df9530862b10dc00191e72e7e0cbc18a83b307a746441ded4df22310c5689690f3062a44421c9c0a100160e4c1a9808929764e74a984393aee6058c047800b000602c417c95fd091212948a7973f065e0e4c1d98159087a528a1d9c00321f654cc8744393800644b489b90f322224694849430f8c6e4c6a186c177061a22641bc830f18c2099c5c6430f89f25cfc893428f93a6273c212828e861b2dc46258ca904d2109465642f98a3e1494896428f93aa0a3c13695f5138d0a3e4e5826b13a9023e00580b1011e5bbc0b980cb2b3a0984147852b2eb60cd412583790a52093c626428f8162023c147800b04c2567406596ef000606540b4824b0a520be419a8c1f0e1a0cb48ab9637049e2c5458d8b1d08422d043878c5c8497000c12581251e450be6058826106f2093c588428fab3a05ccb87944311d6113417c975a8497429c1f68f22811f002c00180b102e2092c187819502d20a3c60f80cd258e023cb9f832f061a0bc42948639178229ac0a5905d2a5e412a197c00312f23e62047c04308ce570c0479892861f05c43ba975b088a0c4c18780cc8627125c29584012d7a11a4a27924a861f14ac31f8862851f092c0b8800b000602c40b4828f06f23e9c06692c705e10c3683391052e6a450217ac123035e37fa178d06b228a5cd488442dba07e20d4831428f832a29a406692c705ea0b6c178814b03562c94212828f20d50bd67d1814b20cd0bc616d814b20ba40fc28f9627242206da16dcf990a3e2c942128fa7051f18e4593424b82e202c4a2190c104960c8c914975b1ba5092e73180a1001602c41259531163216fc29d96b50199092e00580b104c205c424e90d52182585c62095a71ba6091c08f985504960a3c0d4829f849e2a32147cbf308f22fe2125c0b104c2093c4fd416982f605fc82e4083887a57fa00bd5f10eba1b8c3aa400b80160e040b4812500f6005c00580b10b56020c04e840d051e3ba4379824b05b614a465c8a1f053e1bdc367902902f62c94929883e85b7) (ReplayFast.packedGroup 6 0xc0c03a80d702ca430402190d5080206cc6e995a70576047407e9463136a00742e24093893a005c050800b000602c403a83e101ae0594a2190c1008643541ff84011882569c15d811d01fa26d404981c7217d024e192986680eb127400580a101620fbc2db81652886430411b8841293604e4c4b844524ea40bc8fb82bf2e7e11a46204017801602c403a8303002e024c0269351017316d4050840307de129c4c6863d01ae0584a8e81288127005c043c37d0015005e00580170126573c050898d0c7a647c83a86c10796011c04380d70aae10dc15282b10cd24f7c2c1946f17f636ac8c88e6a8127005c00595cf008e06c200bc075001616d4050840307de12244c6801702b602e410180d52506024a101c00b131a16d4050840307de122403a80170172056c2928303094a18f4101928301ae010c1b894a3015210dc3aa875b0fba4aec8d481b90972048c23986c9020658ec2f385e32a5a438c15593892e7d080e00580b902b6149418184030c7a16d47ba843d2626200440287d50fea0dc41018f752e7e0f247ca845308ce0e5c241807f045316546504203a8be3e0205cc15b0a4a05fca7b80b90452080c74940b982fe14948c886fd017256543bd800129b64f1a114c15b0a4a100c11487e902670f24099422982fe1494101d3130172200200bc075001616d4050840307de1274244898d002e080c7838f8b21da055cc3d42038a3e05fc05c87550406055ca7b95db1ddd080e74b94a71ee5005e005898d0b6a028420183ef0912129424e807501ae18f402180171f1643b4114898d0b6a028420183ef093a395c252863d2c165cfc1e4806d040611c200bc00b0a3e05fc00b815701721dec97240b987f618f48b487ef017213b412686f92455005e181800b0c7a005cb9f83c910c6119c44a837100fe2c8a03ac00b0b6a028420183ef094e263431e80b101ae01d4a43825900920584a8e9351025357dc1b3885680eb002c0588075019a014406b863d0142647c1e58087054a0ac4334813927be51bc0b183e51c45035674c96591ee901d6ae78075001616d4050840307de127431e960b131a02c409484bb02c6035409c8223048a0564b94941f21c509163f48b5b1b763d5a094c075001616d4050840307de2634a99824502523d8c9d290a88253127424484032e7e0f2422994e1025250fc400814926263d82122d533001616d4050840307de127431e960b131a02c40b180d50272088c6ca8f530fd236ec5ad4075801602c403a8051019a06c62da80a108060fbc24e863d323e0f2c04382a5056219a49ef938f1cb101d6ae7800b0b6a028420183ef093a2634058807509763e2c87680d5007e50ac88540758086035c00585b50142100c1f7849d094a18f4b05898d0362387c382973f079201b403a8203a29e026c4b4940a83630fec0bf800b0b6a028420183ef093a12244c680b101aa208412780b90ec61d9c3ab88132c4e5d1c870408f806e5282043c5b5080618f4b05933120e9005e7c595351efd002e001800b002e023c043820305420dc412b824503621494125862520cd092e0ad852500063aec76496592da60a7c81f41b189b60dc40018f0d20aa44dc4dd8125029a5b340d8424586e2000c12582f905b60a3c75d824520b90c761b8800320aa26ec80d91108543000c86490310a4a032c4858eea8407023c00b81610406100449a4203811e01240b080af04ae080c1b880870016000c05882f9051e0a84244831d1e3e09148a0431d8006539c64b8f151dae202a14fce830ef90a3e0018f0d048a44b2101c087011e005c005800321921bdc96d84bb08025a12043c08f002e002c0018257051e080c200829f06e205bc9c39357086e0c34a0680b104c240fc4248086861b02c413083711d92093c043429f8802000c775903102f64e1c859824f2cb61d84b0c4203851e095c04780170016000c058819502d20a7c1b8816f05b60494122820320b90b6e0018ec902763c5214fc00300160a3c0b48257002e3bac81884bb0a3e124ca5393ff2166525c85f428f811e005c0588c1684af032c047c0b1011e0332122c1250a3e05fc3c294a9036d023e00b800b000609140478257051e0a7c89b90670a4a05ecb11877d23bd0a7e001800b002e09140478257051e0dc4021866b01521d743ad87a525760a7c2929055061a05ec1e4806d03620ca493f429f8006477c82a86d715a619cc2a19075207d0a3e86490310a4a12445b090d1063a42ca12bc0031f463e447a58f6d0a4a3aea047c245002e002c00182570a56010c963828f053e0dc40ab808f20ce44140bd964f247a1d743ad91230f4a4aec1e4806d10c6477c1f681b0811f055c1b8800301521d743d283c705b6069423e923d011e493c874961b00da0fb6313927e85b7055c054875b2576000c8ef82da878f02a43ad92bb000606c40bd82da853f000c37b90b3106a435a147d2c700063e8c7bd8bed1f3d095e12280170016000c0b492c704ae09e41b8815701521d6c95d92e50362147c23e924f21f509e681884bb2e6a42ca12bc0031e963db409d8f988497000c37b906702764502122c0170016000c12584a304ae035c13c9287051e44dc37b96f30eba1d6c3e492bb048a452a147c00304f2010c054875d0eb61e6c95d91a9051e0dc414f8177036a48f42928e0722210a7e96c9364851f))) (q (ReplayFast.packedGroup 6 0x582c44383ef011a1684c47824a861b141c1868cb30dfd080e00585b50c7a100c00b804103360a7414f82f525be336462984ff09ee13ec101817b24c1080e21089570406460443a429f8016005c020819b053a010c31e85b5053e1b2c04c80971ade0d4cc4791950bc61b9c19d94bc86a708f4bf6430d83260aec9a9429f802e0104005819b053a010c629863d0b6a0a7c18691950bc608f419a86c90dce0cec1a9817b06c204bc44788c1118a16549024361a97a048c28a863d0b6a02c444384fb08a248ac0829231019e52dc210960721de3e34a33910c86a7100c1a9842104050d4e28a84fb07de433c2448f41206a55b4821430d8016066c00b8041053a0a7c201863d0b6a336496f84fb004e57941c18421040605ec45c420384060de4499401f803e009cc1a429f880618f42da84f309fe0fbc921922a853b314c2da84030c7a582c058973f2d6a11741e4886300ee225427785790a2a13dca40922b1a4e09341b0825d055e320433086e7053a252cc84834324620524101817b122a5aaa101d0570d8e3d320cdc0410016005c0588195033619ac0ba852d0d96025c1c082448337010400585b5080618f4b0580b1033649ec83a83cb0d821b2c223820319b24e149ca973a8337002c14f82f50082066c11142f58c7a16d48ca833d0bc5088e201863d0b6a088ca3c823d2b710a7e00580410162005c0ca8043080618f42da819b0a5a314c36580971ade4714659899d2eea475412289111bfe06ac186419b8c7a14b44314041801618f42da80410a5625f4629923932760e042d5893b10e1010600592c70162005c0ca804102e20bd40a484030b6a0a7c0bd819b070216ac45a83ee86535564121429f880618f42da8f45053e576c3aa875b28be4aec450904529f6409a17ac63d0792218c1c084c30b5624cca4040418086005c00580b1032a010417a8ac7065205ec1a9915314da145423b86cb012e27121a9c14d029614f425d4329802e002c31e804105ea100c2da819b18a60e042d588a107de498c4c742f5816206541e483810b562adc591817f15ea055c25d4041a58e16d4201863d2c1602c40ea8041047a0bd2186c9df13c211d44f142f58dd618f42da85e305b7100ca3c42a191720fba14fd0392a5e40d2147c00320aa40fcb2c8ec8850b0c3477542598d0214d42b5424b89e2092a12bc3cd0d95092e28086fe848b24444e282f514d1077e0ef83ee84735cfc1dd96b48447336496f95b684071b041e5948d2e7d066e24c84650936100c31e85b518a6021c2f184c1098a4d9c3654087810e336208ec283050a0a9415783830685021e38590c3056a4802020c5b50c7a5c0c11e86eb0bc65cfc1e496b500ee218c2bc856b0c9256fc23395eb2455005e00580170082021c02688d5213e0584a4180cb0472000c08e81bd071e071c09280030362021401c874f033641ca0e3c0031e0654cc78a41bd800643241b8828e810f021c0204133800604cc87941b380063c54a978f028363015c00194a1268226a484d404181620104066408f9e06023c88c411d80a20ffc1e2902b1bfa042c1d4844720e25a22030c0031d3e3e643c287650fc238b4a4b8f868083002c02080170142000c03084a3323e41d42009531136216942e789631c0e04740d897dd055a1a5c9508e89245212ba0d8c5f71c3504767278e512fb9018608e80410016005c001991f20ea1b0447e85570aba10dc0b280d7030e0fdc030952f1ce639c4896909b02b200f4052916b0eba05dc3cd983121a20ba41ec96e4830f44648c8911082cb000c7c88f992a663e1a08ec00b008250a47084041802e000c020811d02ca43cc7bd93431ded0596001812924ee04e6b948f0c8253000c7c896591d3d00960018075025243cc87d80251ded04a600181292cb204cea53912c8253000c78a93a51e190476005811d080214acc4b8236823b43040bb80b102ca04e400180170082002c6208075057e03541f883ff023a43a487d97071ded0476001803f023a54bcc288f14823b000c78194a72231035624e80a107de49d4420407580063a7c7bd94a71f31010600b800300ea01041ff8401065e024c1d9843d07a5024e001811c808301d400b800b0006035c04984a3008203548798f7b2de61d743ad87c92576154206ac0d52e52005c0018e070361035600b80031f2210f406a8f87109e1d8c95b8b091f4d035600b8e0680830284a9885a50946010c06b80030082035487990b31c7238dc0b198612bca43540c382c10422159cb5a90e881ab0284a9885a52e52399473390c904460d4c84982e9037a45d2020c4a30086035c05080031b6a36cc7c88f7b1eda088c0b198611eba579486a8177030e010416082112d6a3e1caba93c88127010c03a80170006024c06a812921e6365487d412982ae000c17c803f2bb61d6c95d8129087a4e9c1de83c900da093c41c4129a97244b206ac00305f23e4419781331f31024e03a80170016000c06a812921e642cc71b8093076504a600b800b000602c40948149250e056409c8093036104a60058017007e000c058812902c604e404981b1087a537c9d391188363519c8884093808602841d7973f07925ad4ac28092825300fc86484bb087a4e9a08ed12d2a5e444206ac0430142000c6da8db3065e3db4b9f96b50127088c96940758142002c058849d0126) (q (ReplayFast.packedGroup 6 0x142c8ad808d0126434c1c0808e812764ec02183c900da5ad421983810b5624ca046c0b104c23d2c7b6817b049e0bac5874075808202c400582613276000c00b9375129e01d404690d3011f412c127975f217d0236005993b0162005c9ba804104c2100424b8e1700860f24036973f2d6a10cc2d5824f120d01d605882611e9612b47b6405780063d2c2148f90804b002c00b8041004a521c05881950196015c046807502de023a03ac003290e520c03a8284811b000c0b4903f21f6587c8594075824a00ec0d8405780ae009605880cd004a0fac1ef800b002e0104001816901620654021811d065e03c40bf80750126150c099813b0c4e02342948bc1165504ee00580170082009400183df07d6010c08e80f1065e05fc04980750a8604cc1f48c5f32b20234aaf96c282670fa42608a8e823b0f24b5d823881e3000c0b4903f21d243eca9f96fb0f5d01d60018169007e0e6ca4487d1029645a4a9f904a804b002c00b804101620654012948700ae032c03a808f80060be40b480b104c20a140998b152cb2212203ad487009202740b7959d09aa1764b9196291a560e042d58ac711c1015e00580170082000c0b480b1032a521c210811c804b002c00b8041000605a4058819500ae0094313808d0a5222ec5e0841d07de557c2e88b3b00ea2ce48e687151645009605880cd00060104005801701620654012805702d20234294808f07c25b2440f995911ba4894543408f966a02c4213826101322c541348af080af109405880cd0006010400b80b1032a05a4021808f00ae0f241ff973f2d6a5aec45c83ba811f010c00180410016005c0588195004a05a4046808f065e1084078811d870216ac59140f18a2a05c437584d7023a178c8a9927502963802047c3c907fe5cfcb5a96bb04c20eec45888c10c76534202bc16502fe024a012c00b002e01040588195004a015c2ed85cf12c601d404e841d07dd01d60018169011a14a459b88bb083a557a02bc0250016005c020800302d202c40ca80750196015c1e681b3084e04941f88b2b23de147c01d90fa80eb02c406680250a86002c00b80410006218c197817f012601d42f086eb15fe258cb61808c80eb000c26884d5086e05240b88f5904f240fc09d90fa804b10940018041002e05a40588195001603c4012948700ae06cc1e6812513ba58f4a4a91d325fe099470240578006521c024809d1a560a142eb8057024a56740578133029252b4b2c90fa804b03c40018041002e05a40588195001601d4012808d03e201d400181b3024a1dc41fb808e83e31454001816907fe10846fe82a112c6000c0b485d70baa65340ea84cb04f2055ca5f877d0ef61dfc3ab926b2bb61b7455990fa81e3032c02180030082005c0b480b1032a002c21080f1065e05fc0498963011a106c15085b90bae1754ca684af070207541a4947a82ff5ca41d940f187fe5cfcb5a82612d760eec86e88c1116209a4456408d85e23e9a020c00b016216d431e84032c1601040bf81f10d96023457c8051078a0a7c24b849f094233fca8385e3019a521c378408d801607c40bf80410c7a16d400b80f1232a178c14f849709420234a4390b9015a47a41c0822b0b564eec9048c53172a4f64926852502b62aaa14fc00b0b6a010420180b124420fba078c00b03e205fc020808d290e0e0404e8ee91316521c31e921b0b56314cadc8aa7047e02b49ae988f172a50e40788f1d1b763b720f8c17f001616d4201863d2c1602c429581f115f2023404e94871dd213ec378922b269e56e42f1990d31110a7621083a883e305fc005852b0a2a0104201863d0b6a005c058808d013a521c1f78ee909f60e04277922b269e07c48ca85e304ba4fec904963d015a04020f8cc530c7a48ac12685ab243656e4257823f26ba623c2b493d92872249476541eb85ea05d20bfc041001616d4201863d2c16005c058808d013a0124a4383ef02fe4d4421d822b2782066c36583c52bf65dd435f915b09524dcc9e284310d8a02b4adc88f5127a2e3c37f93d9249a03b42928ab4833716d4201863d2c1610ec296417f801601040cd86cb079a002c0cd84030b6a023404e83ef290e0124020863d002e02c4125817f232a42e42f180ad0d7212a49b9842f1cdd05fe058800b008202340cd824b0d96100c2da809d07de521c0248017032a18f49d1823f2ca656e48be86b9077212a49b981f103d610bc081963d25fe097448e837502f605fc292904e8497100c2da809d07de012431e960b02de1264c73950922fa15e49ad82a309b1066e0058041011a14b4059c4030b6a02741f780490c7a05bc4d1849b097e1084a418a412186178c29a808718624e843449396811b02c406680418196002c05880410336023483a83cb0d822be42ab844700ef080c059824b00ed080e2ab85b5080618f4b058cd90e025cec158935280ef1b2c31e973f00ee13dc101834f2455092e2da84030c7a582c1578c812a0d080e31e85b509f62a64c86922a811b002c00b819b0082010c629808d0cd605d405982030d96025c1c085ab1ade2ac4925811b1bb9080e00b8041011a05d433583810b562072059c63d2e7e218c27783810b5602cca40408d801602c400b819b18a60104201863d0b6a0a7414f82f519b24b7c10186cb012e0c34046886b23fa5bdcadc408d812e1c042da84030c7a) (ReplayFast.packedGroup 6 0x202441493c287db565c3ad92bb07d903f6010801501f90b2e0c5981683c73334905899d09b6492c08f8cf3145e2cb4169848119be13dc67b835703c6198c32386870d0633a49378cf50d1e219442686670d4233bc917960683c7267427b84f509de33cc4b3924b05760acc4ce842d0d36586c228805107de04841d492eb0a6e51acca381e303ba4e742c38f67039631ec5fd8c8d24de0b2c67a453d88d66204232899d055619243528ccc8a1f000c801450180063fc227cc0030c6218cc80744f388ae62e445244ed8bda136c2908d2289bf0de426f434b8a9a085c3df85c686130c24064834b0006400400180cb2ae23cba1a5c0c9000618c47fd430980063ab478486310612031c74b430986123b4c5d395b0861313b478584f90eba20acb01917b0cda150c3cd88370f4a1d540e585a71ace35ac12892b9167e571c13896f1037e07041a586b1061213cc777854b04421e3c3c8881b0f7a1d1c406925f092a1b6c8668715303d13ce9ac8f09078a13ca27cd6271dde3c245b1883323663bec41183c5291e257a276c0031d5a13b412882730f421e7c3ab87950fe25b7476980c71d2e589c77797b51e1213ce7ee8efa89db0de4787447188e20fba26fc5210c7232d2265c72d19c912b632d86470ab24672254cf110ae63bf2252c4ab03fa149c14f44719152118428443ad842a0eb2231c65709421184463850888c3128435e83ee8883196c2df8886828364b44398140850b149c3678284831b0634c0b44358152458cb014433ab2e4844a1d4429878a0df6028837d2e7501de3608447258e41d42ab8687079601da1a4c17106921bac74344098142553a203caef1702069c5b743fb8006402a1fbc49125050fb6292930287c318c4be843d3824a59021e3d6d325de559a1dcc29907710ef63db83b984a218b441587a50f3645ec13891850a8646ea1d9d82b09be208a002c21f076600143c943b384a218c410f82710f261e8c004926c83a7085401c926b0f12074a1bfc62d30565d8cbe1437d888e0e9a1b3d2d106fd0d862da960b26610c960509481094a129c06b84090c7a16d4b05804f1dca1684bb48e7d0bc50516024809d0806058406b84a3133254c420680cb015e05142dd832501fa52540e48e0a82830124065814086a718f4b2f434f9e3a487c784432f97724652179c2f306ce04fa18ec3710dae407a186c5a121710be6b4e894c85e3149c31a8cde85a31a0472242a1870e4f3a05cd4870092543411f80b8853f1bcc1c085ab03fa1b3c31c933f19710a3e1c086f315850a1666d920d19c509e61b886d7063109967678ef51de64fa477c4257a9d63c22127c051078a0ffc815810b2d763432125c8351e3508e632a86b52ee907c637584c52836090a0e3c4030c7a16d40deccd925be14120c3c1871195015e43f805712f6120443c405780ae11ec44441b3927a349a0d8d1d3136d061e474826d11f505fe7c6854f1ea905ee34188a682d3100c31e85b50c3647e4adb4165afca25441f7413b8c92611209cc425173904ce8f6880882532c2c7c440f1808216ec22440b39a0e5c8c68240b1a78a40aa049c5b508060274026863d2c160f1421393b30335023e5ff8a0308f23022046cd270c76556a040c0a1281626c203ac16f00922ea406598e680c30184059825680c302cc1254057824610dc23e887e8083028424e83ee804b1a7c59740178142127420183ef0b6a21842f9400b97de301c1358bbe8007000c00580170082009402b806100ea521c04084db011a023c292890b290e000c142408fa90e000c7328e6721924ec40a6831c811b4154764906311ae40c2040c003290e2f1c17c81bd038e04943c0905d2a66412a03ac06100ae010400b8003080e01d4040817b011a588c3f6877d28763c8a046c00310610206001905526863b2203ac0031e963a7c0478f9080c3009400592792756112c030816f2b3a10842f084d880c30094005844b2756018424b94cd080214ac2f089b12e4610d2030c025002e010402b949700c2000c168884680c3009402b804100c1015e0658057004a002c02080170006647c360843700ea02340bd808129ba44cc89d863b06f2093caf94081a996000c6da8db31f3e3e9cbee869f0102093c489408d9e96418c8358e13204101d63608437072a000c47e8165030e54bc230905c80af4b1c012c041002e002c00180b100ae00941478075290e0a1404690f3216614941b8884912490236b2c808c811f04942928780811b05ec0018f0d011a432203ac0170082015c012828f0006023c0208025002e000c2038057025261ec09c402580ae009400b800b0162125c03a804902de639c200852b1c2e626a03ac017004a010402b800b3276000c03a903f011f3dec3f68ef680eb14ac001849700ea05ec047982d0fda052c3be8eeb311a3c8a047c17b00063a7c7b6808d824a00ecb2d91ef05d605343a583d126e101d60018f4b2a561b7202bc0cb004a002c00b80410802000c03a840700ae40fc7bd90f302f6588c3be943b2211015e001840700ae00fcaed875b25764c04927905502f6527488897b707924324b5d9489249e150c21e8d63226651c48494075800601040058017004a02c4295993b00ea40fc7bd98d921662124a0f976121d2189c4314075808202c40058261002e100424b8e17327614ac00180750a1e)))) (q (q (ReplayFast.packedGroup 6 0x111c4bb88712fb2053c10c886680cb0114032879102aa100c3c48025111a1f34367852717bd0556032879107960332032c025111a01143c482d3072a061c3f087e702aa0f2441f852512ba10f403287d70f0a46a4b359777108e5c644384155808a1e243f3854b072a05520c3c0450f125a543f341558fce01143c48025111a1f3414282f0825f0c449ac812f083e264c0598d24825f26bc68f8d3912fe58d2059c6831ecd011602287e90b6a18f420182d30fce02cc0aa9195047a211c0f9887115520bac0c383ef025e23342cb892c830f0b4c02287e902aa465411e802503e618f420180b3155216d42f187e728a608e41c08186847301143f4863d0b6a0fac1699195047a211c43885c515321e140129327111907ce16980450fd205548ca823d0c7a16d42f187b70b8a100c05987e704721e44012888d014226341f7897f0f0a06cca8e81872ed23b94032883e830f0b4c02287e9232a08f4423863d0b6a178c34286790f9a18ec1b983051982166465e4155808a1fa42da840305a617143db85590abe117c169855f0ab2171402287e9080602cc3f38025111a16d431e8871030e56e411e81ef108e2aa40aa82eb03e62a643c287cb0f9907ce48b88cd125a349c2cd921d125d061e16980450fd2100c05985b50c7a013c2f083b123420fbc0f9818710ee349a1d8c025111a21c424886c90bc20b4c02787b70b8a01143f48403016616d431e86b9177216840d9937f26e610c41d88299246e2d1442343b185a601143f48403016608e43c885b50c7a009444681f3020a070c0a4917d24025cfcc0387e081670b4c02287e9090a1b2411c87910c7a009444683b1087a1f9c3e6863b0d3e02ca242c5b50c7a56e40f485e287631f9c11c80450fd216d431e8403004a223435487cd0a4618ec34f8cf3135e347c1f7817b1166178a11cc0450fd216d431e8403004a0b4cbda941b0ac249ec2f1823927f5011616987e7008a1e44bda991f107e4ed43f040458f9a009444680450fc2559c3eb87fd0fce10f4092975c808b009444687e705a601141aa87cd0a461a7c2414045804a223421e87e7072a18c4022883f0ae617b4128826118c631ac659857e808b1f9c31885ed07920984bc940258956011406687e705a60ec43c280250f9a147434f83550907108c2128ce086ab20f48e491c112c6108ca5a4025804a20fc1d8878508ae1f9c28f8355090a11942418cd50842342a232c46508d6192415586a486ab0d543f3448587621e1428f87e7170a120e31d87cc876314ac3f387cd06ae1a7c1bc8529196e30ac1c088dd06665d6a1c5c63d2b51009601292d50fc10d5ead69723299900963f380250a560b4c1e4885d0f9a5c6c9cd40258fce0b4c3c292d50fc20f240368017253621c40ca87cd02fa1aac01243558d3e1f32078c0a101e10b4e35887e7042e0b4c3c892d50fc20f2c94e89630f9a0de434f8b8906aa328a169c7e71b761ac2022c0450fd1019621e851709161734458845711ea018c1cc8001114a38543f1819d0ffa1212031c45707e610f428b848b0fa21f5c3ee87ef0ffa46a445283b124fa139c2418485096a001c031806506ae1abc33282d3284e0e2c3dd85330c8123d6245945d2bcd23be36785270c72509456b83371a4123b69ee86c691d342846ad48df847a12b62568df11866157c4c348db87022fda3cfc09f1a650eb63cf83ac91af18e48ee400380065d4a46ac0031c85232600190de918f000caec48c58006389a460c003138522ee001962e9173000c6f148b78006379245ac0031b9922c60018d8c915f000c6ec48ad80063eea453c0031d65228e0018eb49143000c7fe489b80063ec244cc0031fe5223e0018fe6911b000c79748898006372a43fc0031fe921f60018fda90f3000c7d5487580063eb2438c0031e4921860018fb890bf000c751485b80063eba42cc0031b79215e0018fa890a7000c7da484f80063eca426c0031bc1211e0018f28908b000c7e9483f80063cb241cc0031d5520c60018fec904f000c6e8482180063ab240ec0031d4d203e0018d4c901b000c7df480b80063702401c0031f791fc60018ea48fdb000c6e147e980063cda3f3c0031e651f860018e8a8f9b000c79c47b78006363a3d6c0031f6d1e560018ffa8f27000c800479180063caa3c4c0031e691e160018f308f07000c8034781800640523bdc0031ffd1de60018fd08eef000c7eb477380063f3a3b8c0031fd51dae0018fe88ed3000c754476780063fba3b2c0031d5d1d8e0018fe28ec3000c7fc47458006401239ec00320111c160018fde8dfb000c7fb46e38006404236ec00320191b6e0018eb08d8f000c80746b380063f92358c0031e4d1a860018fca8d3b000c7e4468f80063f32344c0031f8119fe0018fc28ce7000c809466780063ada32ec0031fc1195e0018fc48c4b000c6e346158006352a308c0031bad18060018de88bff000c6ed45f7800637522e6c0031b1117160018d8a8b7f000c6ef45878006379a2b5d525069115a61fc86330c01154614c855103f1159e94685cc8abb046c99a92b48aa72fe45f8847f140115460e191d08a8f09ac13689e68a83124c0be87af1c2a5c7440741d1892216a431b854d042e45e44138829105a1e248d487a70eee074425c827705d20a2c364836d068513d631b86b284f3056c13c87c90f8e) (q (ReplayFast.packedGroup 6 0x5ae0b591e0861b125c2959826860b101404f955e86032b9466196f7186d0b4eb7991ab2e650b4631e85b528e20b44a4485430bc61b24aed875b23524aec3ae87a5007e100c16996732e6612244c8876485a720847878efb00e618eca0242d1829262440ac8ed3064a3bea111c22323290906abf91b484730fcc27941b3881e42920cdd71f06020d8c06240b982fa4092057cbb3175e1c3c5d840ad816e15a486b4093818e0182032c3091e190186065809300ca100c04e85b50c7a01844be898d1136521c4228371029a2aa4175838125d101860498065080616d431e960b015e1d8421d8060812702bc05694870976032c3b28093078e1d8a049c0ad015e01940658765290e12ec45793510cae024c7ea8766815b019431e898d013a100c25580b901960134a438af91552066c14382a510b2639c3128615142a0bac0569198833718f42da888708064294b058dc90cc2514c2f140b980ca16d404e88870806429405c80650c7a2634201819b10ea1acca43877315520e041b882eb191218ec3b8419b80ca26340328403013a16d41f784890336056caa692cf10ad066ea438773100636ec3bb40b9880616d431e960b0b5a0c32032c0af00ca18043c185870802521c5d2887d10c2053405c876b328a1dec24880652a96090205cc065290e21f404e8401214a161c300843b2fba51a4214877b11461a847ea887e815f019405780b90c021dac2c38239290e51a49d8887d0d4221fc7ea8240817302bc0cd80b910ea521ca288772833702e4a4385b5013a100c1f7863d2c16136c21d80cb03364f0436583c52eea1afc9b9937f0d8a05240d9885f102220e20d9c5b5013a100c1f784db017218f4b05843b2782032c0cd86cb078a5dd435f9373290e4dfc36280ad26a208ac0d9851b047f50e45a640af815e08e41ca823f0196136c0308820847f521c1ca84db00f606cc11f82d300f602e41ca814d05a106ce26d80b9032a521c31e84030b6a56e4ace884511360dc40be81b315f508fe03d84db290e08fc169c061108908fe056863d0806521c05c8aa900f6136c0ca823f05a3018444d423f82fa299a11cc4db00ca1decace948711d605bc11f80cb10fa065443086a111460dc40a6817d042a29a46978a60815f019411c948710fa056c05782418196228a11cc51b047202bca4385b5013a100c1f7863d09b602e40ca80cb298e20741b8885f103a2aa41758b21163e21b46934239a90e02e446040af8916552a032c23900ca0b4402480af2a1a5674a43809d0196052416982510bda09845de83051686087c3bb87950482214a182cc7926d90b4e1b882d310890bfe50e8c9d034a2c8a178c09d013e0092168c06501960274a43950d2b3a0c2442f881d0bda0984128824187aa0bac1f88165177508e603280cb04721da406586db0c2a203ca439469103a08ac3f88371042e0e045a3423980ca17b404e94872a1a098411c88490ee621d4bb682eb0ec62eec20090a505fd08e603280cb0bda0b4411c824085a3012405785ad28d2506c2b09433281d08e606596630bda1fb440593b104710906130822b287253445a142398fe202dc9da868880cb032c032824104a25b74b3191b30db60eb43bb40658bda098411f824110061fc41b88251045650e41c08b58808b019402241558a86472c45d404582aa000c11c804505a2050440683c710050b4602282390c5a000c06585a7103a1fc494588730ec9011611c80030196011440e83b310bd011611c80450006230416882d3afd221e2168c3c70005011611c862d02aa011443a42399aba08e2142c6cf0a4e0de49b5423982aa032c40687f12d2a02da0aac0cb047218b46ae81550fe2472c2a1825122f220b43d3943904e108e600180cb04720dfc40e423980060dfc002877683e734a48d84045afa21dca001c04b0146011418481250c5a019433f93610ea21e946ae800280cb072c03241878a3e14a439e41218e0a21d44948762821718a431586c680cb042c0aa862d016e01948e58543024250e40c3412181961b6a085c1550c5a17042f688332cc61a24065822b0fe2087ca6a84251702042c45d83851705042e065822b07fe5aec04e804d021604840f98a7d015a2d220f9c1ad03562dbc8ab89ea830f01eca6a822b03a610945a480ad0f462e0453e81ad04ed05560aa8833030e0f141e588390d1215340e998ca830f05540c3880d01965a543f8418782aa17041c280cb0456108cae0415582aa18b405b8065287200e41e2850104a2457c9c041558db604be1e580658d665c3405b4045804a012c3ca4025808a1e2403287e9004a20fc41987e6804b0554438812f0f220b4c1e2935900a659dc03287e9008a1e243f386290a8610dc012888d0a4a5ddcbc5880882ab0b4c032812f0f22042c2e280532cee0f149ac855b0f62340c250802507fe01143c4888d0f6e02849448e0712fe211c61d87e10dae5c040928a32825f01143c480650fd2009444687e712ba1f6441591ae80cb05540978791008a1e24012888d0f9a1b3c03285150fce152c34f966d0292053c221887119d60b4467c415588420192097c0450f12009444687cd0d9e019428a840305a6014c3f386351cda1a7c097856302aa0e9c20f888282ab1f3403280250a5a0b4c02284030f121f9c31a888d0d9e1454736869f025e158c2a185c50f6e) (ReplayFast.packedGroup 6 0x44fc10f84e9228618f4a4085b5094e2ab49aa8621213a08ac126842b250243f4a3a8595078a532c5c444e98e7a032478b821f0c6e46c413890fd049a40ac1e29317088e59ecb2644a78e7a031c7cd8159006e027ca4097b50912552487e44a18e7a032478b80c71f36565c3ae8159228a13a484e84a72f6a1282274c73d018e3e6c0ac94212289129e027882b228660ac1dc84a489434c0487e43638b0618720a8c03f0dfa1b1c1b186ef2752500c2a184370d1e13a40fe8841115a05446e280ab00125e543aa43638dfa1b1c1b187d8891b027c11591d300e2070c4c2425584aa01144514429880a027c1f494a508c2144a12ac061114d094e1298e8d018e217a129cec521620954007924f08523b0421b94890a86094c2a5854f1d8e3b2c75c852906f218ec2748d8307024c3a214c255087a003a129c255001e217c1298ec1018e3a3421e90b1249d0f76acc800e84a710a47638ec510be094c1ee442990be10a41ee44598a5232d2214cec51d9618ec8588255001e576c3ac87d528063ae4a4485430842108c8b085292ab9095642f80c71d1a3b14129821d1d8e095476043dd818e3a3212ad4291d96024c74690b11d723b1410b93293155094e10e8ec1216218dc054875d105653ac8bc891f001d0876129821d1d8d094e1298ec90a623b2a129d6f30eba1e9442f8991091208e475c82172d8a3b2a11cd72921a237dc007421dae52003c29286372de61d74415821d1d9245e442f8405013e35546a885430a9a3ae40298311086e59a424488e707dd087631b96f30eba1e9410e87550fba20dc4159729001e14948588d4f1aa6169c21a8b652aae15243668eb90a8615141889359086e0f14b348ebf091a5404a39864104aa094c22c41df87120fcca824019a8423b52003c405013e18f42da89912c16006400383c5076a5ed42be964d0d9610c411c81df0bc6651c02883ba84730f14b268431080a027c24d89a320e237e2003c00703e326442da863d013e024c0e3919503e2178a003c0190126001c7468e971d2a3a640a78810800f0064c48899127821224202863d0b6a10a4bba86f90472000400380ab0eaa459c3f7980b1d7e147c1ee4239aeea1be425082391df6204476042398a365bcc3aa875b0fde4aec11c8ebf02fa536c27544299322122404f8f0721a210dc0e392f28033264424485b50c7a1014049945b0032005402a807300e202fc25b861f0df2480498a8437094e1284783852508511286ad984a11df512d678895b31e11129e74a8e990943147c11c40198c7a101404f801906c2158425082b10cd241c46bb822b2c9a0f9200cc4050c7a16d4b058019262a027c4c1863d0b6a178c8ca8c751322129c04993c501ae604425a40198c7a16d42f1919518ea024c00c8053096b090c09fd19505ea0cacadb813f018212da250c63d06c20e8c4c1443b914a3bea214d6691e0d0fc6202809f2aa61342007c43b04ca024c74984a11dde003c77b85b507e210a47788159096a0b4a250c43b04ca024c749800f1dee1da44c885b507e235846af86eb1de6178caac84a084cb1da40638e9308523bc41328ebd2be21d6c95d98291df109963b480c71d2610ec2148ef109e63bbcad996f3086e1d74415977304c913ce77a843b07e2003c77b8769080a027c6b08d5f093a010477c85bd0b760de431c9443146e459412388f70f9e2fda21dc00f1dee10ec77785f30ed23b7c0638e9302ae02a43aa916708523bc4bf08ebc88771da476f80c71d26055c2148ef105a61b4c77c43f188460fc476f84f30eba10ec9558e9289e7003c77b8ef908523bc429083f11dbe0dcc1a986d11de6189c3ff98b487e313cc777800f1dee3be41a98769243e0fc2279cef908523bc43b484f3093a3af40638e932be24844c1444f39df20de42148ef10a4210946008c9d066a0ccc26a4429801e3bdc3b4809f1ac2357c2798ef50a663b7c0638e9308523bbc4be85a50b763be431c8ef32b020c9c76744298ed213cc77a80c708523a4a2acc5a912624f72299c00f1dee14cc77c837309e63bd43688ef30c4e0c0c3b4809f018e108c1c08e9302ae487c42185671dde16344be8605193d14ce27983031df23bd43b480c704920de41c0863917ed13ce0078ef70ed2101404f863d131a42942da898b1d7a467c77780c71d2613cc99c81752de61d548b38edf06e2053c17596ad2f9a2a4406792d106f60b54680824289e71da40078ef7013e262c7778525001e3bdc3b4809f13163bbc0638e93131a3af42da863d2de61d6c8d48e29096b1b24adc85e31de608f4250c54328ea3b3a242c6fb16fd10a690f8ef8801f003c1848769018e10a4749400f8ed2003c1f8c0c71d25003e00783f11d79003e0078edf090a3bd431697d0801f121477a85a707e23af4af887550942003c77844a1890a3bd41f88ebd029610d4364873e890b1da4202809f1ac2357c2428edf07e23af40a5942111be3b3a242c25107e23af4bb086311de50fc63b48405008235841f8875d0152029cad88157006a3b3c8608edf2ea20a640c29625146e144429b965087e30fc477a862d0f4a094413983791df1117e4d88ba28877031c3b444298a623be21f8c769080a35846af80d487ab47641d843b3ac4e609c3ac83e90faa481c2f143b180c203321d6ca09140e11d4507437fa8fe1f941b1c8371fb9))) (q (ReplayFast.packedGroup 6 0x14bc02680831d321bec29082f1004a10142eb4083800e078c0f3852f083a020c36d8f11013e1bec29085d7aabe175cb7b842515b9175e2128cba8107078c0f380070bba14bc20e834b0bae019429396f30eba1d6c3d287ff25765b1404186fb30521cec12985990142557c2118cec8baf078c0f380070ba614bc20e80a90eb64aec02082533052020a297c34b1e46013495c8ea089870284a9841e783c6174c003804d019a108c212879f00ca079c29384a1958a5bdc64e42d1870205d455d41e7800e078c2e9804d019a1e7c04f953108463c7479182d104ca05820f1c007069601340f380cd081a0eec0f1434b86963c743188f22881b0de42d58f1d04ca3c8a1ddc149060201940ac809c86031e7c2ec975a83c701340f3840103c6033404f83d5000e0eec24b879f06ae11c42eb85d905ee355c18088852a1e5bdc65a8cbd0e4a421c78e43bb809a079c20081e3019a001c03283bb1e3a3c8c1688265157e0b2c0ba43bba84a149cb7b8ad683c7079c003804d0a5601940f18e9b1d4218ec34f8379013a0eec17b409d809a027401242f799825bdc57141e3800e079c2958065009a0564b79875d0eb61e9495d82f706f250ec3ce817702460d2c139824d0842033498b81e307774734987434b8c6618ec78d42f783ce001c29580650cce36146c3809f03665ca4007842106f9079e00382f71e463c74318842b0a3e0994aae82f7009a3a8478e80071e460b44215851f069618c43338405013e14b421081e70bae4d741f780410d76130c0e78aa283cf581c3fb822b110247ac0ec81e70776482a1a5c0071e463c7431891c932b21aac4b182a9054e284c12f825115aa108463242f7800e0de420688a31e2a3c6c04f84050a3e18ecaaf82f7069510361bc80070c6605cc04f84052abe0bdc294834ba61e32d217bd1cd0702307c19a91570a522ae42108ccd2822482a168c38104cb08f4b318edc84ab492400742358a4e04f60ac813d097107464bf91a2800f0134066863d0b6a08d42f385e326ba150c003898d03a2073c62984032c16027c4c882550d96522400793cb078a15841cf82b30a5e099211ac04d000e26340e881cf18a6100c31e85b52c1608d40b9809f13221e7c0f581750a8609543659489001e4f2cc7a83c5073e0acc297822b04cb50245c74255813e108427d84ef2c9a50d211ac04d019a08d437586c9000e26340e881cf080618f42da960b1322467c24482550a8617841328383054a5514a44800e84cb26340e784030c7a16d4b05983d177208ac567425598a618f48ca823d04561f0478480b700f2560a11ac04d000e26340e881cf18a6094c20185b50c7a16ac1c08897157e2b04852898b019a486c8cf8abd267216548bf8aae83a3001c4c68253009a0bc44c58e97029e3a6c2da863d18a63a841bc863b0d3e33045718381066e5bdc2f3400782e6001c00789910912027c201863d0b6a582c629823503a210ac78e8d850a3e51c412a8edd28b6317c2509559039e16ac1c084c7157507460b9863d000e314c11a800f13221224294825528b6094cab781d11e210956007852d0d960f3495783af1ad20b447844235809a3a6c74c8ea10a3e074631d934882e701340664167813e10141f7416182ea2ada04ec04d0292053c9548e8c810755ec78b404d818e05cc410804d10be053c2928061114e020c007843d2a8220143ea95430fe2357462b881c8107031c0b988210a4a09542018061114e02740418d5d0dea242440e4083818e05cc410804d10be053c2928061114e1fc436d831d103a05b40e8404d818e05cc4108061114e095430a880f02c264b43f8808304ca013436d88c90c6e085c8bc8823105a1fbc3d38277046a067c41c80b52f761d92026c16102ce031c03081731042229cc9687f101060994865804d0b52149444e86db045618dc18a824d069505860638173104201844538255103a0dc436b804902c2103406b8765241e4b045444173818e1874211842104aa100c30a880f00c2229c333863906f214a465a955d183e05cc8ab8ad727e6067417b8ba9032a2f0230ec0c700c2229c333863906f214a430e8c9d0db647349cd461d884a14ac9878381183e05cca67915715962cb40ce93f28a8b09442a245f3aace3df22f7c421084a512c56a45cd843e1716beb95668b5b027ca9892a32145165ec8a84210595011e1d8858300c200940238705323e41d4344854328e9011e030802502b2011c3b585310ee1011eb9f845d2d6a194c20083c91bfa01b4023991f216a1b041f185ef21ba47c404d821701de22422c1c0612e5200922b3c6b323920d5440a880d042e2e622a4d2a50eba20ac8bd8543078a511a1f3c3f507cd15164b28f5a89e700fc01b82648883100424b847108c61104279442d892e100494f9357085a3892299d849252113ce95a8469056e1c22264c4c92cc113ae6a0929889d310b404f811b24960acc0378b5e894f3a74750863922f10d6633c86ec86430d6419091e08943268caac442b8e7a1284215911b094e631c7cd44a7818e1cf2250c0c91e2d10ae39e80c91e2e031c7cd842b225e525c87e84a122864a943ac87d5236244fa250c73d018e3e6c215912f292e43f42028e751cee035482f964f0eb249ac0648f17024a4d8489f442b8e7a032478b80c71f36101404f95970eba1d643d287d50942) (q (ReplayFast.packedGroup 6 0x2afc210897f183e455cb9596351999043e2118425158903460268079004a02ecb5296b11d220ba413c407980f25bccb94800f02e614943ad91a901a205e43ae882b0176001c31b93c3053e5a94087825280f305cc06880bb1e1218dc0df81c108463c2403c8f0f06f21a7c65a91cd0105070678491d900f23c3c1bc83ba837f02ec0688f09106a003c21081bf2b5a258c1d241bf81a23c24787869f0a2a02ec31b808282f30d3c05d40d1809a0334068852b01761004003879f0b4a05e41c78427078a003c2798835061a3c743648639252105e6068879f0b76027c24b852b0802001c0bc808b12de1424234842d02e213220bcc09f0a561004213974f0799034605d821d01a2228c78d8637106a003cb5281cf04a602a43ae875b105646a443d80650a4a043e982959281a302ec068810f039e094c97a9557001e150c9d592f300ca10dca6e4135886e0c42087c21d009a5a9406640d1843a1b6c068882d0ebe57c4b528ec481a335e46ba80bb0c5a169c26d85c90b8e19b412581cf04a602a43ae87550eb620dc3cd916725721514a1095c7230a0bbc176837906ee002400681c1037e088409a878f10361d1c3d9969b092a116c0bc80d1021d092e36d96a5043b092c10e431da6b2003a125c0bb000e1454295806506964a3c252421d8176001c206806530b25bcc3ae875510561f74125843522f660ac44585430a962074b7c800f26b20f1477083e728e60874229958684970194b79875d0f9220acc2c80bb000e013478d824b1dd618dc007831d10860dc436b831b2ff23b6c109828b0a86014c9b4440d81761034a6693570d92052421a80a911463c6c3ae879f0c6e20acbd2440d886e49241fac44b001d0f462118a94826b4ae41b7837704a216bcb4685fd07a202a43ae87550f36459c9bc91852e220034432813502f21db205dc0071e3202ec21284231e420de429483bb8d3e120c8e68c9c871f108c04f9699322a5934aea8605262e140c4cf426585560adc15d874d184102ee0038f1904ca02ec7908357061714a4165c69f010509960038f190176001c7858265000e149478c8f210d3e563ca124265800e3c6421080bb24e63c8211cc001072108d62158e4d1e09075642f8765009a00940e78811292e20e20ddc4230615020e2418b8480231b4c11a4007809a001c16580cc800f020c0dd81d5000e019411e826504725bcc3ae879b0f4a1d548c280110f563c4425d837f8c625f0a132c083037607540038065047a013474f8e991d2216bc24583f904ca056c32897b5001d0b2e0dd8007077610320f1c18b117e471c49f41bb837607560ea80071db6020c769804d1d1e14c476e41bb8106001c03281bb009a078c1bf8e9b0a4a0274012840112c23a54bda800f087a0e3c3cb87990faa46a41cb9541097a150c74686c90bd61094165438f809a020c00380651d36258474a97b5001e0094039809d08020e3c3eb91a92a823a342d68596871f020c0038065009a3a6c4b08e952f6a003c21e9913073106ee1bf82510106001c03296f30eba1e6c8c281bb071e5ca4007438f800e506cbda856100a6645c72a888118f24bc4288924b179627ec23c8bc286ff020c0038065009a3a7c0ac96f30eb646a42929729001e506c2b09441086e12f4211974c83c7020c0038065009a078c74f82399e2a122c11c41e38106001c032804d03c6003ca0d97b5086e0dfc74c8f111dfa12a431883f512890dfead98265809a3a6c1bf8e9483c7020c0038065009a0e1c0f18083000e019402697291d31078e3d587b90eaa5bcc7504083800e0d2c1c7808306f216ac3338d851b0e3c8c78e8265013e10142564083800e0d2c1c7804d094200947508e9b080a078c34f852f07023a4409885d3010601040a682528a5f013401284051a8a352417888de83c7013400384a11d3e09441a581e317ee32645e444a1800e0d2c250800f071e00fcb1392b90eba1d6478d88a31e461e943a187d5080a5b141cd85430b32163429781e322c2236a297c007069618742ce842318110e3e0ea804d071d1286003834b03aa0134a14838f9d1e3b74ab88eda83cf509c77041d583aa079c0e5804d071e3a447508e9709420274293822b16da0de4041852f084a2d32297c04d1d420de40418e9b000e3a7c3178a8516f20cdc29785ea894301341c78ea11d32001c2b48e9e881b1034041438f83aa0e3c3f98308871f00f40ea81cb000e019478d8f23071e056499480aa83ab079c0e5804d000e075474f8f1b1dd60e3c01e8f232d8a1e843ab80ab2c4e073c6e7800e83ab128420281d50bae187c2e886210ad2598ca108f1102925d6a310d6631e39187e02081cf284118762e9840d010601040e745d783aa12840268ea10c3a174c2eb461d809a079c7488d4903aa022c250861d0b9e37c230ec04d1d42175e3cf85691d310756003834b03c60752297c04d1d422f9474d41d583ce14bc0e5822b16a2085c6bd81d48a5f072c115924d16a11286250800711451286b3186da890b0ffc1e2842683cf079c0ab8007007a072c055875d0f4a121478d838f2d8a3c8a242c1e702ae50820f3c04d004a001c0268303039608ac5b6837103ce3a641c08b470776020a0f3c04d1d3e2db41158405013e136c750955f07021212041c00703c6079c29780831e2a148421284230941020e0f1800703ce) (ReplayFast.packedGroup 6 0x46cc8d482f90d16145c76140d180ca01e425d83911dc102762d4803500ca4ac403c80ab013a1d540f384ba80c7003401a80652562001c00784f301561d743aa882b0f36459c03194eb1dcd027601a8065256202ac3aa91670eba1e6c031c2f904a5003601a80652562006403c800704a6003478985a92de61d74415809d001e018c979409d80ca0fdc01a405f80f2001c7898035007a017a006c2530606019403c8dbf006a4ac404f8007009a146c0be809d048e5bccad9813d0eba1d543ad969f0d9219bc3cd91672576033c006828101a604dcc1481b505d20bbc1b68341068a0a4c07b95bb01a254841198d7f0db216c4b3740d186da0934135826706ea10945a8409d84a600d40328019009e0a6428d96f30eaa1d6c8b392bb0c15019601480071e160194007809d0eba20ac12b409d806a0194b13800e80cb001c0148f0b0b5200d403c8f0700324bcc8158f090a863dbc411882d0fba1d7c478843a80c70c3c788405f80f213d47884029803201940b8805f080a027c03c802925e640ac93c8423037a1084acf4029806a00a400c806500f2001c00784f32c4e018c3ae882b29d63c4478e80b72ade5dcc7624065880a027c00c949302ca00d40e7825301521d6c95d804d000e092401a80790b560e045ec82eb03fa60a425d4029800e101400c8f19005208dca2197712e460cac1918f2106f21a7c5fc4029800e01e478980351d8e019437b8029001e589ca71875480cb001c76380791e2636046be8035080a027c00c8171135a3c840e7956f3052003c3be906f0eae62ac76c405f800e017c78f85af04a201e47898035080a006478c96631db2013c04e8ec70926073c0be95470efa60a47904063a2ee00d202fc03500be018c3c6800f0c5a094495c8379003201e4815823480c7017c316803525720de478e405f8b5200d40038f1b0c6e017c00784f30481017e03c8f150b52101400c92f32056150c78185c71046017c4958ec8806b01340038e9d080a027c00c803500c63a5c04e8e8d01a2092474882eb00ca05945f586d11d4101960268019080a00d40318e97013a3a340688e9105d6001c12480652056003c0398e9d013e25fc0cd8e9b0c6e152c5f3899717c5034603c804d1d32018c74b80071d3a05c475086390a3a3a6c22182ca813b383c11b4065809a018c74b8035000e3a742d4840500323a5404e80651d1a61ac11b4065809a001c74e85a91d2a01e474c83f30712019204ec079009a3a641f9838900325dc4746806589260f6c40987ae80c701340038e9d0b5201e474c8d431a8e00640328e9500c6509c007882325e6150c7b78e9a80cb01340038e9d003240ac1ee8e9a806b01340038e9d006a013c0288e8f2efe003a018d85900f2001c784888b2e663c42014c079000e3c4c00c902b1e0224a437b401980320fd4a8a809c803300a421b8079009a0194018800f00320bc474c8e9f0916146c06887f910024f9474d824f1d2a115c84b98a881a300640268031001e00a474f80791d320bc43ee8e9b049e51fc74a4019805201940ac80f101a200a40328079086e56cc00c80790062003c0148d03021d034621b80d0821f3c444198efc81e300a4032843700f256cc78a40318052019421b8079009a00c478a95b31d3d00c60148065000e01340188e9d02b201e400380311e2600a4032804d1d3a00fc21b93a68063043c2d38079009a00c474c83f90052019403c804d1d320e1c21b95048063043c3168437006200a40328079007e03c494280ab1daa12ec3ae804f0771043e014806500f2013408781591d31043e1fc802900ca122c2d3843700620e1c026815902b63a3c748804f05320ef2078c3f90b4e00fca0382a0805304cc225809d026603c421b807901a212d431b80292b66043c4128437013a03c40998079096a034431b80292b6635b46b480a7015256c401a989130b23b4cba892890ab6060a087c51f1ada35a404e843700f212d406881330a8615347698053021e0f1477d83f308ae5394129817901526164ba89289030752540e281b082f31d543ac87dd0fea060a014c0d100f235c46b98f070a4a434494783d9091236fcc1b958102ce00a476a40f1813a10dc12a8403086e027403c87652b66208430a880f01e20752099c09d086e0952087c5430a960c72068c079000e3c4cad98f0a817718e4aef409d809a3a8402680071d3a027474b80791d3210dc28c86390175027604e83f480c7018c11c93c881771b3c099409d809a001c74e84371d36152c1cb87d91056129a03cc04d080201e417880251a92351404e8e97092e043c0f6916501a202ec0268079013a3a5ca6686c926ae052408780250f3e16942e48829105a1f1c3d381791d220dc48b7932d063260547464179809a01e404e87751d2d043e02680791d3e094405d810f0c5a009404e8e970f3e16946a28d492ece013c74697d11d2205c419382992eb614dc29f81f90d92084c3df85c881bb062c06e410f809a01e474f97651d1d034603c804d017618dc74d409d8a4a01e404e84ab009a02ec0038ea106f218e4367810f051e03440ba410f8176013403c8ea106f2149408781790846109464e8333066e0eaa0bcc10f0176013403c8ea10d9e18e41bc809d11de1084650833719e9043e05d804d00f23a84367863906f2149404e82f10802001c08788ef15ca))))) (q (q (q (ReplayFast.packedGroup 6 0x12610f930b0ea21e940248090816b589c0124091ad8a19ca024d30b0ea21e943a587d3043e46c40484045816a0094022804901ee00040a2816d0c6e1494985874b256e49949e187731aba22ec8bc416d828a011407b969500010516022804901ee00042e6888e809302d401280cb000204942928045000a012405a80250c6e087c9f993092c7a52548e9874b0ea221a43d2814509560a7a0a2c049008a18dc29280b5004a35740b6825d04ee09c41b68315033e0e4cad39725098605142dd885502ab4f8c8154049808a02d401280490a4a03dc000821f024a4c243a5874f0f0e4aec3fe96d30dee357434e822b007256242a18155262a10842118437090e2e6a022c04507f503de05a80f681a308542e24045808a034405a80250d66466c0a0c0cb0001011606880b5004a011436e80b5004a0504429814f0922032c0008125039d050642685bf039602d401280cb0002050442a815f20561a1c4288976828314040a295510a1d034605a8025008a0bc425586dd016e14942018d5d0eee315c4298927028102d6b9480d10a4a014405a8543041a0feca3a869d1dfe156c10786c12cee0004b408898841f22dc45c96f30eb646a43ae87a5086e111c9e295b32eee1d143d68e6312ee1bdc1bf86e2841b150cb79875d1056001c360843721a20f647b788ec816b0144b79875b23524aec292907525e60ea40008005086e0f14b4096d32b665ddc3bc88270ece02d442d41e78912122c24883ef0142213a0efc7810ed655bc43041d5848a24446ff81ab035a276a0e7c3fb050a1b1a0e0c637304906fe9f288010fde0fe428b848b0712115c0ef85f109ce16942fc8d111a12260462d400380c21dec00188a0832722bc2ff86608307087c5c741799bfa0efc1e090710af211220b9d1a70f4104860908772829b29342c78a50826712bc4d9850480d755bc37e402d89a6531426c401f81e201ac10694bb01ee007c01680430416083c03d972900f2226c41a94710afa052c450867f0266522425b85b50c7a1c042a185e31fb248240fc402d8146214c3ca920507ed007e15a820d00d652ec07880f70552007c429814b2c9e493c3ad92bb0d561b1c1c185292ade0de4b43850f08fe14ac65b401f856a0834105801f00d652ec02180f101ee0af441a9471005a1a743d6814b2c9e52243ae875b0a861f2495d855103f21bdc14583712c220c6cc458744805b03c407b9471041a007c03594bb05521aac06c868f115a052c1a494890b56150c01641378296055c43c402d85520ad41c186ab0086082c106806b03f2589c3ac87d50dde04dc1088995161a10840164137928e16644674133913620c4c508760821f143c28098a110a503de065802481e3007c36086b305521aac074c77101b314a434f863b0105034e10b875d0f4a0246b628770805b0f2403586ff0236024491d401f803e0f2c06580250842105c2118091012e0aa4105820d00d60ad415882bd057652ec0c980d30422039c07480d9054614ec29a83ef005a131424b85e311760e0c0c389111665036615a82bb0326034c10880e701b20aa4ba584510d060e0c553824502b21e4a069c20b041e0ad4154802707d621ac1bd8c25066a0ccc19684d528ee52f200fc0d3041601ac0658025041a52ec021809b01de26140789279086e007c0a5924910e903c6106889b0296007a069c20b00d6032c012820d0086056404d80ef003e2612068c771243e223a04ec267170d01e6184877a80cb0d5c8e695ad08ca5c8caeb8815084a32ac032872d0e4234da032ccab1a361c5468e404d80c60134030802500ca1e0c28e80070c02161caf4947110c21a8406a8355082a10649cd40658a560d5c211939a809b018c31d869f00ca0d5c026406580c61e0c28e863b00c2009430085872bd251c443086a12c2e035420d955c80c7018401281510f01017e317830a809b14a404140358e964c22018c0250a5600dc1e2850127021d2c3ab887b23fe40b405240298b4e14ca002c0cd003200040308045000a0fea00cc007004a0184006877b00021494092802900320494371887d06e2003c36e402980c21b8c0a488c502da124443e86d706e24daa00cc007004a000436e80610dc65b44350803909e9003e10f936125f65812006c007004a018437180012b3a003443e823b0d42466c3b5909f292e21ec43086dd10fe15043c1400d8002001c1788025001e21fc1ff800d0ed60dc4181816f00c21b8c092919b0d4213f44308165029a0bac4e692ff2f99003e03086e3001a1dac8c486a109fa21840a685a905d64b143c0400d82de427ca4b844b10c221fc9ab89290f05001e05180cc800305cc0008065006a0564054875b235200a4018800d0b52001c0278065006a0564054875d10560064a758f6f001e150c98a400780020034032803502b202a43ad91a90052017cb488ecd007a13d40184001806a0194000815901520064bb9805f05a600340268007048e058c28d8a97084a2a6c2e186370eba02dc01e977c80bf01e402f8ed4801b019401a800102b2006403c8007009a3c4c28d800d2ee6058c12390ac801b019403c80071e26122c01a86f700223c82000c03500ca4ac403c8007001a00047898ec70dee0bac3e58f208003003403280791b7e00d495880190b52018c979902b0a86027400080d10dae172c411882922ce) (q (ReplayFast.packedGroup 6 0x398c429403f8006018401286b3323e02dc01e85bf109a0f2c1be85b90d8210dc83a9331084e214c28a9464801b000c03080250f2a001c00683cb2d020002006c0030b6a01442df884d000e0ebc36583a906fa4e14a1a4007800601840128007008e100c31e800d0b7e00fc3598051292e0f1424297b520560ea43ca8515016e10dc1b0803d28ca214a01fc05f000e000c02385b5001a00fc3ca8deb10a618f4030802518be576ca4486c70eee1d742a183730f92012a02fc0070006011c2da800d007e1e546f5885300c2052c012403f800601840128159000e000c023843d00be214c4c6850f00c2009401f93a680bf000c03096df0049012e2f186c92585011e00386dd003f000c03080252af61b1a006c501000f001c006801f008e1daca4b887e808f000c03080cd0006314c00f800d258e03a200fc029008e007c2018003001a16d4020863d00c2009402583c918a6317c1c0800300c2009409b85ab291208a4651404b8806000c2da804100c200943b3806b10b5011e00f8003001a18f4295886318a6036437e401f872a0034003800300c2009400c887f1c0e1e040ef80d906ae1e0a006c00700060184012800d003e1dec3b58047007e1e0c0ac9554803f003400f804b0e0a017c000800300c20094b90959680bf100c001863d0b6a582cb9f96b510c615e402f806d09de13dc3b894811a4e0de431d894280db000c43185152e7e010c4448061004a079c09e86c90bc6179c2af81ef047a10240ba95c280bf000c0308025101a034cad840458006018402280248097007c024c583000501169d487db0ebe000c03080b4803f20c401480030c7a218c29683c9000618f4431973f080616d427b879332b20232006c003001a007c1d840298762000a00fc00300c201dc00183cb0a5a1b2a006c00700061dec00c887f008e23f2003c00300c200942f6800d003e001c00280470d8223f421b95b30ecd001e2f680070611007e006801f00520c2200fc04507fe00342f68003000a011c021811d2e7e01b4b5a83c91c0e009c00f8043000601842c0865b1966453c233809b147a5eaa022c00d0bda000c030802510621c140ac8047087a00fca8c876680630004014c00300c25064012400d8006018400692d5292e000405496b5079213e42f6856f003e505c2c086470bda09840018061004a00a443a884902965f44a108bbf0ee608f440640298006018401294710d46017c456868f2fa2358c0fe400d80060184012800d00024b1c38286312ae20542006c5ed000f01ec0024003800e003496394970002000c952875924d600a498585008053000c003800d258e000495287550fba49e40518e2d285a00c4287400d808a1e54022800d0ec201244188457000e00a400086c1133a41d41e5896319ae1e4a024c04500520004003807920ea1b041e5800d0ec25cfc036810916d6479c94b80a103d2226c0be97088053011401480491062000c450877b0a92001a024c04500060034b5187608053100c022800d0ec2000c2fb8611000e5a8c28f812510620f148158447089e5a4c97585790812226c0a5817d0c0500360228003000e0034000803700520f149af88308053000c0068001006e011409280050bee18440038051074e111c227879312ee226c0a580a518921d6a006c045000622842fb8611000e01ec360907500f2111c22785430f2625dc31c889b104a57c2001c0250282011400688a100061e5407b867f042e231c0e987a32d8a1e4a001c025008a003400185f7000e032c3b08001024a00a43ca93610e921f74716883107fa057a014c045004a003400380030196000409287610a3e22842fb82f100a2226c0ca817d09264ffc418815f078a1e54b2981c1043e474c577400d804a0bc40039497258e4eac93c844b02de024402584210846105cacf81bd0019001e02486b3009205140148007002e01d4085c50f0d8e55bc42940078052001c024814500ea18fc0858119025e1b8c3c1878103be18e40cf412f89f204bc03a419fa18258c46208dd3205e5d2c093920a825f55c43634119821601d41e4841307f61b740878119025d042e31f83fb0a1e1b74363810b09d905b64b6898509a500a6024814502da14ac24b8075007e0fec36e862d005105b6295849700ea005c42996270eba1f24c1392490d9210dc8b787750eed001e0248145000e01d601280cb00ea012c00c4075804a005c03a80cb00020fec28788532336147c05b8d5d0ede1dda0a2c049008a1e5207bc0450802228417880251aba2664422889b070205941b882eb11aa1bcc64540a9802e381a048c04b00ea032c0064049808a024431b80f7004a20d432e80490ec6147c0a2877302e202a40a58875002e1dac3b8844300bd02a6054875d0eb61e9495d816d06f21dc20b6c277037206d410b8123191e5d4440641458a3e055c1b880a90eb64aecb0881b52fe221d2024c04501ee009404888350cba18dc02480010086125c295816d0ee6055c42183710152084c10b875d101a20ac3e4814482db1dd422686a301d105168bc854326d20a2cc29890481ef01240a0409180920004021888f01960114450802528e200fc34e80a724921d743ac84370f4a1f5437785430122084cb108025014e1d6c95d875d0f92011445086f726d2055c1b8828b062e0c6c17486c9288653343d696110e89) (ReplayFast.packedGroup 6 0x494624403f8006128c0b3818b081e144c21483651c39009e00180730b5a6452005c00b007e009a022c125000100fe0028003094600fcc8a84210c3222fa01fc00300e616b2013c0030016096c251818b081e009c08d81472d4a4782013c0050006002c251818b081e1864289400b8006062c20780c5004262dc0638e21004e2634190803103c609242108425001500c6b528002805328244ec81a71401009e00280030946212c0c5840f0a565b3c4be9587105e18642dd8e2102d610b2012d1351f42041c881401f9f123e847af93b71f4d006664a91d7299900360068002802f031c001400d81920002003c0c90005001604f80038006005c003863d0032000c003863d001a01ec03c80490009001e0028017001a000c00f843d000e16d4cac80d90f25001e00b800d000e000c03080250ef61f0c03c401f808a001200bc00d000a000c03080252e521e52006c00500060184012800d0052105c21083b30dd65c8c1c08017109a16fc363801f01aa263c36e898b0215005e002800300c20094006802908420eccb9186eb000e0ebc1ca83cd0132025c20b80310b6a005c013924f291210dc2a187c1098e015c1f74031800a000c0308025001a00a400383af072a0f3421083b30dd60e04b9186df0132105c031898f150e557ca2c8263092e497422f4029801a001400383af000600a4018804d00c615cc3178cef045e15fcb5986470d46581a018c0050052000c0308025001a100c2da8c530d96010462f80272912150c4b589a30bc500a6006961b000e0ebc0018061004a21342df8029080603540874029800e0034b0d850f08ae1b1c28e83af0dba1bec31992710a7a2f6a013c00300c204dc012400d884a00342008497253e000c31e826132760e041ab8029004e53342ef955311c6025402b4027801a000c31e8005000e0ebc0308025086e1114189985711090036014800d0062108c20e803f1456022404a8026807f010c41e91c12b5a47249564031800e0ebc2359235133a2414b504027804e135407784d0804f001400383af000618f40318061004a00a40938c41021e1a7c02685730086022c1f584990936557c68789490cae17fc2d080e1030e48ec68c400d800e0ebcb91800d0d3648d4c40899d083a000c02b9552801b000cb9185df0846227a002c003001a009c31e8031258e0012018c003004e18f40068007075e018401286b30ed61dc42b987c300ca1a7c000804719e2107c294804a804f00340138031111222d43b586b3000600fc200993b01aa1dcc1f08874807f003401380310d66001c3b58573111222d41d7800300c200943b184572d46147ca72800110ea011c86080d529da334c209881680634b1c0144027801a000c20185b52c1600c457c92c72756112ca14855700be4dec1f780270a56533411585e1007e23ca013c403000616d457c93ab0aae582c02f937b07de009c00383af25be50d42258051008256dc629998302e201ac1b389b280d7001c39e88ad125207f202fc44b258e014415982a502565ea201fc0030b6a001c1d7943508060104c9d898b299a456c2f08c5311fe23ec46588e50b364192018c0310a521dc2018c6b3000e100c001800d0b6a01041d7803f0dd61dc434f8031024100fe2018003001a16d40208875007e1d8cc9d898b0a565d6c3b9838115525c4c623403f800e000c03095e9004900c6001898b0a560d5c4c9400d800e0ebc0018061004a0034018803f0b6a017c32e852500d6314c3b8869f00da01d42f18543286a01dc3698773047a51d440640779a4a26e427d4075800601844c6865d10ea124401285250d9204f2036c00d006200fc02f800300c201ac4c687710d3e197443a8491000e0094ab085250b6a0ebcadc91950d9250d425c86f910121ffc31d873680d7001c018803f00be1974292800300c200942da8403075e1d8c0f3806b100201b4adc82230d92465c3b9406d800e00c401f8403000616d402f865d0a4a1d8c0f3806b10020fcc22b8061004a0ebc03687e3102649f427381770df212dc66c85e30d92188c25c8e290292234c43a406d800e100c00185b50a4a1d8c0f3806b0eaa0184a11802480d70fcc22b87dd0fde38aca0e405f8052000c57c84030b6a582c00383af00c2009483a83cb0d8250d42ab86cb086e111c101938506fa064cad985f6807f00c4006800300c2009401f805f00d6006403d83cb0d8201e4ad784370a4a01b4ad9878280db001c2b98cdc8033001c001806100320092035c007075e000c03080252d6641d400c405f80a2001c1d7805f2d660a7202fc00500be532c06c878080bf0f2c00385730c6233ba01fc031001a0014023803f0cba1494003876b0ae618c468b403f800e1dac2b98631084233ba018c00d000e000c31e803f0ed6197401887710ae61a7c29184250097000c31e80470ace3462023c007075e03c42c2403f800618f40038061004a00fc1e5801980021f0c00c403f8006532c028863d000e0ebc1d496b30bba000c31e803f0f021a7c604403f980a001a006c00300c2009442685bf0d661e54006863d000a1b1c83a83cb0d82647c29185cf06fa10dc05b803d28ca214c2618e630a1e51f43bb400d8006018401287950d6616fc4268007075e003436e800520ea0f2c360991f2d660df421b80b7007e0f7c200850f133a51f40df877702a6))) (q (ReplayFast.packedGroup 6 0x79e00289b083bf00146e441db800a45920e9c0050e99073e3068002839700144d341bf800a221a0dec005133506d61da800283630014104419f800a0f8a08ac005022906564c8800283270014aa94191a3b2000a0c7d5110005062e00284fa831364540014187add6000a0c2c005131505e6b58800282df5364001416b800a60420afd64d0005054e706800282a34df4001414da4a2000a0a3cdef0005051698b800282835d24001413f800a186209ec005117904de0028984826b00144c1412f800a25fa095d5a5000504a6002896e824f001441d41218312000a08ed15900050316062800280e301c4001406f80de000a08cc4110005043e00283ee80cf019c0014033800a00ca085c18b0005041e0c8800281eb061400140f1831e000a05ec0bd0005030606080028187030c00140e1881e000a063c40b000502fe202800280e701cc00140778eba52143ac4065843e3e82025cb8f0cf62dcc02580f102162e3202bc0052e9d00ae0028003018e019483a8001080a4eac02892f3089e0ea421b83c50842108c0158213024a015c5b691db01c2087c7c680cb1f3e36b42928463020e13a40e298112b0e07e403880bf240a03d407d85850bea2b5a02bc00320ea000406393ab25e601441d483c5084200ac211844f080a087c09282132872015c886852502b255dc1368a4501de2b5a02bc005000600dcb4093812d4612c4894874b08c61d5c2749587240a4eb2015c0510752108c1e292f300ca41d4000802b045e220435491eb00ee049402b4077a0ea00ac0008125010a1d2c3ab92a5000641d4000812500a222048f583a9078a019411784212756031c7c68f9f0a4a4fcc2fd85f48057000c02883a9084610841e292f3086e4eac063806520ea000408794952dfa5b040778585174600ac7c680cb0a4a00fc9028a808057000c02883a920ea00040878123010a1d2c3ab842325e65bf41e28065292a16145d180c727565b0401b959500ee44a4886803f00ba4814015410f800601441d4842308420f149d580c700ca41d4000810f024a27c44f989f713f2149423a85951f1a44342759132821f01441d4842325e6019483a80012e960aa415382e104be04944fb854713d1042e2398b928093495c02441099c5a09fc7cc40b3800a02ca083c003000a101423193c48097012c4f840f188fa11dc5c5404b809627b2074c9ef13f211d44f840e185620382065cf8d1f2a3e0c29281251615032600280030422504c91d4077a7ae4432032d4cb0006019420280770192032c0f88005000616d431e8991232a25fc9799373182a4dfc9fd82f3027d032e0018005080a01dc4bf93ab1d024bca064c003000a10144bf80cb00ca01cc1e2960102f21b2cb1940778006032c032807701920f14c8a96012c9a47643049411183e0282064c005000601dc1c580170196019483a8405288e108c55380c90aaa023428280e9048e30ba074c555011a0e0c15280e900a60c446d381c5278902361ad835f011a356203bd3ab002e019483a800100ee03c409a943880ef0e2c9f080650856005c83a8077078a4d641158247169101de0008125000201dc889851f161501de03b851b025103c610f80a880af015c5298a570b16293a02bc057029903a632a85bd2ee90326156943305360322070c2a5045a5eb2032c0650197014414e40c98d321a5c5d184af1cfd019697980050006511c1e28405074201948c68497056650244c180bd0a15019600180c7000a000c83a844f2b5a000420280c900ca0e0460f915701ee3d9c07080cb01e20364b538b6c81c301941c080f7288e0f140059075000203a407040f7a32a18f42da83350bc503a683a8065183e455c1c080c901d203c6b7b832d20fa091a074c003000a101483a844f1ece01941c080c92b5a000406c96a7287103665a68b550e4a2d4a032c0c920ea002ca2383c50742000406c80e920ea0004294812500ca48147c68379263203bc55d4065ab5a41d434f8b9d1a2a291c5b6858d292a06c4c95806481d33e847c98f4d024a087c0a78525150203bc4f840d98016000406c80e1806e0494055875924d64d849c09120815702acaca81da81b3002c1bc80d3240a14a410f8b7481a74eb4066c0470eb50326001800520ea002ca2383c50742113c22395ad03da0004202821304562204a1985110192052407381eb04123d9c11682a505ba239c33097d530220154069923301420332069c055154e033601580cb9f4a3e4c7d08637024a37ea064c00320ea2204288943318f208aca2383c503da1014c7388e70cc2059cbea820b29ae03f421180c90182185c5e740c9800664dc06240b585920b3cae240a99f4244fc03b9134814b44c47ce95b32279028663980a10e4a1c643998cca81430284390872d1a7d02866638713199101b6a89806c813f001446f409b80060014202852b092e11c2048cf811e8205f4048409980065cf46d48d9b2fe6369204bcf6109763d94bf98f6281233d047bf95391ee102362dd836281130aaca614079a4de01e467e871719f101e6388872319f501de01b88e880eb2a94638406d80060aac15b81850c1901ae86281571f190196b5c8a4280c75a8c890406180be295c4fb859314a5017e02f89f50b1e27e202fc5910b36295202bc5890b2a2952026c24714ed012e23789ee809327e423d89f0808f) (q (ReplayFast.packedGroup 6 0x3d9212dc2df326501a63358175003e149400682771ec20dc47be825b070218cc0344277878e552c2488f3c84eb552c0064265821624fa116c2a9054e097a115c279048901ee03d822c844f01ec113404380f608aa000c0430001019e0338000810f0f7c043425b8cd60b4212bc52b04b502062f0808083b704640ed40c98d32032212ac0e1184108ee0708264847314ac216408d856a023200cc01f003108c68e196d4845304641184197832e0512036c2b300d9025604a8280800f001c1ea421d81c2095a10cc119155100ae2ea802a831b03840c6417b898a05ea10bc1191ab1066600b819883e304649a741ef8232186a0efc0e10a11077607082548383038494f41b58232582a0d9c0732c39067e08595d082db0384950415b892e06540709216818f01cc06383c282ab007c10e4109800e000406895670fb61d4c98580b681bb3cfc0a78c1c81b749d426840b1943a28d438d8a30814b14dc2b2405787d25114a3540538c7a56e2028c01f00a2005c7b88f830a9e085c003800126c21d2c3c391f480a35904006404b868a0d0c14c8246808b05d402791f2807305bc286402b8a6e325200fc0070002012c052801700a650e402280850e921f743a58787003e00ac2a18e2d00723d5a025c007014a005c025800100a650e402280850e961e1c01585431ea600e601c9588808b001c022404b800e000409283c502be007c003800100a650e411589eb23ce40aa00fc0070002014ca1c822b005602fc028801f02a60f140af845d033e63acb3c401f80a206cc003800100a650e41158125003e27ac9fc98eb06f9007e211842100560e7c1d1805100ae005c003800100a650e411580a5017e012c34d811b016255140cf81df03ce036cb5980dd22ae572c553801e81bb040c41e806081630acca04405181620144003800100a608aca1c8421024a00ac1cf83a310a2012c08d964b020627b441e804880a3001c05880570002014ca1c822b005603742f78051074e4f8c29c9679022a455c09b80bd080d0376003800100a650e4115802b24025254b3c40b180a600ac1e281890a6a055202bc01700a6029401580bf1b5636b402b8f83078a06240af853501ba11740cf91e3016103760af818900e62704a7a80510065015e003800100a602dc01c93810e961e1ca1c98af0055014e00b802b0a86015c0038001043e04949b087510e86014c2d1869f0e9649942b09179014a3e92029c0070002049402b93610e9e4aec02996d30056158405286370c761bdc6ae8fa480a7001c000812500ae4d843a487dd0056156c2b180a5017e056c00b8053292a63ac06e83c503120ff42c040ddb1d64fe4bb4810f2512035c00080dd310609fc2de944302f204247bf40ddac7a592cc4091e101b9014e003815b02da07c4a19805325da000402b8017024a00ac2b0855b014a02fc0da851508424fcc1d381c10c623e3c0f78fa2836b00ac0b681f123ca001c4408001024a015c9b087510e86087c029854303ba167c2d193f30ae211ec0da9645074e108c51d41dd805605b40f881dd23ca015c00b856100a6029431386310c6e06447d183c5073e002c11486fe83e3015c0038001024a087c4f2416d800e000402b821f002e04949b087510f4a00ac2b080a526ba5b144f5842313ee18dc7d2415b800e0004092805726c21d443d2821f014a056c00b96c51e99056e00b80070002049402b93610ea21e9410f80a502b65b147c9415b82b6001c000812500ae4d843a592650056150c46c802b0ac2029405f86f71b5e36c411c415b800e0004092805726c21d3c95d87510f4a1d2c3e2821f0056158405283712c0a58445ab916f04ee145436486270322005c1cf8f8f299a3e5a02bc01700ae00ac2b0855b000e000405285431b563e746d68f8d02b63da49448f470ab23e820adc52502b61b5cb6982190ef9015e0038001014a02fc00b94971b5636b47c182391ed20dc40b680571f2905b60928e2d0a3e24a43f18f4725765f4c86040a5800e000401580bf006e05b410f94390ac6156c2b08125014a525c9af844b00a23924725911d04724dec05390bb021e1d743ad837102ae169441592bb04ea06e2052c0a5005605b400380012872158410f80370146150c72c91311cba029c25987590eb644cc93592bb2702443411d83fd225248149839050814b00ac0b68007000250e42b0855b0ac6087c02880370a860564aca96812aee0fb43ae826d02ee20ac14783c50312061c8158145086e558c8de92a303e20292147d1792239029625580a3014a54dc868428ba4b602da03bc03700ed05b600380012d964a9203bc07731550016002816c850b00146494003860a000a140c48d000509fe00286c284f30c0400142718852000a132c00504c9059e0b380028337066c00140dd81ba000a0f1c1e3000509863cf800283a300140e841b3800a06cc001425d87e2000a12dc0050881095e002846284ab00142304253800a1572127d8b70005092e0028f66838f00140e34165800a0592122c0050bd10906b9e800284770014a794239800a1b5211acded000508c600293cc845f0014aaf4229800a50f2110c00505450876718800284235e0c001420fa406000a106caad00050826a2d80028407240400141f1800a2a620f7c005089107b6002850483d724dc00141e98462000a00ec0050039) (ReplayFast.packedGroup 6 0x5cb415680d501f740b454a40ad83fa02b425d40f980860032079ce41076636e2078ca7501822a8a077d7d5048503a6975816681cf038c59484dd1655038e27284e119a1038600080bf0dca17442ed8d93032502c67ca96951f2d0186197819480bf00c4013400181c2000424b82a501160acc058800d3266064400b801f024a022c32582b1054a197c159807b0d4a0534461813500be38d410f806132c203a202fc05f009e50e202fc2b1054a01ec092808b01d227dc98483b700be1d2cc168daa81c3007c0588017001a012615282b33266022c32c864b055e197c38586a507062a1c0248db72a2a583a058c00d003e0004157852b0cb21c2c024803b054a0accc9983830c961a948388125016210ac9eb8e530842057a058c4210161012615282b332660abc1c1864b0d4a022c71e812506f2289c51087171445000600f9921001a012400082a5056664cc0928a2880030124152800d056664cc00b80010292007cc90842101c6049451c4049854a00341599933003e648432582b105060a24081804f044e038435294390091038600f8017001a038415282b1056664cc14499210506040c00a82af0cbe02fc210815f031241c444a84ef018a059c309825e81c30a941599933051264841418103009e038421e8d992d0238ba071c0e3249e149471940e38a4a368a070cda307a63822000c01f32420a94159828305120404082993300010236046835d0421037631c931081af12440a78274819709fc0cd40a9822e0b9cc99409d813a0bfc4ee81a71459027609182ff035e068c59540998be63e4a04bc90f012e0274650409784d209ac5b7409584160b9403d409196f21cb45d8406d8846108454340298052025400f805b86f23df2014c05b00520034092801f012a3ddc10f93610ea21d3c3d292bb036e05dc0a28069849a09ba02dc09700520034092801f013201a41c3803b087a0424ab387fb009e1f443eb87db0d264aec3a981b7037240cc486930902ee04340a4805500b602447c08d9d1b3e086c06b93af0916060422a84e302d65da43da87bb0cc616ca034c029001a049400f8f7500d23dc406e8b0b086e01b204bc01f1ee60256006803b0052049404b8f8b1f1a4f5c9b08f7f0e9e01cc95d80951e8605f4c078f92812b00347c693610e9e4aec3a587d30f0e07cc7c780bf012a3d941b881b7037205dc0a480c5187e4eba04ac00d1f1a087c01d8095073a47d421b97731ea902560b1854302fe3a14ba880951fb1025e006803b0052049421e83c70212559c3fd804f0fae1f6c22991a90ea657e481993611e8e01546d580cb1ed23e5406b816b018e058c245813d0b02201c1928f9d0d9e02a2034c029001a049400f8f731eea01a421b8f77043e4d84a85874f02fa4aec79f96d31ec2058cbb980431502108453e406d9eea3dcc7b88e2d2aa21f8c7a892bb2ee65b4c04b4069803e3dd47b9800d024a4f944028033a4d64d847bb40298a4a147c7c54027801a00640bc80190052007c251810b02da002c07091c700da078c1018425084247841c08027054e4ad432492270d4a12bc7c981fd078e3df2014c0190216471cb674019801a007c014866b0032049401980e300d209dc7bd8f611e7e2d5c3be92b7248e0d4c10c40e3824a3d0c7b28b570efe49ac9858f8c806700a429285291f25006601481750cd6006401940a580fe096a019c3810b562aba014c019092e00342958261038200a4092803301de5f940529275049227fa052cd9712360dc450c4033801a0494130852b00320384a66812f01c602942ec8032814b006400681250a560292071c2fd22b65b3a052c0e104920594019c9ff17c22f74078993308f60b9c5f44029801a04949ab826100520294b6080e301e601cc01981870a7e08e2052c2612fca00641c0852b143627340d68a1880534d5c295888501c2056c0e5401984f2125c29581c1003200a415582b3056e0aec0f58255027e544a00cc279092e14ac0e08261003e0e0409581df0d7a006405294cd2eb619f407d80e701f211140e482e9273e09245eb8d970dee1984bc080bd02d63d3a0e4d2751b2e0bac6c840a5892e14ac0ef815b199d006613c8019001a14ac052815b84c2125c29581df0d7a0a3a052c249024a0eb2014c01904f2125c2958261003e00341c082e90052056c0e494cd2eb62414925807301f2113409a802b04922f5c09280a50dee4e2c50541c984f200641c082e90392133c1154245941228040d689c88457125c29581c104c20914115927505060c1c6cb41c98a560984b3285d91599056e916974b299900a600c82790a5600341c0815b049204940148a031402030421189fb04d628320adc2a504f2125c29581c104c2007c0069275005609744618006803309e4295800d05020874078993323d60aa415382d90032492cb2594cd0c92072405e96cf02b6098a0e4c52b01e2492c9ab80eb299a592c130849701c2094c26481e70bb207d200cc4970a56098409580bd000a14fc0e48019051f0654454401984c214ac24b80050a7e006c00c40f181e2045c095428796a611ec5a5428184f20034295849718fa64cc8f582a905b214ac24b8073000a0a1c01582610a7e006c0e4801980324da2015c4970a560704130801f24ea0974a6690c700561764c6d4279801a09e400f866b04ee4e7a13ccf4305d6)))) (q (q (ReplayFast.packedGroup 6 0x57740218b508037005c00f800d00363cfc952875924d64c2c81d401b802e007c006814b1eea05f428f805b024a005c00f81b700661dfa00cc019003600342d5804900c6015c052837b020e00aa031c00d0092015c052807f32da00aa02bcbf5034206ac57d8057140101262108bc48037003400c812513922a54052805708422a4c53181a7152d006605f8165002e000400f82ad05520a9c00d84972eb600649ab812f086e076c12f924931b22a445468251231d006e1c0801a805700ac4ec81a1141100ae0ce81ab1605006e00d82a705520ab4155800d0056535c14a82970092087c53b89e5035234b2024c01b0112005c0ea842101f500b62128421012d00ae00d8089054e0aa415680bf000203f408080c5089a111412f92eb021e12fc0ea401b81120a9c15580bf02ca000c00b801f001a048c8f592d105b20c1c37b84bb0036087c0f980b915cd006e2d5902d25c5000e001863d0116006c212802b092e026c11d81c124960972015c003084a006c015869b133a48d412e402b800600ac355863d017e08bc212800d0036007c4618049005a28ac02bc11332650126355842b145664cc60f91fa805b109407381bb09c22cc2015c0030c7a006c1548585055611ac15382ad017e08bc212801f001a230c045822d005647048c091eb01aa224c04480c51c0a008c07180e1014210aa015c0030c7a003400f801b118602fc155846b045a0ab4212808b01aa02240628021002a24e4515401b8006108c001808b0056057c0c480030036054c31e802d028a1ab4b3e825c805b574ca89944880371094001c02d0036024c0018001003e02fc3758db91efa0124006812501b63e84042874b0f0e027c62c8f5e80931084016801b0126000c006852b003e3df401d8c5502be114c092842b0dd60194042874f0ffa56f421b88f71e9a05c42b5817d09ae010c3568aee8007006c3758529000620f4031804900ea1ba4c74404980c6000c29580490842015a031d1cd0007006c0068529024a1bac0018c1f04b6031c2108a49148a1c8c523400380361bac55384af0a560124001402d80c602fc00d86eb005a586c0638049045e015c257404980361bac6298048818f586c60f80c7019206540e3849908ce057a064c0c7324a586c05f801b0dd608bc03c40c7ac36006c37585e30bd60e2c1f4994d2dee075c03c402d803664ec03180bf084200b4117801b312e007c375814d010e12bc4b195ad1aad021e60f8c9932da0312016c001003e006c37585b5032a014c1c58c53036a430caac82db154e15e4b7b937b0d0e00b2031c00d00c6000400f801b0dd6021c10f80c71c8244240ca82090716556482085432102052c0928076818f006c375946d2b16150c8b0838b214d021e03191490002006c37585b5032a0e2c0da95590a8650e414540638b5e094400d80c7010e018cc9d842a818f000400f80bf0036549421b80d524923902043c001003e02fc00d8e032082027cb63902280c7003401b85af28a9006e00d8001010e006c0638063019256b4352867b1aad036e10f80650766440a064c063003e005c00d8381154e03cc00080f10002036c0b34063818e0e0400b801b0d560124210842b0d5616ac1c08001017e00340769933056e0aec088811703da01ec0af80ff00c6013c06440ed81de0032031c18917f6018c7d040c78702005c00080bf00360ab415482a703da031c210800d01fe55648f0819504be03b4172809681db0a9c15482ad05560e04257809729ae0b8c07640ff801a0e04a488963095e07f4021943922e5031e15680170002006c0c8800d018e03c61948e18818f0aa4155801f032a059c2688a132822031c46140ef824a2872076c5ab070207f40928a17144902b608a91ea810f14ac1308497299a070493a40578d5647241168096809302fc09984af06d60da40018703028a16d40ca80870715006e02b86e5017e007c003838100365c8c036814d037a031447c81852a05006e00d83e932b201242f0801b092e10ac26384c5093a0fa402b800d0702001c00b8001003e1b94461815326f603bc2bd83b70af21c1c056804300f60a9c1719146815b03c40c1902c8093006c263849d0932125c1f481fd00ae00341c080070002007c05f86df0bca6564024814d118603140cd815301120c1c2d0975680370e0405f816703ce176400d805702ce0654003800d0002007c372809b038251ac22e88c280af14ac26080bf02ce079c1c085d900375c8c00d40498036175402484c102cd012637281bd0036175454386e5037a10ac0b380c10932131460d914f1599006e8ca80ad00361334267800d009208b408581f501da2b32024c0ad002e207c00d84cd099e0c4400680670bca1b940628049000e230c0a98057023e03fc9fe819681ff0a9cc998acc803702b4033881f232a1b7c006801b0206527c062401b845a544cc99810b272648fc00d81c304be03fcc4982b903ed042e103807a80cf01c403395c926460b5c03d4103a32a179440f80170dca0314081800d28860894509807b174640b45514103855a09f404440ad903e465411780f9015a2a1c006823f2872040c2678286820707f440f95a30bca134c081830705065cb41569274820708dc8f440ada32a207c07c95a30dbe133400080170842581c0568103060e47a417d94312a3e048401080c48207) (q (ReplayFast.packedGroup 6 0x1c9461a81ab05ed020e060848118de09a469c405786ba030c211805701061c4c3928cfa810733e438c8cfc80cb03040328ce318d2108c1348d2080cb03040328c6704d2020a032c70f0e4601940dd8ab880cb1c8c346922905aa0b7c02782c306ba030c060838106060e340e98c7f18ca09ec1008c29063e32440f683512e62141c3d4886f1a15013e0278a49148e1c3c3918a09149611b4522404f86ba030c0278a5b0e5e1c6452c8a5f00af0e340e9404f8e521c4c3928a5714ba11b4507404b802e0d7400e804b071a48a416f82d50186007c0b380510b7616d406c96f7048e04048eb907c805b0b84914401d92c6026c027802d003a015c048931108b2019409f826718ca1cb46364091800600741f48091031614b2048c02d0716013c00e8057013617b400b80bf00ca20f40488cc317ee31dc65e8247049219c40e682c72ca20c0c02a828d0c2e1ea41a68cbe81230e2c2f68017017e02443968c291a2631fc12381cd058a59443d480551036185c2ba8d168123000c1c58c372696091c1818d310df2320cb28857700aa185c69a406581222e6a02bc017017e109431e860f0c0e059c41e8055017a015c03299232ca2091c2b6406585ce0de45ba8aed034a27a202bc0bd001a20f4211842528725944c9182e701390156107838d01890076027809b003a013c2128056803b0074210805519ea1c5467b404f805a0034170804f2452063c010801505c2307c032409b805a189c04d809f8b6a656204dc0030c7618e400b801f21fe3e74b949130811755e4006407f8006443c87883391f1d01d60108015020900b601682a70d550196ba5825b2565018e0068017003e18ec31980b722023e7ca17911e805b02fc0278051005a016e02d86270e3a01d202dc01d00af108c00dc057194a006c653405780ae338c3908cfc80af1c54265405588424c3c6528711194d00b602786ab045a00b2028c1ed03ba1c22027c2e10705012e56c8ba08093000c321864d0dd9011e80e8d3a80830ab414d401d803a01d439687211a7900ae5d98b9b0e42564200ec075198a1c4c661401b8e263272007c337070100166008c0d0e321c843898c0917de5cac6054003800600ac1c0801b002e00147ce80271f4203747ca85291b06108c26f4005801a00ac00d8125002e003c1c085ab000a052400195db2912590492787590eb6150c05b804f24d64aec98490330372084c02a847b26d204c4072801c80370034007800502925a5c006800f000a0524001812526c2005c0f9874f008e3e92007c00502e20034092801b003e000c02080171ec20dc40078f768083007c00b8f78805705c4002401b800a0034952875b25761d649358149003e595c98591028033052cc279828800b0064006812503d2510c00d982306560c8c12293fd218202f405f8041093a00040068051000a14fc110401ba18203d406081e9002e00340928003084a108400d825b0cea025a00dd751048e280a00cc017001a000c00c8247049200ac024803b0096005c006864f0482006c9eb8da88097012400b802b001a0494001804b043e4d840f987510f4a5b147d2404b801a005c01580490076049400180190492091c7ce85a900961f643ed879b0ea640cc0428009042608cc134938d0a86015c59e404b801a00ec027829907320e6c21b85432f0e60fc0568b3c8093005c015800d0067049400f8f77043e4d843a887a52d8a3df2015c00d254a000c00b8019048e0924019800d006e1d64935802b27020552015c0170006006412382490532003401b875924d601240258d01019e03f43aa91670066007c015805b0426087c9208537207609840a594c121ed016e3ac926b26120032015c0bf0196000c00b80190492091c6198299000200aa025c01700060064123804f001a012c028805703b202b202bc01700060064123804f049230cc14c8001017e07e4b2881c5019600ae00d89a504420d0c015808680a30afc15699328097048c00b80030032091c00681e125ce04da024c003002e006412382490066003401b804f0532007c05f9787307e0414091811500424d8412d80cb00961b24aee91dd21fd00ce02782992492589c21b87592f0e60fc08287d5015a1bbc2a192408057000422684bf01d1006e00084970a5607041934019803e006400d8033005600349d6875b25761d64935930b0092595c8814049801a4eb43ac926b006e015ca1c93088057000c00b800d00922a542108a970a3e00ac0584049802e007c0018f791eee18dc1e88a9a8067006c00c8017003e014402d8a9508422a5c294851f1efa005c024800d0066466c7af405b8036005c0288a9508422a5c2948f8880a3003400d8019003e00dc9d687590eb649ac95d81252702595c02890eb001a00dc02b908a809300040018db11f2e125c295877504ae08740ed4033801a049401d94371219006e0068049003600ec00c8017003e00cc02b8125286e4d844868f8280af2624b1340498036006400b801f005600cc05f80730196054c00c8001053230cc027833f068e5b84ae181b3010d00ce0068003070a50e40218b4f0462052c1e7402b82a6000405f800d000609842958775044210dc29b853f03ca4924a1c83cf00862d3a00dc0190006000400f80bf001a006c13084970a561dd40e082210a6e14fc29d85bb03ca095c0c484232872) (ReplayFast.packedGroup 6 0x454406287f702ee007404140219fb2001a00ac01b000e02fc0f3800d00963f62007c00d000202fc00d8697244a098c01f804b26462ee40f3400b8006001c11e801b25ba18f40ca85b5232a0004b068bb904462edc296820d2c7d001e00d8023001a002c003800f0c7a0054010833d008650e45458a850e3e29ea010c0070046003c31e85b503de006c00f8259232900560118007001e18f42da81ef0036007c12c80f6801f006c0058017001a010ca1c8021001e0cf41bc8a7a801f006c00b800b001a010ca1c80210ad9001e0058017001a006c0038247008650e4026800f00a1001e01180150c1e006cb8a819509e2001c060808a80430cdc02640158006006c35a80010046003408c802b0276015c3768ae10d0a018c0168129008601540108015020a0cf4028402d8006006c015813b0002015c57086b50dda1a1403188ab0016008c08c802d00d20cf403783790aa501be07582cd01be06c2034c01b0e6a04048b882cd00e20312031c01b066e0d7c8c08100805b2a8c19e806900f24b5a015c00b0002007c011800d0232006c31e81950b6a462c02a8021002a01bc038802b04b20bd2015c02b02f66372015c6970582089c1af8aa28017007c011801b005a06540bd802b004600b4005801b0bc21b9c2da832b06762374000805b00c612dc0f880c10006052400b801b11a6040416686a700da581c9024063832a052408c801b00aa5c5430b8819307e646a02dc14900e900b60058017048d00ae0058017004618f4123400b804600ac005805b00c601fc04f8003005a008a03fc0030232006c31e824a80c7000c08c801b00da011c12584250d95016e001800b002e007c011801b0d6a1bb4031805a80f309b4568406996a22d0c1358b4680c7000c31e800d131a010c034400b80560524011801b0c8a1a0c3428679067e018c03c800b137901e60368005808e10940024047808e2ff461e87311871018e0a4811900ea066a015c1490046006c198802b00c61a0c08082df00ea014a015c003002e00ac011800d0c7a16d410b838305ba01a6a1c931d2409018e001802d8232092c00d402b8082006c19181490002007c011819f00b6015c0158679005a050a015c0030036008c00f83230292067c02d81190056092a02dd19504b205a2015c003003e006ca2b83230292067c49e812d0aaa0104198800106061a0c02d815105860b7c0158c3d183211fc508402b80c600ac5028bdd016a304a031c9fd17a211fc5ea405b80360c8ccb4402b8cee1ea43de95c513fe11fc5f44023801a50e4011801b01f20de45b783351691008e07c80230006108c210801f287200ac31d8633016e44cc0689100805700ac00d4053817e014a02bc0030fbe006a029d22903fe0312011c00301f2006c91286b504c61a440a09459056a01cc01080150046014c32386ed0b6e059c0c5805706ea500403185853236176ca644057803e0cec19e817b0209014e34b801b244a098c15780170d6a014c12386e70bb206fc330405380361a4407c805186f250e45a3401d8c66556a00dc01d00360b741c1804b0019013e034811c807f08bc0a08050803700741bc801b2392013a00dc03f001a000405f801d084a108c00d8c9d194a1a5c3928ca305ca042c31f804b039e0e34094403f801a02fc00e803f084a108c31e801b0096014201fc00d007e007402791e50bd608f4021404f954e10849878ca50e46328a01fc04f000600fc00b866b02ea00741bc8abb15861c948e48ac0809f0de40018421007e005c3358160807f000c01f852d009d00fe001804f003a007c0068017084209940058365007e014c1728095217a02a441e86a50312192408d92b5049e0aec0228226809f000c027801703c5013e02d801d017e00340f6804b856a0a9c03d401d801a012c00e804f00ae01e45da87330e622e7c2128bb080f31c9c395872d02722eba02bc01d16f62df4391872516f210945ba404f80960074029804f154e02fc00b842300ae08bc0288369020e05040a2802100060adc1539933287228ac925818d1479015e553842300a6049c1bc88e0809f000c027852d0842109427b818b04e2025a029c48f0141012e029804b00fe01e4210997b093e0fa42868057183e658495a81ef013501e603f8057003a01e203fc05700a6012c00e809100060d7c8c08017017e00342aa8051032201fc27b800b07ca481404781252dee2742048c04b00a602fc1af8051011701fc00f88c3001901fe03982290289015e025800d084610940298c1f0aaa007402b8425017e00741af996308da0774a7c8051023a4c84a1c80d880a70074029870d0122012c029870d001a007464c814500fe018ca1c80ae80ff012c05f8053070201fc64c80c5004608f486c4053800601fc00f804b07020654029838b2dee0c7c11e88d3274501fe00180170052000c045804b06da003400b801f014a43c4b13875d0f4a01fc8878145049a44c431d827280ff0ebc03f40a5800600dc952875d0eb21e94935953b049a05140529381221502961b6802f006e4a943ae87a52a7609349eb8003028a4432045c08b013b000c00b8028813732640a24091884a108c02bc5291cf5012e025842500ad020e0018f9f226601960ac843280af012c027801d084201e2027c0c309fe0a12025d22905be0074025804f00ca015c1b680830e52))) (q (ReplayFast.packedGroup 5 0xc00080370155002e00180010049001e0018f7303e63e3a000c3790006001c051801b00021bcc05f800d070204bc90480150016003c3ae87c9003212ec0ae83d705d2019400881770912059c77689748033002c007875b2352001c00d86c93031002e00a8001001a001c00584bb02ae0334b47400b8006000400d80bf0de604bc9fd92092436001c00680370016028c36490c500d6148400c968f20a21d743ad87c90ffe4aec18c873924aa06e4174913302ee048c4699195008a090a00ac00309b600340038001028e034a007c007254a0032005c003003600043799453017e003410f8381025e18ec90d86f10cf20de4005842300da32f45bc908722a248bc491819500e60152005c001001a18ec1c0821f16de32840018001003602fc379812f001a010c3788679070218f42ef8425001e2f4a003c001002e0016013809c8003003400280d3000a006c000833d002a001c31c837926662afa003c003000a006c0058001067a005c00a8f8f06f2149c55b842115750016001801b001600143768683002e001c00e80211f1e053cbb98f48804318e4001800b000e000400d80050dda1a04341833d0d922cf4109817301750076001801b001600143768683000e0034364803711ae000cbb99872800b02fc097801a8003000c005801b00021a1400e4001800e0084ae4801b000200140119224800b000c016800b017e005400d812f06b20012000c0030016000405f8007004207d400a801b009200ac09780b306b2011c21281e526de070c1718039022e47aa015c0030016003400080070042015c00d813b15c207d4015807b05c64dba016c003001a000405f8007004207d410995c9002a006c0058049025e02cc1ac806d007e083cadb802b26de048c171808502de1d443d28379009d00ae0fa820503c9008e10795b68043000c005801b0d02007637686b70d72059a00ac0030016015c00d80490276001c1988335017e000400a81d12b9207d40fd80c4802b000c00080bf00360cd4198800b00ae012409d800724520b740e881f48017000c00588d10082006c1988337000e08f4370972b002a176c2d0801d02320654030808d085e10c429691810dfd0076001801b0bb61754b9588d100821a4405f8167037e0204217852d0a52021c02d8ade802b006c0058331000e08f414895c900a5002e0058007047a006c05f8001002a00742ed80210d2a479441e922d01022ee4990822d01120312010c01b0bb6003c023401d800e08f4005800f00361b9c51f801507d21794212842317a50056003823d0016003c00680bf00361b9c04981e702ce019c51f85d10b6e01b400a802125e2) (q (ReplayFast.packedGroup 4 0x10dc2a180852682084c0048003005a09a4008400382922cf400140158002002c05b4013802e0004014800b004d00160028017318e00a2002c00500ba005c00e98c325490016000800b003601744d08001802a004c00b80010066559c3ed875326124c2c1098005021206647ec4007803e001a005c00b005d000e001806a805b002c11a402b80164e0a014c003003e3dca013c003003e43ba012c01f1e7d008e001910c8043007c7bb401d80063e32000c0010006005c7c9401b803e000c00b8f728027000c00f8015006e631c00c8013003643ba009c0030016004c01b80a3024a0f4cba1874b0efa1e8481993092616002410994391cb64434053924928da1d7421f84390a861e6c3f58fd9046601ac134823480375c840534019801655da00ac0030002005400c972922710066001801f00160054abb90f0802b005c0078003003e005c7bc8f8f00be035c7a4401180065484898400b8006000400f8017001600447be81091f2500460018001003e002c1b7837106ee004487a8e3f1c7642040ac95b1007a1d743ac878b24d60034092821500fa01dc0048058802300040019729212a0f4c006400b8002000c2d58017003e002c0189773085610dc00795b3249243d2007c0030051002e0068017003e002c10f8035000600043ab87d30132) (ReplayFast.packedGroup 2 0x680010efa1d5c952877f24d61f4c00b80032ace4c2c0104001800a005c001802b029e0002002c01900050006000800f024a017c7a381f30049000e00b80010b82000c00e8125000d000e00280010016008c00980010e82005400b803b0b82002c952875d0eb21d6c9249377024a1e943cd926b2576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41311 : (runProg 6 (evenMask 217) (s41311,get4 s41311 0) p41311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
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
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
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
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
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
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R Z7162 u128 128),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),(R Z4955 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z5466 u22 22) u36 36),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2830,Z6288,Z2830,Z2830⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z4096,(R Z7530 u128 128),(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5081,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2242 44),Z5636,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2977 121),Z6702,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4360 u22 22),(R Z7764 u116 116),(R u74 Z508 74)⟩,⟨(R Z1499 u85 85),(R Z5214 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2420,Z5793,Z2420,Z2420⟩,⟨Z3251,Z6853,Z3251,Z3251⟩⟩,⟨⟨(R u16 Z734 16),Z4630,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5375 u36 36),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2642 u116 116),Z6020,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3472,Z7004,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,Z7318,(R u65 Z25 65)⟩,⟨Z1013,Z5008,Z1013,Z1013⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z5485 u22 22),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2856,Z6513,Z2856,Z2856⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4162,(R Z7562 u116 116),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1355,Z5109,Z1355,Z1355⟩,⟨(R u101 Z2316 101),(R Z5713 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3074,(R Z6730 u128 128),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z558 91),Z4456,(R (R Z7793 u116 116) u128 128),(R u91 Z558 91)⟩,⟨Z1529,Z5251,Z1529,Z1529⟩,⟨(R u16 Z2445 16),Z5848,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3274,(R Z6882 u128 128),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z781 16),Z4682,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1753,Z5402,Z1753,Z1753⟩,⟨(R Z2672 u36 36),Z6068,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3546,(R (R Z7033 u116 116) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R Z7361 u128 128),(R u1 Z45 1)⟩,⟨Z1141,Z5033,Z1141,Z1141⟩,⟨(R Z2142 u10 10),Z5510,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u57 Z2929 57),(R Z6568 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u72 Z334 72),Z4238,(R Z7704 u128 128),(R u72 Z334 72)⟩,⟨(R u91 Z1393 91),Z5145,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2358,Z5747,Z2358,Z2358⟩,⟨(R u121 Z3144 121),Z6773,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z666,Z4532,Z7846,Z666⟩,⟨Z1548,Z5312,Z1548,Z1548⟩,⟨Z2537,Z5910,Z2537,Z2537⟩,⟨Z3322,Z6923,Z3322,Z3322⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4730,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1814,(R Z5422 u22 22),Z1814,Z1814⟩,⟨Z2753,Z6114,Z2753,Z2753⟩,⟨Z3593,Z7086,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R Z7392 u116 116),(R u1 Z101 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5057,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2211,Z5552,Z2211,Z2211⟩,⟨(R u121 Z2945 121),Z6664,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4308,Z7735,(R u74 Z488 74)⟩,⟨(R u91 Z1427 91),Z5180,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,(R Z5771 u36 36),Z2392,Z2392⟩,⟨Z3193,Z6830,Z3193,Z3193⟩⟩,⟨⟨(R u74 Z702 74),(R Z4568 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1590 91),Z5335,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2586,Z5992,Z2586,Z2586⟩,⟨Z3382,Z6982,Z3382,Z3382⟩⟩,⟨⟨Z916,Z4930,Z916,Z916⟩,⟨(R u101 Z1896 101),(R Z5447 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,(R Z6156 u116 116),Z2797,Z2797⟩,⟨Z3645,Z7131,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3747,(R Z7166 u128 128),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),(R Z4959 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1996 101),(R (R Z5470 u22 22) u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2837,Z6378,Z2837,Z2837⟩⟩,⟨⟨(R u72 Z172 72),Z4110,Z7536,(R u72 Z172 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5086,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,Z5659,Z2276,Z2276⟩,⟨(R u121 Z2981 121),(R Z6712 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4380,(R Z7768 u128 128),(R u27 Z518 27)⟩,⟨Z1504,(R Z5219 u22 22),Z1504,Z1504⟩,⟨Z2429,Z5818,Z2429,Z2429⟩,⟨(R Z3259 u128 128),(R Z6870 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z764,Z4650,Z764,Z764⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5379 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2648,Z6029,Z2648,Z2648⟩,⟨Z3491,(R Z7008 u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3814,Z7347,(R u65 Z29 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z5012 u36 36),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u57 Z2067 57),(R Z5490 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2860,Z6525,Z2860,Z2860⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4180,Z7688,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1380 91),(R Z5117 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2325,Z5718,Z2325,Z2325⟩,⟨(R (R Z3102 u108 108) u116 116),Z6738,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z605 74),Z4486,(R Z7833 u116 116),(R u74 Z605 74)⟩,⟨Z1534,(R Z5269 u36 36),Z1534,Z1534⟩,⟨(R u44 (R u16 Z2454 16) 44),Z5852,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3278,Z6890,Z3278,Z3278⟩⟩,⟨⟨(R u16 Z789 16),Z4690,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1761 u102 102),Z5407,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6084,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3563,Z7054,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3858,Z7367,(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5040,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2160,(R Z5532 u36 36),Z2160,Z2160⟩,⟨(R u121 Z2933 121),(R Z6586 u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4246,Z7721,(R u104 (R u72 Z386 72) 104)⟩,⟨(R u27 Z1397 27),(R Z5152 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,Z5751,Z2367,Z2367⟩,⟨Z3158,Z6777,Z3158,Z3158⟩⟩,⟨⟨Z671,Z4544,(R (R Z7851 u116 116) u128 128),Z671⟩,⟨Z1552,(R (R Z5317 u22 22) u36 36),Z1552,Z1552⟩,⟨Z2552,Z5956,Z2552,Z2552⟩,⟨Z3351,Z6929,Z3351,Z3351⟩⟩,⟨⟨(R Z878 u85 85),(R Z4906 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u104 Z1851 104),(R Z5427 u22 22),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6128,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3603,Z7092,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3891,(R Z7396 u128 128),(R u65 Z116 65)⟩,⟨(R u24 Z1208 24),Z5062,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2220 u108 108),Z5570,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2949 57),(R Z6670 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4326 u22 22),Z7739,(R u74 Z495 74)⟩,⟨Z1447,Z5194,Z1447,Z1447⟩,⟨Z2404,(R Z5775 u36 36),Z2404,Z2404⟩,⟨Z3203,Z6836,Z3203,Z3203⟩⟩,⟨⟨Z706,(R Z4576 u36 36),Z706,Z706⟩,⟨(R u91 Z1597 91),Z5348,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2590 u116 116),Z6006,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3388,(R Z6988 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z922,Z4941,Z922,Z922⟩,⟨(R u101 Z1901 101),(R Z5451 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2804 u102 102),Z6164,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3661,Z7135,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,Z7170,(R u1 Z17 1)⟩,⟨(R u91 Z982 91),(R Z4965 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z2000 101),(R Z5474 u22 22),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2843,(R Z6386 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z180 72),Z4126,Z7554,(R u72 Z180 72)⟩,⟨Z1344,(R Z5090 u22 22),Z1344,Z1344⟩,⟨(R u37 Z2285 37),Z5689,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6720,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4408,Z7785,(R u91 Z541 91)⟩,⟨Z1512,Z5224,Z1512,Z1512⟩,⟨Z2433,Z5828,Z2433,Z2433⟩,⟨Z3266,(R Z6874 u116 116),Z3266,Z3266⟩⟩,⟨⟨Z770,Z4660,Z770,Z770⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5388,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2654,Z6038,Z2654,Z2654⟩,⟨Z3509,Z7025,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3820,Z7351,(R u65 Z33 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5018 u36 36),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u121 Z2102 121),(R Z5496 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u24 Z2866 24),Z6536,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z300,Z4198,Z7694,Z300⟩,⟨(R u91 Z1384 91),(R Z5128 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,Z5731,Z2345,Z2345⟩,⟨(R u57 Z3112 57),(R Z6744 u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z634,Z4506,(R Z7837 u116 116),Z634⟩,⟨Z1539,(R Z5276 u36 36),Z1539,Z1539⟩,⟨(R u57 Z2490 57),Z5858,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3282,Z6896,Z3282,Z3282⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4712,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1786 u36 36),Z5413,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6092,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3570,Z7062,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3866,(R Z7384 u116 116),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5044,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R Z2164 u108 108),Z5538,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2937 121),Z6596,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4272,Z7725,(R u1 Z417 1)⟩,⟨(R u27 Z1403 27),(R Z5156 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2376 u102 102),(R Z5761 u36 36),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3173,Z6797,Z3173,Z3173⟩⟩,⟨⟨Z679,Z4552,Z679,Z679⟩,⟨(R u27 Z1564 27),(R Z5323 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2558,Z5966,Z2558,Z2558⟩,⟨Z3357,Z6949,Z3357,Z3357⟩⟩,⟨⟨(R Z905 u22 22),(R Z4911 u36 36),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u37 Z1879 37),(R Z5434 u22 22),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2781,Z6136,Z2781,Z2781⟩,⟨Z3632,Z7119,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4078,(R Z7518 u116 116),(R u65 Z126 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),Z5067,(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R u44 Z2226 44),(R Z5588 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2953 57),Z6682,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4334 u22 22),Z7756,(R u74 Z499 74)⟩,⟨Z1470,Z5201,Z1470,Z1470⟩,⟨Z2411,(R Z5780 u36 36),Z2411,Z2411⟩,⟨(R Z3207 u128 128),Z6843,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4588 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5364,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2594,Z6010,Z2594,Z2594⟩,⟨Z3443,Z6992,Z3443,Z3443⟩⟩,⟨⟨Z929,Z4945,Z929,Z929⟩,⟨Z1958,(R Z5455 u22 22),Z1958,Z1958⟩,⟨Z2808,Z6249,Z2808,Z2808⟩,⟨Z3668,(R Z7141 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z7314,(R u65 Z21 65)⟩,⟨Z1005,Z4991,Z1005,Z1005⟩,⟨(R u104 Z2045 104),(R Z5480 u22 22),(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨Z2852,Z6393,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z186 72),Z4148,Z7558,(R u72 Z186 72)⟩,⟨(R u74 Z1350 74),(R Z5096 u22 22),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u101 Z2307 101),Z5707,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6726,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4428,Z7789,(R u91 Z550 91)⟩,⟨(R Z1524 u22 22),Z5231,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2438,Z5844,Z2438,Z2438⟩,⟨Z3270,(R Z6878 u116 116),Z3270,Z3270⟩⟩,⟨⟨(R Z774 u80 80),Z4668,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5398,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2662,Z6062,Z2662,Z2662⟩,⟨Z3522,Z7029,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,Z7357,(R u1 Z38 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5022,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2119 44),(R Z5505 u22 22),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u24 Z2874 24),Z6564,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4214 u36 36),Z7700,(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1389 91),Z5140,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2353 u38 38),Z5736,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3137 121),Z6765,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4524,(R Z7841 u128 128),(R Z643 u5 5)⟩,⟨Z1543,Z5296,Z1543,Z1543⟩,⟨(R u121 Z2523 121),Z5869,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3288,(R Z6900 u128 128),Z3288,Z3288⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4722,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1801,Z5417,Z1801,Z1801⟩,⟨(R u101 Z2734 101),(R Z6100 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3577,Z7066,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R Z7388 u116 116),(R u1 Z90 1)⟩,⟨(R u21 Z1164 21),Z5052,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2179 44),(R Z5546 u36 36),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2941 121),(R Z6658 u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4290,(R (R Z7729 u116 116) u128 128),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1423 91),Z5175,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2381 u102 102),(R Z5767 u36 36),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3180,Z6803,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z686 16),(R Z4560 u36 36),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1580 91),Z5329,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,Z5974,Z2574,Z2574⟩,⟨Z3375,(R Z6955 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z910,(R Z4922 u22 22),Z910,Z910⟩,⟨(R u37 Z1885 37),(R Z5443 u22 22),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2788,Z6150,Z2788,Z2788⟩,⟨Z3639,Z7125,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z4086,Z7525,Z139⟩,⟨Z1254,Z5074,Z1254,Z1254⟩,⟨(R u44 Z2233 44),Z5606,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2973 121),(R Z6690 u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z503 74),(R Z4348 u22 22),Z7760,(R u74 Z503 74)⟩,⟨(R Z1494 u85 85),(R Z5208 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2415,(R Z5786 u36 36),Z2415,Z2415⟩,⟨Z3211,(R Z6847 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z725 16),Z4608,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5369,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2632,(R Z6015 u116 116),Z2632,Z2632⟩,⟨Z3454,Z6998,Z3454,Z3454⟩⟩,⟨⟨Z933,Z4949,Z933,Z933⟩,⟨(R u37 Z1972 37),(R Z5461 u22 22),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2817,(R Z6278 u116 116),Z2817,Z2817⟩,⟨Z3725,Z7158,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R Z7163 u116 116),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),(R (R Z4956 u22 22) u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z5467 u22 22) u36 36),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2832,(R Z6292 u128 128),Z2832,Z2832⟩⟩,⟨⟨(R Z165 u36 36),Z4098,Z7533,(R Z165 u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5082,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5648,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2978 121),Z6704,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4366 u22 22),(R (R Z7765 u116 116) u128 128),(R u74 Z509 74)⟩,⟨Z1500,(R Z5215 u22 22),Z1500,Z1500⟩,⟨Z2421,Z5799,Z2421,Z2421⟩,⟨Z3252,Z6854,Z3252,Z3252⟩⟩,⟨⟨Z739,Z4636,Z739,Z739⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5376 u36 36),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2644 u116 116),Z6022,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3475,(R Z7005 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3810,(R Z7319 u128 128),(R u65 Z26 65)⟩,⟨Z1018,Z5009,Z1018,Z1018⟩,⟨(R u104 (R u72 Z2056 72) 104),(R Z5486 u22 22),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨Z2857,(R Z6518 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z247,Z4164,(R (R Z7563 u116 116) u128 128),Z247⟩,⟨(R u27 Z1377 27),Z5111,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),(R Z5714 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),Z6732,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z565,Z4464,Z7794,Z565⟩,⟨Z1530,(R Z5258 u36 36),Z1530,Z1530⟩,⟨(R u44 Z2447 44),Z5849,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3275,(R Z6883 u128 128),Z3275,Z3275⟩⟩,⟨⟨(R u16 Z783 16),Z4684,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1754,Z5403,Z1754,Z1754⟩,⟨(R Z2673 u36 36),Z6078,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3547,Z7034,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3839,Z7364,(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5037,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2148,Z5514,Z2148,Z2148⟩,⟨(R u121 Z2930 121),Z6577,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u72 Z335 72),Z4240,Z7718,(R u72 Z335 72)⟩,⟨Z1394,Z5146,Z1394,Z1394⟩,⟨Z2359,Z5748,Z2359,Z2359⟩,⟨(R u121 Z3149 121),Z6774,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z668,Z4538,(R Z7847 u128 128),Z668⟩,⟨Z1549,(R Z5313 u22 22),Z1549,Z1549⟩,⟨Z2541,Z5953,Z2541,Z2541⟩,⟨Z3326,Z6926,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z859 65),Z4732,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1817,(R Z5423 u22 22),Z1817,Z1817⟩,⟨Z2764,Z6116,Z2764,Z2764⟩,⟨Z3596,Z7089,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R Z7393 u116 116),(R u1 Z103 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5058 u22 22),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2214,Z5555,Z2214,Z2214⟩,⟨Z2946,Z6665,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z489 74),(R Z4314 u22 22),Z7736,(R u74 Z489 74)⟩,⟨(R u91 Z1428 91),Z5187,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2400,(R Z5772 u36 36),Z2400,Z2400⟩,⟨Z3194,Z6833,Z3194,Z3194⟩⟩,⟨⟨(R u74 Z703 74),(R Z4570 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1591 91),Z5337,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2587,Z5994,Z2587,Z2587⟩,⟨Z3384,Z6983,Z3384,Z3384⟩⟩,⟨⟨Z918,Z4934,Z918,Z918⟩,⟨(R u101 Z1897 101),(R Z5448 u22 22),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2800 u102 102),Z6158,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3647,Z7132,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3749,(R Z7167 u116 116),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),(R Z4960 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1997 101),(R (R Z5471 u22 22) u36 36),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2839,Z6379,Z2839,Z2839⟩⟩,⟨⟨(R u72 Z173 72),Z4112,(R Z7538 u128 128),(R u72 Z173 72)⟩,⟨Z1307,Z5087,Z1307,Z1307⟩,⟨(R u37 Z2278 37),Z5661,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),Z6713,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4382 u36 36),Z7782,(R u27 Z522 27)⟩,⟨Z1506,(R Z5220 u22 22),Z1506,Z1506⟩,⟨Z2430,Z5819,Z2430,Z2430⟩,⟨(R Z3260 u128 128),Z6871,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z765,Z4652,Z765,Z765⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5382,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2649,Z6030,Z2649,Z2649⟩,⟨Z3495,Z7022,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,Z7348,(R u65 Z30 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5013 u36 36),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z2086,(R Z5491 u22 22),Z2086,Z2086⟩,⟨Z2861,(R Z6530 u128 128),Z2861,Z2861⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4184,Z7691,(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1381 91),Z5120,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,Z5720,Z2329,Z2329⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),Z6739,(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4490,Z7834,(R (R Z616 u80 80) u108 108)⟩,⟨Z1535,(R Z5270 u36 36),Z1535,Z1535⟩,⟨(R u104 Z2463 104),Z5853,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3279,Z6891,Z3279,Z3279⟩⟩,⟨⟨(R u16 Z790 16),Z4696,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1762,Z5408,Z1762,Z1762⟩,⟨(R u37 Z2712 37),(R Z6086 u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3564,Z7057,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,Z7368,(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),Z5041,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u74 Z2161 74),Z5533,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2934 121),(R Z6588 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z4254 u22 22),(R Z7722 u128 128),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u27 Z1398 27),(R Z5153 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,Z5752,Z2368,Z2368⟩,⟨Z3160,(R Z6778 u128 128),Z3160,Z3160⟩⟩,⟨⟨(R u16 Z673 16),Z4546,(R Z7852 u128 128),(R u16 Z673 16)⟩,⟨(R u27 Z1554 27),(R Z5318 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2553,Z5958,Z2553,Z2553⟩,⟨Z3352,Z6930,Z3352,Z3352⟩⟩,⟨⟨Z883,Z4907,Z883,Z883⟩,⟨(R u104 Z1857 104),(R Z5428 u22 22),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6130,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3604,Z7093,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R Z7397 u128 128),(R u65 Z117 65)⟩,⟨(R u24 Z1210 24),(R Z5063 u36 36),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2221 u108 108),Z5577,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2950 57),(R Z6674 u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4328 u22 22),(R Z7740 u128 128),(R u74 Z496 74)⟩,⟨(R u21 Z1455 21),Z5195,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2405,(R Z5776 u36 36),Z2405,Z2405⟩,⟨Z3204,Z6837,Z3204,Z3204⟩⟩,⟨⟨Z707,(R Z4578 u36 36),Z707,Z707⟩,⟨(R u91 Z1598 91),Z5352,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2591 u116 116),Z6007,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3390,Z6989,Z3390,Z3390⟩⟩,⟨⟨Z925,(R Z4942 u36 36),Z925,Z925⟩,⟨(R u101 Z1902 101),(R Z5452 u22 22),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2805 u102 102),(R Z6166 u128 128),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3663,(R Z7136 u128 128),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3754,(R Z7171 u128 128),(R (R u1 Z18 1) u5 5)⟩,⟨Z989,Z4972,Z989,Z989⟩,⟨(R u104 Z2042 104),(R Z5475 u22 22),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2845,(R Z6387 u116 116),Z2845,Z2845⟩⟩,⟨⟨Z181,Z4128,Z7555,Z181⟩,⟨(R u74 Z1345 74),(R Z5091 u22 22),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z2291 37),Z5691,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6721,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4410,(R Z7786 u128 128),(R u91 Z544 91)⟩,⟨Z1513,(R Z5225 u36 36),Z1513,Z1513⟩,⟨Z2434,Z5839,Z2434,Z2434⟩,⟨Z3267,Z6875,Z3267,Z3267⟩⟩,⟨⟨(R Z771 u80 80),Z4662,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5390,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2656,Z6046,Z2656,Z2656⟩,⟨Z3517,(R Z7026 u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R Z7352 u128 128),(R u65 Z34 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5019 u36 36),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u121 Z2106 121),(R Z5500 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u24 Z2868 24),Z6546,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4204,Z7695,(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1385 91),Z5131,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2348,Z5733,Z2348,Z2348⟩,⟨(R u57 Z3118 57),Z6745,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4514 u36 36),(R Z7838 u116 116),(R Z639 u5 5)⟩,⟨Z1540,Z5292,Z1540,Z1540⟩,⟨(R u57 Z2499 57),Z5863,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3283,(R Z6897 u116 116),Z3283,Z3283⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4714,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1787 u36 36),Z5414,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6094,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3572,Z7063,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7385,(R u65 Z71 65)⟩,⟨(R u24 Z1155 24),Z5047,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2170,Z5540,Z2170,Z2170⟩,⟨(R u121 Z2938 121),(R Z6598 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4274 u36 36),(R Z7726 u128 128),(R u1 Z424 1)⟩,⟨(R u27 Z1404 27),Z5165,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2377 u102 102),(R Z5763 u36 36),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3174,Z6800,Z3174,Z3174⟩⟩,⟨⟨Z680,(R Z4554 u36 36),Z680,Z680⟩,⟨(R u27 Z1565 27),(R Z5324 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2560,Z5967,Z2560,Z2560⟩,⟨Z3359,Z6950,Z3359,Z3359⟩⟩,⟨⟨(R Z906 u22 22),Z4914,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1880 37),(R Z5436 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2783,Z6145,Z2783,Z2783⟩,⟨Z3633,Z7122,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,Z7520,(R u65 Z127 65)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),Z5069,(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨(R u44 Z2227 44),Z5591,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2954 57),Z6684,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4342 u22 22),Z7757,(R u74 Z500 74)⟩,⟨Z1476,Z5202,Z1476,Z1476⟩,⟨Z2412,(R Z5783 u36 36),Z2412,Z2412⟩,⟨(R Z3208 u128 128),(R Z6844 u116 116),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z717,Z4592,Z717,Z717⟩,⟨(R u24 Z1621 24),Z5365,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2600,Z6012,Z2600,Z2600⟩,⟨Z3446,Z6995,Z3446,Z3446⟩⟩,⟨⟨Z930,Z4946,Z930,Z930⟩,⟨(R u37 Z1969 37),(R Z5456 u22 22),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2811,Z6250,Z2811,Z2811⟩,⟨Z3670,Z7142,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,Z7315,(R u65 Z22 65)⟩,⟨(R u24 Z1006 24),Z4995,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z5481 u22 22),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2853,Z6394,Z2853,Z2853⟩⟩,⟨⟨Z191,(R Z4150 u36 36),Z7559,Z191⟩,⟨Z1351,(R Z5098 u22 22),Z1351,Z1351⟩,⟨(R u101 Z2310 101),(R Z5709 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6727 u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4432 u36 36),(R Z7790 u128 128),(R u91 Z554 91)⟩,⟨(R Z1526 u22 22),Z5233,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u16 Z2439 16),Z5845,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3271,(R Z6879 u116 116),Z3271,Z3271⟩⟩,⟨⟨(R Z775 u80 80),Z4672,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5399,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2665,Z6064,Z2665,Z2665⟩,⟨Z3524,(R Z7030 u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z7358 u116 116),(R u1 Z39 1)⟩,⟨Z1138,Z5025,Z1138,Z1138⟩,⟨Z2122,(R Z5506 u22 22),Z2122,Z2122⟩,⟨(R u24 Z2877 24),(R Z6565 u128 128),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R Z326 u5 5),Z4226,(R Z7701 u116 116),(R Z326 u5 5)⟩,⟨(R u91 Z1390 91),Z5141,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),Z5737,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3138 121),Z6768,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4526,(R Z7842 u128 128),(R Z644 u5 5)⟩,⟨Z1544,Z5297,Z1544,Z1544⟩,⟨(R u121 Z2525 121),Z5870,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3289,Z6918,Z3289,Z3289⟩⟩,⟨⟨Z830,Z4724,Z830,Z830⟩,⟨Z1811,(R Z5419 u22 22),Z1811,Z1811⟩,⟨(R u101 Z2738 101),Z6105,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3579,(R Z7067 u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,Z7389,(R u1 Z91 1)⟩,⟨Z1194,Z5054,Z1194,Z1194⟩,⟨Z2185,(R Z5547 u36 36),Z2185,Z2185⟩,⟨(R u121 Z2942 121),(R Z6659 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4292,Z7730,(R u65 Z447 65)⟩,⟨(R u91 Z1424 91),Z5176,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R Z5768 u36 36),Z2382,Z2382⟩,⟨Z3181,Z6804,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z687 16),(R Z4562 u36 36),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1584 91),(R Z5330 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2577,Z5985,Z2577,Z2577⟩,⟨Z3376,Z6956,Z3376,Z3376⟩⟩,⟨⟨Z911,Z4926,Z911,Z911⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z5444 u22 22) u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2790,Z6152,Z2790,Z2790⟩,⟨Z3641,Z7126,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z4088,Z7526,Z141⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5077,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2235 44),(R Z5613 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2974 121),(R Z6694 u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4354 u22 22),Z7761,(R u74 Z504 74)⟩,⟨(R Z1495 u85 85),(R Z5211 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2416,(R Z5787 u36 36),Z2416,Z2416⟩,⟨Z3219,Z6850,Z3219,Z3219⟩⟩,⟨⟨(R u16 Z726 16),Z4610,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5370,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2636,(R Z6016 u116 116),Z2636,Z2636⟩,⟨Z3469,Z6999,Z3469,Z3469⟩⟩,⟨⟨Z934,(R Z4952 u22 22),Z934,Z934⟩,⟨(R u37 Z1973 37),(R Z5462 u22 22),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2827,Z6281,Z2827,Z2827⟩,⟨Z3726,(R Z7159 u116 116),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3745,Z7164,(R u1 Z6 1)⟩,⟨(R u91 Z964 91),(R Z4957 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z5468 u22 22) u36 36),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2833,Z6362,Z2833,Z2833⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z4100,Z7534,(R (R Z166 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5084,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5653 u36 36),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2979 121),(R Z6706 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4370,Z7766,(R u74 Z510 74)⟩,⟨Z1501,(R Z5216 u22 22),Z1501,Z1501⟩,⟨Z2424,Z5811,Z2424,Z2424⟩,⟨Z3257,(R Z6855 u128 128),Z3257,Z3257⟩⟩,⟨⟨Z761,Z4640,Z761,Z761⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5377 u36 36),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R Z2645 u116 116),(R Z6026 u128 128),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3488,Z7006,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3811,Z7343,(R u65 Z27 65)⟩,⟨Z1029,Z5010,Z1029,Z1029⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z5487 u22 22),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2858,Z6522,Z2858,Z2858⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4166,(R Z7565 u128 128),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1378 91),Z5115,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),(R Z5715 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3100 u116 116) u128 128),Z6734,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4470,(R Z7795 u128 128),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1531,Z5261,Z1531,Z1531⟩,⟨(R u44 (R u16 Z2448 16) 44),Z5850,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3276,Z6885,Z3276,Z3276⟩⟩,⟨⟨(R u16 Z784 16),Z4686,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1759 u102 102),Z5404,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2700,Z6080,Z2700,Z2700⟩,⟨Z3550,(R Z7035 u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,Z7365,(R u65 Z64 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5038,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u74 Z2150 74),Z5521,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2931 121),Z6579,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z352,Z4242,(R Z7719 u116 116),Z352⟩,⟨(R u27 Z1395 27),(R Z5150 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2361,Z5749,Z2361,Z2361⟩,⟨(R u121 Z3150 121),(R Z6775 u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z669,Z4540,(R Z7848 u128 128),Z669⟩,⟨Z1550,(R Z5315 u22 22),Z1550,Z1550⟩,⟨Z2542,Z5954,Z2542,Z2542⟩,⟨Z3339,Z6927,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z866 65),Z4904,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u104 Z1845 104),(R Z5424 u22 22),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2774 u38 38),Z6125,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3599,Z7090,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R (R Z7394 u116 116) u128 128),(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),Z5059,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2217 u108 108),Z5568,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2947 57),Z6666,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4322 u22 22),(R Z7737 u116 116),(R u74 Z491 74)⟩,⟨(R u91 Z1429 91),Z5188,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,(R Z5773 u36 36),Z2401,Z2401⟩,⟨Z3201,Z6834,Z3201,Z3201⟩⟩,⟨⟨(R u74 Z704 74),(R Z4572 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1592 91),Z5339,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2588 u116 116),Z5996,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3385,Z6986,Z3385,Z3385⟩⟩,⟨⟨Z920,(R Z4937 u22 22),Z920,Z920⟩,⟨(R u101 Z1898 101),(R Z5449 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2802 u102 102),Z6160,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3649,(R Z7133 u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R Z7168 u116 116),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),(R Z4962 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1998 101),(R (R Z5472 u22 22) u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2840,Z6381,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z174 72),Z4116,Z7552,(R u72 Z174 72)⟩,⟨Z1329,(R Z5088 u22 22),Z1329,Z1329⟩,⟨(R u37 Z2281 37),(R Z5668 u36 36),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6715,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4398,(R Z7783 u116 116),(R u27 Z531 27)⟩,⟨Z1507,(R Z5221 u22 22),Z1507,Z1507⟩,⟨Z2431,Z5820,Z2431,Z2431⟩,⟨(R Z3262 u128 128),Z6872,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z766,Z4656,Z766,Z766⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5383,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2651,Z6031,Z2651,Z2651⟩,⟨Z3496,(R Z7023 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R Z7349 u116 116),(R u65 Z31 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z5014 u36 36),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u121 Z2093 121),(R Z5492 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u24 Z2863 24),(R Z6532 u128 128),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u72 Z287 72),Z4190,Z7692,(R u72 Z287 72)⟩,⟨(R u91 Z1382 91),Z5125,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2341,Z5721,Z2341,Z2341⟩,⟨Z3105,Z6742,Z3105,Z3105⟩⟩,⟨⟨Z618,Z4498,Z7835,Z618⟩,⟨Z1537,(R Z5273 u36 36),Z1537,Z1537⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z5854,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3280,Z6892,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z793 16),Z4704,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1763 u102 102),Z5409,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u37 Z2714 37),(R Z6088 u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3566,Z7058,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7369 u128 128),(R u65 Z68 65)⟩,⟨Z1148,Z5042,Z1148,Z1148⟩,⟨(R u74 Z2162 74),Z5535,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2935 121),Z6590,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4266,(R Z7723 u116 116),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u27 Z1399 27),(R Z5154 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,(R Z5757 u36 36),Z2371,Z2371⟩,⟨Z3166,Z6795,Z3166,Z3166⟩⟩,⟨⟨(R u16 Z674 16),Z4548,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1559 27),(R Z5320 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2554,Z5960,Z2554,Z2554⟩,⟨Z3353,(R Z6931 u128 128),Z3353,Z3353⟩⟩,⟨⟨Z898,Z4909,Z898,Z898⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5431 u22 22),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6132,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3613,(R Z7094 u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,Z7516,(R u65 Z118 65)⟩,⟨(R u24 Z1219 24),Z5065,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2222,Z5582,Z2222,Z2222⟩,⟨(R u57 Z2951 57),(R Z6676 u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4330 u22 22) u36 36),Z7754,(R u74 Z497 74)⟩,⟨(R u21 Z1461 21),Z5197,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2406,(R Z5778 u36 36),Z2406,Z2406⟩,⟨(R Z3205 u128 128),(R Z6838 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4580 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1606,Z5359,Z1606,Z1606⟩,⟨Z2592,Z6008,Z2592,Z2592⟩,⟨Z3427,Z6990,Z3427,Z3427⟩⟩,⟨⟨Z926,Z4943,Z926,Z926⟩,⟨(R u101 Z1903 101),(R Z5453 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2806,(R Z6168 u128 128),Z2806,Z2806⟩,⟨Z3665,Z7139,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7172 u128 128),(R u65 Z19 65)⟩,⟨(R u24 Z1001 24),Z4975,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 Z2043 104),(R Z5478 u22 22),(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨Z2847,(R Z6388 u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z184 72),Z4140,(R Z7556 u128 128),(R u72 Z184 72)⟩,⟨(R u74 Z1347 74),(R (R Z5092 u22 22) u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u37 Z2294 37),Z5704,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6722,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4414,(R Z7787 u116 116),(R u91 Z546 91)⟩,⟨Z1519,Z5228,Z1519,Z1519⟩,⟨Z2435,Z5840,Z2435,Z2435⟩,⟨Z3268,Z6876,Z3268,Z3268⟩⟩,⟨⟨(R Z772 u80 80),Z4664,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1712,Z5394,Z1712,Z1712⟩,⟨Z2658,Z6048,Z2658,Z2658⟩,⟨Z3519,(R Z7027 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z7353,Z35⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5020 u36 36),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2112,(R Z5503 u22 22),Z2112,Z2112⟩,⟨Z2870,(R Z6554 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4210,(R Z7696 u128 128),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1387 91),Z5136,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),Z5734,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3132 121),Z6746,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4516 u36 36),(R (R Z7839 u116 116) u128 128),(R Z640 u5 5)⟩,⟨Z1541,Z5294,Z1541,Z1541⟩,⟨(R u121 Z2516 121),Z5864,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3284,Z6898,Z3284,Z3284⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4716,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1788 u36 36),Z5415,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2729 101),Z6096,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3574,(R Z7064 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z7386,Z88⟩,⟨(R u24 Z1157 24),Z5048,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u44 Z2171 44),(R Z5544 u36 36),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2939 121),(R Z6600 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4276 u36 36),(R Z7727 u116 116),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1421 91),Z5171,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2379 u102 102),(R Z5764 u36 36),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3175,Z6801,Z3175,Z3175⟩⟩,⟨⟨Z681,(R Z4556 u36 36),Z681,Z681⟩,⟨(R u27 Z1566 27),(R Z5325 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2563,Z5968,Z2563,Z2563⟩,⟨Z3372,Z6953,Z3372,Z3372⟩⟩,⟨⟨(R Z908 u22 22),Z4917,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1882 37),(R Z5440 u22 22),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2784,Z6146,Z2784,Z2784⟩,⟨Z3635,Z7123,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4082 u36 36),(R Z7521 u128 128),(R u65 Z129 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5072,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u44 Z2229 44),Z5601,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2955 57),(R Z6686 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4344 u22 22),(R Z7758 u128 128),(R u74 Z501 74)⟩,⟨Z1477,Z5204,Z1477,Z1477⟩,⟨Z2413,(R Z5784 u36 36),Z2413,Z2413⟩,⟨Z3209,Z6845,Z3209,Z3209⟩⟩,⟨⟨(R Z721 u80 80),Z4594,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u16 Z1622 16),Z5366,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2616,(R Z6013 u116 116),Z2616,Z2616⟩,⟨Z3447,Z6996,Z3447,Z3447⟩⟩,⟨⟨Z931,Z4947,Z931,Z931⟩,⟨(R u37 Z1970 37),(R Z5457 u22 22),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2813,Z6270,Z2813,Z2813⟩,⟨Z3697,Z7143,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R Z7316 u116 116),(R u65 Z23 65)⟩,⟨(R u24 Z1007 24),(R Z5002 u36 36),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 (R u72 Z2047 72) 104),(R Z5482 u22 22),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2854,Z6509,Z2854,Z2854⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4152 u36 36),(R Z7560 u128 128),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u74 Z1352 74),Z5104,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2311 101),(R Z5710 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z6728,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z555 91),Z4444,(R Z7791 u116 116),(R u91 Z555 91)⟩,⟨Z1527,Z5234,Z1527,Z1527⟩,⟨(R u44 Z2441 44),Z5846,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3272,(R (R Z6880 u116 116) u128 128),Z3272,Z3272⟩⟩,⟨⟨(R u16 Z778 16),Z4678,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1737 u38 38),Z5400,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2668 u36 36),Z6065,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3525,(R Z7031 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,Z7359,(R u1 Z41 1)⟩,⟨Z1139,Z5026,Z1139,Z1139⟩,⟨(R u44 Z2128 44),(R Z5507 u22 22),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u104 Z2888 104),(R Z6566 u128 128),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u72 Z331 72),Z4230,Z7702,(R u72 Z331 72)⟩,⟨(R u91 Z1391 91),Z5142,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2355 u38 38),Z5739,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3142 121),Z6769,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z647,Z4528,(R Z7843 u116 116),Z647⟩,⟨Z1546,Z5305,Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z5871,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3290,Z6921,Z3290,Z3290⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4726,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1812,(R Z5420 u22 22),Z1812,Z1812⟩,⟨(R u101 Z2740 101),Z6106,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3589,Z7084,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,Z7390,(R u1 Z92 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5055,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2207,(R Z5548 u36 36),Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R Z6660 u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4300,(R Z7731 u128 128),(R u65 Z450 65)⟩,⟨(R u91 Z1425 91),Z5177,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R Z5769 u36 36),Z2388,Z2388⟩,⟨Z3183,(R Z6805 u128 128),Z3183,Z3183⟩⟩,⟨⟨Z691,(R Z4564 u36 36),Z691,Z691⟩,⟨(R u91 Z1585 91),Z5333,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,Z5986,Z2584,Z2584⟩,⟨Z3378,Z6957,Z3378,Z3378⟩⟩,⟨⟨Z913,(R Z4927 u36 36),Z913,Z913⟩,⟨(R u101 Z1894 101),(R Z5445 u22 22),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2792,(R Z6153 u116 116),Z2792,Z2792⟩,⟨Z3642,(R Z7127 u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4092,(R Z7527 u116 116),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5078 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2236 44),(R Z5615 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2975 121),(R (R Z6698 u116 116) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4356 u22 22),(R Z7762 u128 128),(R u74 Z506 74)⟩,⟨Z1496,(R (R Z5212 u22 22) u36 36),Z1496,Z1496⟩,⟨Z2417,(R Z5788 u36 36),Z2417,Z2417⟩,⟨Z3233,Z6851,Z3233,Z3233⟩⟩,⟨⟨(R u16 Z728 16),Z4612,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5371,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2639,Z6018,Z2639,Z2639⟩,⟨Z3470,(R Z7000 u128 128),Z3470,Z3470⟩⟩,⟨⟨Z935,(R Z4953 u22 22),Z935,Z935⟩,⟨(R u37 Z1974 37),(R Z5463 u22 22),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2828,Z6282,Z2828,Z2828⟩,⟨Z3727,Z7160,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,Z7165,(R u1 Z9 1)⟩,⟨(R u91 Z967 91),(R Z4958 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1995 101),(R (R Z5469 u22 22) u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2834,Z6377,Z2834,Z2834⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z4108,(R Z7535 u116 116),(R (R Z167 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5085,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5656,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2980 121),(R Z6710 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4378,(R Z7767 u128 128),(R u74 Z511 74)⟩,⟨Z1503,(R Z5218 u22 22),Z1503,Z1503⟩,⟨Z2427,Z5812,Z2427,Z2427⟩,⟨(R Z3258 u128 128),Z6869,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z763,Z4644,Z763,Z763⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5378 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2646,(R Z6028 u128 128),Z2646,Z2646⟩,⟨Z3489,Z7007,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,Z7344,(R u65 Z28 65)⟩,⟨(R Z1036 u88 88),Z5011,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z5488 u22 22),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨Z2859,Z6524,Z2859,Z2859⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4168,(R Z7566 u128 128),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1379 91),Z5116,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),(R Z5716 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6737,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4476 u36 36),(R Z7796 u128 128),(R u74 Z593 74)⟩,⟨Z1533,Z5264,Z1533,Z1533⟩,⟨(R u16 Z2451 16),Z5851,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3277,Z6887,Z3277,Z3277⟩⟩,⟨⟨(R u16 Z787 16),Z4688,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1760 u102 102),Z5405,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u37 Z2703 37),Z6082,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3551,(R Z7036 u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z7366 u116 116),(R u65 Z65 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5039,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u74 Z2152 74),Z5525,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2932 121),Z6580,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4244,Z7720,(R u104 (R u72 Z383 72) 104)⟩,⟨(R u27 Z1396 27),(R Z5151 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,Z5750,Z2365,Z2365⟩,⟨Z3155,Z6776,Z3155,Z3155⟩⟩,⟨⟨Z670,Z4542,(R (R Z7850 u116 116) u128 128),Z670⟩,⟨Z1551,(R Z5316 u22 22),Z1551,Z1551⟩,⟨Z2551,Z5955,Z2551,Z2551⟩,⟨Z3341,(R Z6928 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z872 65),Z4905,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1848,(R Z5426 u22 22),Z1848,Z1848⟩,⟨(R (R Z2776 u22 22) u38 38),Z6126,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3602,(R Z7091 u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3888,Z7395,(R u65 Z115 65)⟩,⟨(R u24 Z1206 24),Z5061,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2219 u108 108),Z5569,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2948 57),Z6668,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4324 u22 22),Z7738,(R u74 Z492 74)⟩,⟨(R u91 Z1430 91),(R Z5193 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,(R Z5774 u36 36),Z2403,Z2403⟩,⟨Z3202,(R Z6835 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z705,(R Z4574 u36 36),Z705,Z705⟩,⟨(R u91 Z1596 91),Z5341,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2589 u116 116),Z6005,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3386,Z6987,Z3386,Z3386⟩⟩,⟨⟨Z921,Z4938,Z921,Z921⟩,⟨(R u101 Z1899 101),(R Z5450 u22 22),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2803 u102 102),Z6162,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3651,Z7134,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R (R Z7169 u116 116) u128 128),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),(R Z4963 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1999 101),(R Z5473 u22 22),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2841,(R Z6385 u116 116),Z2841,Z2841⟩⟩,⟨⟨Z175,Z4122,(R Z7553 u116 116),Z175⟩,⟨(R Z1330 u10 10),(R Z5089 u22 22),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2284 37),(R Z5670 u36 36),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6717,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z534,Z4406,Z7784,Z534⟩,⟨Z1510,Z5223,Z1510,Z1510⟩,⟨Z2432,Z5822,Z2432,Z2432⟩,⟨Z3265,(R Z6873 u128 128),Z3265,Z3265⟩⟩,⟨⟨Z768,Z4658,Z768,Z768⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5387,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2652,Z6032,Z2652,Z2652⟩,⟨Z3508,Z7024,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,Z7350,(R u65 Z32 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z5017 u36 36),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u121 Z2096 121),(R Z5493 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2864,Z6534,Z2864,Z2864⟩⟩,⟨⟨(R Z298 u102 102),(R Z4194 u22 22),(R Z7693 u116 116),(R Z298 u102 102)⟩,⟨(R u91 Z1383 91),Z5127,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2342,Z5727,Z2342,Z2342⟩,⟨(R u57 Z3106 57),Z6743,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z621,Z4502,(R Z7836 u128 128),Z621⟩,⟨Z1538,(R Z5274 u36 36),Z1538,Z1538⟩,⟨Z2488,Z5857,Z2488,Z2488⟩,⟨Z3281,Z6895,Z3281,Z3281⟩⟩,⟨⟨(R u16 Z796 16),Z4710,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1765,Z5412,Z1765,Z1765⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6090,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3568,Z7059,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3861,Z7383,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5043,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u74 Z2163 74),Z5536,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2936 121),Z6594,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z406,Z4270,Z7724,Z406⟩,⟨(R u27 Z1401 27),(R Z5155 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,(R Z5760 u36 36),Z2374,Z2374⟩,⟨Z3172,Z6796,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z675 16),Z4550,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u27 Z1560 27),(R Z5321 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2557,Z5965,Z2557,Z2557⟩,⟨Z3355,Z6948,Z3355,Z3355⟩⟩,⟨⟨(R Z904 u22 22),Z4910,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 Z1878 37),(R Z5432 u22 22),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2780,Z6134,Z2780,Z2780⟩,⟨Z3620,Z7118,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,Z7517,(R u65 Z125 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5066,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u44 Z2224 44),Z5584,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2952 57),Z6678,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4332 u22 22) u36 36),(R Z7755 u116 116),(R u74 Z498 74)⟩,⟨(R u21 Z1467 21),(R Z5198 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2409,(R Z5779 u36 36),Z2409,Z2409⟩,⟨(R Z3206 u128 128),Z6842,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4584 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5363 u36 36),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R Z2593 u116 116),Z6009,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3441,(R Z6991 u128 128),Z3441,Z3441⟩⟩,⟨⟨Z927,Z4944,Z927,Z927⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z5454 u22 22) u36 36),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2807,Z6237,Z2807,Z2807⟩,⟨Z3666,Z7140,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,Z7310,(R u65 Z20 65)⟩,⟨(R u24 Z1002 24),Z4980,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 (R u72 Z2044 72) 104),(R Z5479 u22 22),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2850,Z6390,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z185 72),Z4146,(R Z7557 u116 116),(R u72 Z185 72)⟩,⟨(R u74 Z1349 74),(R Z5095 u22 22),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u101 Z2304 101),Z5706,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6725,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4422,Z7788,(R u91 Z548 91)⟩,⟨(R Z1521 u22 22),Z5229,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u44 Z2436 44),Z5843,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3269,(R Z6877 u128 128),Z3269,Z3269⟩⟩,⟨⟨(R Z773 u80 80),Z4666,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5397,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2660,Z6058,Z2660,Z2660⟩,⟨Z3521,Z7028,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,Z7356,(R u1 Z36 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5021,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z2117,(R Z5504 u22 22),Z2117,Z2117⟩,⟨(R u24 Z2872 24),Z6562,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4212,Z7699,(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1388 91),(R Z5138 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2351 u38 38),Z5735,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3136 121),(R Z6747 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4520,Z7840,(R Z642 u5 5)⟩,⟨Z1542,Z5295,Z1542,Z1542⟩,⟨(R u121 Z2519 121),Z5868,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3285,Z6899,Z3285,Z3285⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4720,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1799,Z5416,Z1799,Z1799⟩,⟨(R u101 Z2732 101),(R Z6098 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3575,Z7065,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R Z7387 u128 128),(R u1 Z89 1)⟩,⟨(R u24 Z1158 24),Z5051,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2175 44),(R Z5545 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2940 121),Z6654,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4288,(R Z7728 u116 116),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1422 91),Z5174,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2380 u102 102),(R Z5765 u36 36),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3178,(R Z6802 u116 116),Z3178,Z3178⟩⟩,⟨⟨(R u16 Z685 16),(R Z4558 u36 36),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1572 27),(R Z5326 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2573,Z5973,Z2573,Z2573⟩,⟨Z3373,Z6954,Z3373,Z3373⟩⟩,⟨⟨(R Z909 u22 22),Z4921,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1883 37),(R Z5441 u22 22),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2786,Z6148,Z2786,Z2786⟩,⟨Z3637,(R Z7124 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4084 u36 36),Z7522,(R u65 Z130 65)⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),(R Z5073 u22 22),(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨(R u44 Z2230 44),Z5604,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2956 57),(R Z6688 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z502 74),(R Z4346 u22 22),(R Z7759 u116 116),(R u74 Z502 74)⟩,⟨Z1483,Z5205,Z1483,Z1483⟩,⟨Z2414,(R Z5785 u36 36),Z2414,Z2414⟩,⟨(R Z3210 u128 128),Z6846,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z724,Z4596,Z724,Z724⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5367,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2618,(R Z6014 u116 116),Z2618,Z2618⟩,⟨Z3449,(R Z6997 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z932,Z4948,Z932,Z932⟩,⟨(R u37 Z1971 37),(R Z5460 u22 22),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2815,Z6274,Z2815,Z2815⟩,⟨Z3710,(R Z7144 u128 128),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,Z7317,(R u65 Z24 65)⟩,⟨(R u24 Z1008 24),Z5005,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 Z2054 104),(R Z5484 u22 22),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2855,Z6510,Z2855,Z2855⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4156,(R Z7561 u116 116),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u74 Z1353 74),Z5108,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2313 101),(R Z5712 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u44 Z3069 44),Z6729,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u91 Z557 91),Z4446,(R Z7792 u116 116),(R u91 Z557 91)⟩,⟨Z1528,Z5247,Z1528,Z1528⟩,⟨(R u44 (R u16 Z2442 16) 44),Z5847,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3273,Z6881,Z3273,Z3273⟩⟩,⟨⟨(R u16 Z780 16),Z4680,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1752,Z5401,Z1752,Z1752⟩,⟨(R Z2670 u36 36),Z6066,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3545,(R Z7032 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,Z7360,(R u1 Z42 1)⟩,⟨Z1140,Z5029,Z1140,Z1140⟩,⟨(R u44 Z2131 44),(R Z5508 u22 22),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z6567 u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u72 Z332 72),Z4232,Z7703,(R u72 Z332 72)⟩,⟨(R u91 Z1392 91),Z5144,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,Z5743,Z2356,Z2356⟩,⟨(R u121 Z3143 121),Z6770,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z665,Z4530,(R (R Z7845 u116 116) u128 128),Z665⟩,⟨Z1547,Z5308,Z1547,Z1547⟩,⟨(R u121 Z2532 121),Z5872,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3317,Z6922,Z3317,Z3317⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4728,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1813,(R (R Z5421 u22 22) u36 36),Z1813,Z1813⟩,⟨(R Z2748 u85 85),Z6113,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3591,Z7085,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R Z7391 u128 128),(R u1 Z99 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5056,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2209,(R Z5550 u36 36),Z2209,Z2209⟩,⟨(R u121 Z2944 121),Z6662,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4304,(R Z7732 u128 128),(R u74 Z486 74)⟩,⟨(R u91 Z1426 91),Z5179,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R Z5770 u36 36),Z2389,Z2389⟩,⟨Z3192,Z6829,Z3192,Z3192⟩⟩,⟨⟨(R Z696 u10 10),(R Z4566 u36 36),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u91 Z1586 91),Z5334,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,Z5990,Z2585,Z2585⟩,⟨Z3380,(R Z6958 u128 128),Z3380,Z3380⟩⟩,⟨⟨Z914,Z4929,Z914,Z914⟩,⟨(R u101 Z1895 101),(R Z5446 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2794,(R Z6154 u116 116),Z2794,Z2794⟩,⟨Z3644,Z7128,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4094,Z7528,(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5079,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2239 44),Z5634,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),(R (R Z6700 u116 116) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4358 u22 22),(R Z7763 u116 116),(R u74 Z507 74)⟩,⟨(R Z1498 u85 85),(R Z5213 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2418,Z5789,Z2418,Z2418⟩,⟨Z3234,(R Z6852 u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z733 16),Z4624,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5372,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2641 u116 116),Z6019,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3471,Z7003,Z3471,Z3471⟩⟩,⟨⟨Z936,(R Z4954 u22 22),Z936,Z936⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z5465 u22 22) u36 36),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2829,Z6283,Z2829,Z2829⟩,⟨Z3729,Z7161,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41311 ok41311)
