import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s38352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260687) (lf 122057602613296) (lf 57349)) (node (lf 6912598055) (lf 1144000076588236828) (lf 6912598055) (lf 6912598055)) (node (lf 106115624304824) (lf 837756401773658142) (lf 106115624304824) (lf 106115624304824)) (node (lf 6913040483) (lf 1144050656337707128) (lf 6913040483) (lf 6913040483))) (node (node (lf 84122371432583) (lf 3178813) (lf 7674638252865355120666) (lf 84122371432583)) (node (lf 97318524477583) (lf 109962706640968) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679555) (lf 6641584554839210524696) (lf 1679555) (lf 1679555)) (node (lf 1117024664419893416) (lf 8855446078252865290324) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 117110136348821) (lf 3309933) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 1080966174479351866) (lf 134702322458773) (lf 134702322458773)) (node (lf 8043744303020015894674) (lf 9150449837458353291292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 14899634270) (lf 2056371) (lf 2056371))) (node (node (lf 6375596059) (lf 126453502009446) (lf 6375596059) (lf 6375596059)) (node (lf 35738221977629) (lf 1117010364661170262) (lf 35738221977629) (lf 35738221977629)) (node (lf 6107586587) (lf 7084333443002902364200) (lf 6107586587) (lf 6107586587)) (node (lf 70926889492541) (lf 8191020976244990836744) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1204363) (lf 3244315) (lf 129755660517446) (lf 1204363)) (node (lf 89462576903014139050622984) (lf 963857191004717086) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 97926681115941660810297348) (lf 136350985748600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134568224772871192612) (lf 7822284277342989189172) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1216014782356905990) (lf 3490121) (lf 7674728330355460833316) (lf 1216014782356905990)) (node (lf 11216124835161333678120) (lf 139651064365182) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15906513101) (lf 9371846792941266337816) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823917) (lf 2023475) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546515) (lf 3408249) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 1026927930309902400) (lf 1564839) (lf 1564839)) (node (lf 1745045) (lf 9371954881531346681884) (lf 1745045) (lf 1745045)) (node (lf 16712114405) (lf 882803943187972116) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140077751713934) (lf 810731505138958360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557138605) (lf 1144037459983581280) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980386005) (lf 1116988376643207214) (lf 16980386005) (lf 16980386005)) (node (lf 8523833407) (lf 882780302345797640) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 11074183301) (lf 3424553) (lf 8191147080333092323342) (lf 11074183301)) (node (lf 11342749833) (lf 878297596123529256) (lf 11342749833) (lf 11342749833)) (node (lf 8486430125394151096454) (lf 1035933477075992640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497435301) (lf 9372026955618059157562) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 96766755192968) (lf 3490133) (lf 8707755023276515573828) (lf 96766755192968)) (node (lf 132504104607913) (lf 1116999921649516590) (lf 132504104607913) (lf 132504104607913)) (node (lf 14966989007) (lf 774711505353768988) (lf 14966989007) (lf 14966989007)) (node (lf 1648379043114500142) (lf 12013649934) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 12416393365) (lf 3383707) (lf 12416393365) (lf 12416393365)) (node (lf 8120639529) (lf 1035937878545055816) (lf 8120639529) (lf 8120639529)) (node (lf 14430036119) (lf 1116987276192055326) (lf 14430036119) (lf 14430036119)) (node (lf 2089207) (lf 882808889044140092) (lf 2089207) (lf 2089207))) (node (node (lf 1335331) (lf 1135014318682636312) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 1135033559263707238) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701911) (lf 1135009372222488634) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889590897) (lf 9530507278) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 11208302727) (lf 3375413) (lf 7305703368091958116372) (lf 11208302727)) (node (lf 129754184655012) (lf 1035935127954047016) (lf 129754184655012) (lf 129754184655012)) (node (lf 1646791) (lf 5829873772398985314328) (lf 1646791) (lf 1646791)) (node (lf 16711999689) (lf 9298239982621621616704) (lf 16711999689) (lf 16711999689))) (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 1026927929504596020) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 1144008873822109724) (lf 123709085524113) (lf 123709085524113)) (node (lf 16174948529) (lf 12617932860) (lf 16174948529) (lf 16174948529))) (node (node (lf 8043618171440365453450) (lf 95667176431662) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341787) (lf 1035944475614822484) (lf 4228341787) (lf 4228341787)) (node (lf 14295834777) (lf 9371846796239801221150) (lf 14295834777) (lf 14295834777)) (node (lf 8255135803) (lf 96766150443016) (lf 8255135803) (lf 8255135803))) (node (node (lf 99517413531813) (lf 900827138327379996) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 1144052856904466556) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161194702) (lf 1135023665873649748) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3318163) (lf 114359544709146) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3178773) (lf 108864268189756) (lf 548871)) (node (lf 15503532199) (lf 94568603738142) (lf 15503532199) (lf 15503532199)) (node (lf 1597507) (lf 1144001176435408926) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 8265006131814288850990) (lf 15772475619) (lf 15772475619))) (node (node (lf 92919001325701) (lf 3350935) (lf 7231970438291049119770) (lf 92919001325701)) (node (lf 96768768655502) (lf 117659288035414) (lf 96768768655502) (lf 96768768655502)) (node (lf 1695939) (lf 1008900884732313624) (lf 1695939) (lf 1695939)) (node (lf 137454793089250) (lf 9298239994716249522262) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 1135014320964337722) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531287650685304900) (lf 8265096193911231774748) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2007157) (lf 15838666860) (lf 2007157) (lf 2007157))) (node (node (lf 6375596047) (lf 136349106659448) (lf 6375596047) (lf 6375596047)) (node (lf 95509714830349899919687708) (lf 1144031962425442390) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1794259) (lf 7379562412976084877352) (lf 1794259) (lf 1794259)) (node (lf 16980599021) (lf 8191047997842755108872) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1597587) (lf 3178785) (lf 13959692368) (lf 1597587)) (node (lf 10920724719606218145800) (lf 1026927928028200990) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8412634141899923931268) (lf 900815592649981998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789637) (lf 9150449850652492824628) (lf 15369789637) (lf 15369789637))) (node (node (lf 87420906365063) (lf 3293515) (lf 8707800041680603316260) (lf 87420906365063)) (node (lf 132503030849709) (lf 864786795295408174) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 9298167903037351002136) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 16577003528) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7895918115861830975622) (lf 3506553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023591) (lf 1080971125838446656) (lf 2023591) (lf 2023591)) (node (lf 14295802005) (lf 9298239962830412316700) (lf 14295802005) (lf 14295802005)) (node (lf 16980549845) (lf 1112503467505221658) (lf 16980549845) (lf 16980549845))) (node (node (lf 4362330137) (lf 900803497686532120) (lf 4362330137) (lf 4362330137)) (node (lf 139101174472877) (lf 1080989264223535204) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980385949) (lf 864790096044884020) (lf 16980385949) (lf 16980385949)) (node (lf 1148555360443547838) (lf 8707800026287440527368) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1105927) (lf 3162411) (lf 7305793436785970806798) (lf 1105927)) (node (lf 12416524425) (lf 878304193193394216) (lf 12416524425) (lf 12416524425)) (node (lf 44535120453701) (lf 1144019868133081152) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 9150485886046581620800) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845489248256136) (lf 3424599) (lf 999906878006476868) (lf 936845489248256136)) (node (lf 8855301943827497320616) (lf 1144021519413788718) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14966972559) (lf 8264898035527627112476) (lf 14966972559) (lf 14966972559)) (node (lf 7584194641) (lf 16577101844) (lf 7584194641) (lf 7584194641))) (node (node (lf 32437673631771) (lf 3309953) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 1117002671837872200) (lf 12416622745) (lf 12416622745)) (node (lf 16711868629) (lf 8486285987109820284958) (lf 16711868629) (lf 16711868629)) (node (lf 1693423836756623476) (lf 1112503470323793988) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 11208532131) (lf 878288799225069596) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 1117024658312331376) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451359) (lf 1116998272247857216) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889525313) (lf 103364025614356) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13355835527) (lf 3506485) (lf 7305757411287486660628) (lf 13355835527)) (node (lf 1433647) (lf 1116999921246863400) (lf 1433647) (lf 1433647)) (node (lf 14027399365) (lf 6641530511643681980440) (lf 14027399365) (lf 14027399365)) (node (lf 16175112393) (lf 9372081002112122585152) (lf 16175112393) (lf 16175112393))) (node (node (lf 29139004497941) (lf 3391845) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 1116991672963498036) (lf 64324987297813) (lf 64324987297813)) (node (lf 8265082710607389065360) (lf 7084360458003596869660) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 13154803780) (lf 974947) (lf 974947))) (node (node (lf 4093878299) (lf 105562781081664) (lf 4093878299) (lf 4093878299)) (node (lf 855787295844221082) (lf 1117009268907638868) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711950489) (lf 9298239963929923944478) (lf 16711950489) (lf 16711950489)) (node (lf 16980599003) (lf 114358336749576) (lf 16980599003) (lf 16980599003))) (node (node (lf 125906229502117) (lf 963877533110681628) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 1080947483117223960) (lf 1581121) (lf 1581121)) (node (lf 9371954918370892693662) (lf 1144031964640034902) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3514795) (lf 96768029491236) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 12617515068) (lf 1138821)) (node (lf 15503581351) (lf 878297595452440606) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 95669055520814) (lf 1614019) (lf 1614019)) (node (lf 59930162520133) (lf 9371846805035894243374) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 7379382255801213173892) (lf 3227973) (lf 8191237158922709663770) (lf 7379382255801213173892)) (node (lf 1450033) (lf 125357413204068) (lf 1450033) (lf 1450033)) (node (lf 1794243) (lf 9150395792063801491480) (lf 1794243) (lf 1794243)) (node (lf 200118633341028) (lf 9372026976508780085344) (lf 200118633341028) (lf 200118633341028))) (node (node (lf 5838675991) (lf 3359091) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 900827140743299136) (lf 1515699) (lf 1515699)) (node (lf 12544308434414017740820) (lf 8265105201110486532124) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131061) (lf 806234502782550030) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076303) (lf 139647641542782) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187757) (lf 1035951068926492768) (lf 106115557187757) (lf 106115557187757)) (node (lf 16846151899) (lf 8265042157312772997160) (lf 16846151899) (lf 16846151899)) (node (lf 139104664527037) (lf 7305703361494888349704) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483101701) (lf 3326241) (lf 5682263785514463297550) (lf 2483101701)) (node (lf 11342766245) (lf 1116999920575774750) (lf 11342766245) (lf 11342766245)) (node (lf 56630687899719) (lf 1135002773273673774) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443613413) (lf 9372026952319524274228) (lf 16443613413) (lf 16443613413))) (node (node (lf 7600770206283894702214) (lf 3244369) (lf 891809491833110576) (lf 7600770206283894702214)) (node (lf 132503030849681) (lf 963877534318641198) (lf 132503030849681) (lf 132503030849681)) (node (lf 5436465167) (lf 774706007795548188) (lf 5436465167) (lf 5436465167)) (node (lf 9298226494919463764140) (lf 891787497708085256) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1677893641) (lf 3277179) (lf 1677893641) (lf 1677893641)) (node (lf 4362543157) (lf 1135014321366990912) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248672326) (lf 774711505487986718) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443416757) (lf 1112497970618089508) (lf 16443416757) (lf 16443416757))) (node (node (lf 6509797401) (lf 1008913529116033048) (lf 6509797401) (lf 6509797401)) (node (lf 139100905971869) (lf 1135032459752079460) (lf 139100905971869) (lf 139100905971869)) (node (lf 1008926177527169180) (lf 1080962878159061044) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 70927023841377) (lf 90169483231246) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 1062927585975828494) (lf 4764803079)) (node (lf 19998916642) (lf 900827139132686376) (lf 19998916642) (lf 19998916642)) (node (lf 1477224663142154308) (lf 1144024266179592264) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15503777959) (lf 8265105220901695832128) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812111379) (lf 3391835) (lf 936857582734803014) (lf 1812111379)) (node (lf 434227) (lf 900818890849321012) (lf 434227) (lf 434227)) (node (lf 12396716473473078771784) (lf 864785696924631068) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7583965233) (lf 12013830180) (lf 7583965233) (lf 7583965233))) (node (node (lf 10404224882845128286226) (lf 107212853870620) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711688377) (lf 1144024269602144328) (lf 16711688377) (lf 16711688377)) (node (lf 15101255833) (lf 7084360459103108497438) (lf 15101255833) (lf 15101255833)) (node (lf 2040053) (lf 1112511167039520838) (lf 2040053) (lf 2040053))) (node (node (lf 55528088969251) (lf 783712106397941788) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341871) (lf 1144046256076603504) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424395685918) (lf 963880282963492936) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926620958785) (lf 122055723565076) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1122313) (lf 3424567) (lf 8191237155624174780436) (lf 1122313)) (node (lf 3288719375) (lf 1144021519011135528) (lf 3288719375) (lf 3288719375)) (node (lf 13490495625) (lf 8412417942723020161048) (lf 13490495625) (lf 13490495625)) (node (lf 16712081609) (lf 9371909869724328706120) (lf 16712081609) (lf 16712081609))) (node (node (lf 83417800140907063963435012) (lf 3359079) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568007182266614972436) (lf 1144013270727770164) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8855446076609772716176) (lf 9371756723147742019612) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056437) (lf 13289021510) (lf 2056437) (lf 2056437))) (node (node (lf 10537361557) (lf 116557897359444) (lf 10537361557) (lf 10537361557)) (node (lf 1126004372998078618) (lf 1144030866671910996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117015867253227672) (lf 837764099965665320) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816699) (lf 5460875831733246869512) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412526040113757855906) (lf 1035913685531148316) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862567473) (lf 783712106733486108) (lf 70922862567473) (lf 70922862567473)) (node (lf 6510338129) (lf 1144037462198173792) (lf 6510338129) (lf 6510338129)) (node (lf 3211529) (lf 114360215797796) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 129755526299716) (lf 1138823)) (node (lf 26940786663433) (lf 878307491057238046) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 116559776448596) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 9371954891426951331886) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7379454317793767399556) (lf 3162439) (lf 7231970443788607258660) (lf 7379454317793767399556)) (node (lf 62126769446953) (lf 136352529481848) (lf 62126769446953) (lf 62126769446953)) (node (lf 1925259) (lf 8412580072309605793816) (lf 1925259) (lf 1925259)) (node (lf 139104396091627) (lf 9298276037806919712880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893331) (lf 3506547) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 963877535526600768) (lf 2023609) (lf 2023609)) (node (lf 14295916693) (lf 8412724189696705167388) (lf 14295916693) (lf 14295916693)) (node (lf 7852564565) (lf 891811142040076302) (lf 7852564565) (lf 7852564565))) (node (node (lf 999886538786652302) (lf 878294296514854936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103916399665309) (lf 1117015862219309152) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101288661) (lf 864786797510000686) (lf 15101288661) (lf 15101288661)) (node (lf 2089087) (lf 7305757404690416893960) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 6493992582353198022670) (lf 4630814725)) (node (lf 97318121808009) (lf 1144021518340046878) (lf 97318121808009) (lf 97318121808009)) (node (lf 127008023060679) (lf 900825488254632000) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 9371810782835944980538) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316511015049) (lf 3375445) (lf 8707755018878469062716) (lf 97316511015049)) (node (lf 106114751766673) (lf 1035935128356700206) (lf 106114751766673) (lf 106114751766673)) (node (lf 778319) (lf 8264852999531353325596) (lf 778319) (lf 778319)) (node (lf 8523751471) (lf 999897532694511624) (lf 8523751471) (lf 8523751471))) (node (node (lf 10330428896601853558792) (lf 3441021) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 963880284506996808) (lf 4362543145) (lf 4362543145)) (node (lf 14967038163) (lf 954857689606422558) (lf 14967038163) (lf 14967038163)) (node (lf 1040503) (lf 882803945067020336) (lf 1040503) (lf 1040503))) (node (node (lf 1297089471254331416) (lf 1080971123154092056) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 9298023808194401697948) (lf 1080990363735162982) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1135030265628426396) (lf 963872586382098490) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 70927023808577) (lf 108861181181966) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764917767) (lf 3244337) (lf 6936714443421567451156) (lf 4764917767)) (node (lf 130304812916909) (lf 963877533915988008) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512069) (lf 1035951069262037088) (lf 13490512069) (lf 13490512069)) (node (lf 15504023721) (lf 9298167925027583557696) (lf 15504023721) (lf 15504023721))) (node (node (lf 10134659219) (lf 3277151) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 963869285632622644) (lf 1482931) (lf 1482931)) (node (lf 1513271053890756680) (lf 1026915283510263836) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926083956785) (lf 12013928496) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 87421711769747) (lf 92368641548328) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 1008922877850550356) (lf 1531963) (lf 1531963)) (node (lf 15101239497) (lf 8855301933377975222302) (lf 15101239497) (lf 15101239497)) (node (lf 8389615707) (lf 78074452492296) (lf 8389615707) (lf 8389615707))) (node (node (lf 95119098552483) (lf 878304192388087836) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575583) (lf 1135043458626453624) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612375) (lf 1135017068803883080) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 96767358402586) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152082650513412) (lf 3359035) (lf 7231862351899992031258) (lf 9740205152082650513412)) (node (lf 516143) (lf 107214464712756) (lf 516143) (lf 516143)) (node (lf 1646729) (lf 7084261376612771282968) (lf 1646729) (lf 1646729)) (node (lf 1117024664420122824) (lf 9371954905720602493000) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 99516071190675) (lf 3178861) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 954870335869190202) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107586579) (lf 7896071240443822080028) (lf 6107586579) (lf 6107586579)) (node (lf 2056439) (lf 13960110160) (lf 2056439) (lf 2056439))) (node (node (lf 1302559) (lf 123154967126112) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 1026938375871692886) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794139) (lf 1080958479844114472) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 7674485120582419595272) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113757855876) (lf 1116978478823964700) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421873) (lf 1116978479159509020) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321425) (lf 1117024660526923888) (lf 15101321425) (lf 15101321425)) (node (lf 3326217) (lf 103365904662576) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 129754184122416) (lf 286725)) (node (lf 11342766243) (lf 1144021518205829148) (lf 11342766243) (lf 11342766243)) (node (lf 106115624304816) (lf 900806796556959774) (lf 106115624304816) (lf 106115624304816)) (node (lf 13060754226330580041762) (lf 1144052855360962684) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 92919001325703) (lf 3195197) (lf 8191147086930162090010) (lf 92919001325703)) (node (lf 105015240155279) (lf 109964250415176) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794253) (lf 8855193843688383250456) (lf 1794253) (lf 1794253)) (node (lf 1117024664285675688) (lf 8855446079352376918102) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 6641530511650192507012) (lf 3342701) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 1080971125435793466) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 8265042150715703230492) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 16577708126) (lf 1859795) (lf 1859795))) (node (node (lf 2080563215) (lf 126456924602470) (lf 2080563215) (lf 2080563215)) (node (lf 68723839311925) (lf 1117010368419266646) (lf 68723839311925) (lf 68723839311925)) (node (lf 8255135771) (lf 8264925063722461151272) (lf 8255135771) (lf 8255135771)) (node (lf 114852675792889672658419772) (lf 8707529810309797806088) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335435) (lf 3277083) (lf 13288603718) (lf 1335435)) (node (lf 10920724719606218145828) (lf 963877533244899358) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11953940565910645915652) (lf 138550009004156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13134604253569890156580) (lf 8265006135112823734324) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1216014783430647814) (lf 3162443) (lf 8191237164420267802660) (lf 1216014783430647814)) (node (lf 1369155863667154984) (lf 810743599766863918) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1679557) (lf 8855392002071987912728) (lf 1679557) (lf 1679557)) (node (lf 139104396091565) (lf 9127223304) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642899) (lf 3424633) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 1035933476740448320) (lf 1564823) (lf 1564823)) (node (lf 16443416773) (lf 8855464061865049227292) (lf 16443416773) (lf 16443416773)) (node (lf 16712114389) (lf 1112496870032703508) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080612377) (lf 878300893584719896) (lf 2080612377) (lf 2080612377)) (node (lf 106115557138589) (lf 1144037463741677664) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101239453) (lf 1135002775152721966) (lf 15101239453) (lf 15101239453)) (node (lf 115457138711704186634616894) (lf 8191246156226359771144) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221666949) (lf 3457321) (lf 792711608333107214) (lf 13221666949)) (node (lf 101716705222793) (lf 810740301231980584) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466154191170060422) (lf 1080969473349779520) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 7822320312737077985344) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 114358941237384) (lf 3539285) (lf 891820486949388356) (lf 114358941237384)) (node (lf 132503030800529) (lf 1135002772938129454) (lf 132503030800529) (lf 132503030800529)) (node (lf 14027448463) (lf 6641584557038233780252) (lf 14027448463) (lf 14027448463)) (node (lf 1648386740366983214) (lf 9530433550) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 12416393353) (lf 3441023) (lf 12416393353) (lf 12416393353)) (node (lf 8120639513) (lf 1080973871060746312) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 1135001674701570078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 891820490371940420) (lf 2023655) (lf 2023655))) (node (node (lf 303139) (lf 1143997877564981272) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 1135033563021803622) (lf 4362592303) (lf 4362592303)) (node (lf 53332690001951) (lf 1144016571477246010) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590881) (lf 84672327663636) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13355786375) (lf 3391797) (lf 7674638249566820237332) (lf 13355786375)) (node (lf 129754989985965) (lf 1080956278874701864) (lf 129754989985965) (lf 129754989985965)) (node (lf 13490512009) (lf 6198808653873847435288) (lf 13490512009) (lf 13490512009)) (node (lf 16711999657) (lf 9372026958916594040896) (lf 16711999657) (lf 16711999657))) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 1035926879670681652) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178546321) (lf 6641611578635998052380) (lf 132505178546321) (lf 132505178546321)) (node (lf 132506990543024) (lf 12617441340) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 8043618172539877081226) (lf 107214061830190) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8254873627) (lf 1080980468130512980) (lf 8254873627) (lf 8254873627)) (node (lf 16711852185) (lf 8855446048566051340318) (lf 16711852185) (lf 16711852185)) (node (lf 13946306041455445753914) (lf 103363220307976) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 95119098552453) (lf 954848892238331932) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 783709907710230552) (lf 12819226783) (lf 12819226783)) (node (lf 8265145767599913156766) (lf 1144030865128407124) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326211) (lf 122056126218266) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 114361826410556) (lf 286739)) (node (lf 11745419427) (lf 107213927727134) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 94569275457576) (lf 565315) (lf 565315)) (node (lf 15772442787) (lf 9371810776238875213870) (lf 15772442787) (lf 15772442787))) (node (node (lf 92919001391241) (lf 3547567) (lf 7305757414586021543962) (lf 92919001391241)) (node (lf 104465417232526) (lf 123156846174304) (lf 104465417232526) (lf 104465417232526)) (node (lf 1794255) (lf 1135001674298916888) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 9371981940512506298464) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957683957892) (lf 3309935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 1144016569262653498) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531270608053633044) (lf 9150539909450900865052) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8389599349) (lf 16577822828) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882915343) (lf 136352529252472) (lf 52228882915343) (lf 52228882915343)) (node (lf 11658900736126696767516) (lf 1144031966183538774) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 2056411) (lf 8265006128515753967656) (lf 2056411) (lf 2056411)) (node (lf 139105067180221) (lf 7305649318299359805448) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597603) (lf 3211553) (lf 129757271130206) (lf 1597603)) (node (lf 10920724719606218129416) (lf 1080950781316562974) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8412670170696942895236) (lf 1008901983707070510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789605) (lf 9371810779537410097204) (lf 15369789605) (lf 15369789605))) (node (node (lf 96217938927759) (lf 3342667) (lf 7231970450385677025328) (lf 96217938927759)) (node (lf 106114751783081) (lf 878307492130979886) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465223) (lf 9371954879332323426328) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007368016167084) (lf 806222407751811080) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 3539321) (lf 1253401) (lf 1253401)) (node (lf 2023575) (lf 1116998270033264704) (lf 2023575) (lf 2023575)) (node (lf 16443416725) (lf 9298275991627431346204) (lf 16443416725) (lf 16443416725)) (node (lf 16980549813) (lf 882803944261713956) (lf 16980549813) (lf 16980549813))) (node (node (lf 6509813785) (lf 900827138058944536) (lf 6509813785) (lf 6509813785)) (node (lf 139101174472861) (lf 1080989267981631588) (lf 139101174472861) (lf 139101174472861)) (node (lf 16980287645) (lf 900818893063913524) (lf 16980287645) (lf 16980287645)) (node (lf 140204243140798) (lf 8707863076682223829000) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 8707754993589701623822) (lf 1006706695)) (node (lf 6789194545579406164104) (lf 864783496760524840) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 1008916277358231624) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400238163494748198) (lf 9298059838636526469184) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 114361021636744) (lf 3473751) (lf 1062957272789778500) (lf 114361021636744)) (node (lf 8855234388183685070992) (lf 878304193998700596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1712209) (lf 783720903631814684) (lf 1712209) (lf 1712209)) (node (lf 7584194609) (lf 12013748250) (lf 7584194609) (lf 7584194609))) (node (node (lf 50031738724379) (lf 83572548526104) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 1135017066589290568) (lf 16711622837) (lf 16711622837)) (node (lf 14430150809) (lf 8855220868584682405918) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710259515448) (lf 1112511166905303108) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15235063971) (lf 756690508633669660) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 1117024662070427760) (lf 4228341791) (lf 4228341791)) (node (lf 69825364418591) (lf 1135012670757371968) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889394241) (lf 107762072190996) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355901063) (lf 3522869) (lf 8191201126827155750932) (lf 13355901063)) (node (lf 4228259887) (lf 1134999474403246120) (lf 4228259887) (lf 4228259887)) (node (lf 114912455598217) (lf 7084252369413516525592) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175112361) (lf 8265096218100487585864) (lf 16175112361) (lf 16175112361))) (node (node (lf 46731190542357) (lf 3457381) (lf 46731190542357) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 1116999922052169780) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8855378520966094717072) (lf 8264952078723155656732) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811091) (lf 13154312260) (lf 811091) (lf 811091))) (node (node (lf 33537051025429) (lf 107215269789760) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126004373065261234) (lf 1135023663659057236) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711753881) (lf 9372026940224896368670) (lf 16711753881) (lf 16711753881)) (node (lf 16980598971) (lf 122054918258696) (lf 16980598971) (lf 16980598971))) (node (node (lf 125905692565637) (lf 1008892087766876188) (lf 125905692565637) (lf 125905692565637)) (node (lf 8657575999) (lf 1116976280136253464) (lf 8657575999) (lf 8657575999)) (node (lf 9371950412022486253726) (lf 1026943871886327904) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3547567) (lf 103365099356196) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 108864805060676) (lf 1204357)) (node (lf 15503515783) (lf 810734803673841694) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 102266125287482) (lf 1630403) (lf 1630403)) (node (lf 59930162520101) (lf 8265105211006091182126) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7379454313395251101828) (lf 3260741) (lf 7674737332057157451802) (lf 7379454313395251101828)) (node (lf 35737416622121) (lf 131952939196528) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925315) (lf 7379562404179991855128) (lf 1925315) (lf 1925315)) (node (lf 200119438671981) (lf 9298276029010826690656) (lf 200119438671981) (lf 200119438671981))) (node (node (lf 5838659603) (lf 3391859) (lf 5838659603) (lf 5838659603)) (node (lf 1564857) (lf 954868683447631936) (lf 1564857) (lf 1564857)) (node (lf 1531287650685190164) (lf 8855401011470265925660) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8389566565) (lf 1112479277443743758) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218043535) (lf 139651064135806) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187741) (lf 1035951072684589152) (lf 106115557187741) (lf 106115557187741)) (node (lf 14967070875) (lf 9371846801737359360040) (lf 14967070875) (lf 14967070875)) (node (lf 16980549821) (lf 7674638242969750470664) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 6493920524759159963662) (lf 4630585349)) (node (lf 97318121824393) (lf 1134993976845107230) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217821735768226848834) (lf 864790094165835828) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676933) (lf 8265006138411358617658) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600842263877932630150) (lf 3260753) (lf 8707863098672456384560) (lf 7600842263877932630150)) (node (lf 106114751766697) (lf 1008901983371526190) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989319) (lf 6862900449926877265948) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007367613317292) (lf 1112497968739041288) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3825410069) (lf 3375485) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 1144019867797536832) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856248672278) (lf 783720903766032414) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 1112503468176310308) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6510092317) (lf 1026927927625547800) (lf 6510092317) (lf 6510092317)) (node (lf 139100905906333) (lf 1135032463510175844) (lf 139100905906333) (lf 139100905906333)) (node (lf 1135030266031145116) (lf 1116991675178090548) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 70927023841345) (lf 96766553096206) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543626759) (lf 3326251) (lf 7231817312605183361044) (lf 1543626759)) (node (lf 163831125229602) (lf 954855489308098600) (lf 163831125229602) (lf 163831125229602)) (node (lf 1477224663142154248) (lf 1008922874427998292) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1108012517094375590) (lf 8412724209487914467392) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5570207763) (lf 3490139) (lf 8707863110767084290118) (lf 5570207763)) (node (lf 483379) (lf 900827139937992756) (lf 483379) (lf 483379)) (node (lf 1513262256791076936) (lf 900814493943660572) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 70926084186193) (lf 11006828580) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10404368998033204142098) (lf 86871083409438) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416524441) (lf 963886877818667092) (lf 12416524441) (lf 12416524441)) (node (lf 16711868617) (lf 9371756724247253647390) (lf 16711868617) (lf 16711868617)) (node (lf 2039993) (lf 1062958375723958342) (lf 2039993) (lf 2039993))) (node (node (lf 55528894308389) (lf 878297595318222876) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341855) (lf 1144046255204073539) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862871) (lf 1008916279237279816) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926084087873) (lf 129752305074196) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 40134926082057) (lf 3473719) (lf 8707745989688981749780) (lf 40134926082057)) (node (lf 3154436111) (lf 95669055479854) (lf 3154436111) (lf 3154436111)) (node (lf 1712329) (lf 8855139800492854706200) (lf 1712329) (lf 1712329)) (node (lf 16712081577) (lf 8412724213885960978504) (lf 16712081577) (lf 16712081577))) (node (node (lf 83418980732527781374738436) (lf 3408231) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 1144021519816441908) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 9297996768450533867548) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 13288529990) (lf 2007267) (lf 2007267))) (node (node (lf 12684861595) (lf 116561319952468) (lf 12684861595) (lf 12684861595)) (node (lf 1548349) (lf 1008923973604081750) (lf 1548349) (lf 1548349)) (node (lf 1117010369560772760) (lf 954857690277511208) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16846250171) (lf 6493893499862860808200) (lf 16846250171) (lf 16846250171))) (node (node (lf 8412490009117514285188) (lf 1035935127148740636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8657575997) (lf 864776900026302492) (lf 8657575997) (lf 8657575997)) (node (lf 8657838175) (lf 1117018063457157220) (lf 8657838175) (lf 8657838175)) (node (lf 3227913) (lf 122056797306916) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 13154385988) (lf 1204359)) (node (lf 26940786647049) (lf 900806796221415454) (lf 26940786647049) (lf 26940786647049)) (node (lf 55531042054213) (lf 117659288076374) (lf 55531042054213) (lf 55531042054213)) (node (lf 64328208785445) (lf 9372026949020989390894) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1171595) (lf 3211591) (lf 7305757420083579682852) (lf 1171595)) (node (lf 11216124835161333678120) (lf 138550008963196) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8634058124478226382986) (lf 8855301930079440338968) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 130307900350637) (lf 9372063014101892137072) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10671562903) (lf 3539315) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 1008911878976176192) (lf 1564851) (lf 1564851)) (node (lf 14295916693) (lf 8855446047466539712540) (lf 14295916693) (lf 14295916693)) (node (lf 7852564533) (lf 999897533097164814) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581552459926) (lf 94568201674776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021045) (lf 1117015865977405536) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980386011) (lf 900815594529030190) (lf 16980386011) (lf 16980386011)) (node (lf 8658083935) (lf 8707709954294892953608) (lf 8658083935) (lf 8658083935)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 7231862345302922264590) (lf 10000343173)) (node (lf 11879653541) (lf 94569275416616) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044231) (lf 954868683783176256) (lf 127008023044231) (lf 127008023044231)) (node (lf 15369543845) (lf 8855337977568157040698) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059465) (lf 3391829) (lf 8707800054874742849596) (lf 114908697059465)) (node (lf 132504104607917) (lf 1080959577409585198) (lf 132504104607917) (lf 132504104607917)) (node (lf 6375989263) (lf 8855148809891132719132) (lf 6375989263) (lf 6375989263)) (node (lf 8523669551) (lf 1062947927477813256) (lf 8523669551) (lf 8523669551))) (node (node (lf 10268893333) (lf 3473789) (lf 10268893333) (lf 10268893333)) (node (lf 4362543129) (lf 1008916277022687304) (lf 4362543129) (lf 4362543129)) (node (lf 14430134471) (lf 963864888861179934) (lf 14430134471) (lf 14430134471)) (node (lf 974951) (lf 1112496871911751728) (lf 974951) (lf 974951))) (node (node (lf 1297089473536049180) (lf 1116976279800709144) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 9298023808194401632412) (lf 1080990367493259366) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1826911) (lf 1008908582655885370) (lf 1826911) (lf 1826911)) (node (lf 70927023743073) (lf 114358739402766) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4765048839) (lf 3260721) (lf 7231862348601457147924) (lf 4765048839)) (node (lf 130304812884133) (lf 1008898684836642856) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399367) (lf 1080987065535823968) (lf 14027399367) (lf 14027399367)) (node (lf 16712081639) (lf 9371954901322555981888) (lf 16712081639) (lf 16712081639))) (node (node (lf 10403094675) (lf 3293535) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 1008905281906409524) (lf 1532083) (lf 1532083)) (node (lf 132505178595473) (lf 1080958479038808092) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177937) (lf 11812134960) (lf 16175177937) (lf 16175177937))) (node (node (lf 6862900449933387776138) (lf 107213659177000) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228358203) (lf 1026937272601968724) (lf 4228358203) (lf 4228358203)) (node (lf 16711950549) (lf 9150449838557864919070) (lf 16711950549) (lf 16711950549)) (node (lf 8389615675) (lf 81372987424776) (lf 8389615675) (lf 8389615675))) (node (node (lf 99517145063587) (lf 864776899690758172) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114341567) (lf 1144050654123114616) (lf 17114341567) (lf 17114341567)) (node (lf 140202699612319) (lf 1144024268058640456) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195139) (lf 103364428267546) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 7674584209669826576410) (lf 79791760605869319544422404)) (node (lf 385039) (lf 107214867365946) (lf 385039) (lf 385039)) (node (lf 745551) (lf 7379409281792660979736) (lf 745551) (lf 745551)) (node (lf 1117024664420122792) (lf 9371981927318366765128) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 99516339658901) (lf 3195245) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 1008908580441292858) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 8265006121918684200988) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 13959618640) (lf 2023651) (lf 2023651))) (node (node (lf 2080595991) (lf 123158389719136) (lf 2080595991) (lf 2080595991)) (node (lf 33539064504349) (lf 1035945571368353878) (lf 33539064504349) (lf 33539064504349)) (node (lf 6376087635) (lf 1116987276863143976) (lf 6376087635) (lf 6376087635)) (node (lf 70926889607277) (lf 8190993954647226564616) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1368103) (lf 1116999920441557020) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 1144000076923781148) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321425) (lf 1135039059036438640) (lf 15101321425) (lf 15101321425)) (node (lf 3162383) (lf 107763951239216) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155655) (lf 3326223) (lf 11812208688) (lf 155655)) (node (lf 11745435815) (lf 756691608145297438) (lf 11745435815) (lf 11745435815)) (node (lf 106115624272048) (lf 1008893187614048286) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504023779) (lf 7084360467899201519662) (lf 15504023779) (lf 15504023779))) (node (node (lf 110511187370119) (lf 3277117) (lf 8707655920994969059354) (lf 110511187370119)) (node (lf 855780697969049742) (lf 116559776407636) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925325) (lf 864785696656195608) (lf 1925325) (lf 1925325)) (node (lf 15906726115) (lf 9150593984532266614870) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822122132367603810436) (lf 3162479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 1116994971498381370) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 9298059818845317169180) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 15838576691) (lf 1859763) (lf 1859763))) (node (node (lf 6375596055) (lf 131951060148336) (lf 6375596055) (lf 6375596055)) (node (lf 68723570810909) (lf 1135024763170685014) (lf 68723570810909) (lf 68723570810909)) (node (lf 12765696389844703002650) (lf 9150368779262130241576) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025499227619388) (lf 666607520231620616) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1597579) (lf 3293467) (lf 122059750096976) (lf 1597579)) (node (lf 10920688686960707141640) (lf 1008893187278503966) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8412670172896167502018) (lf 139649520631934) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604257418382180388) (lf 8412580087702768582708) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1216014783430770703) (lf 3195211) (lf 8707745998485074772004) (lf 1216014783430770703)) (node (lf 106114751783085) (lf 878300895061114926) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906480325) (lf 8855446045267516456984) (lf 15906480325) (lf 15906480325)) (node (lf 132507057627309) (lf 12013600776) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14429708439) (lf 3449251) (lf 14429708439) (lf 14429708439)) (node (lf 2023615) (lf 1035935129564659776) (lf 2023615) (lf 2023615)) (node (lf 14295802005) (lf 9150611967044938924060) (lf 14295802005) (lf 14295802005)) (node (lf 16712114357) (lf 936847138716516372) (lf 16712114357) (lf 16712114357))) (node (node (lf 4362330141) (lf 864774700667502616) (lf 4362330141) (lf 4362330141)) (node (lf 139101174472885) (lf 1035953267949748324) (lf 139101174472885) (lf 139101174472885)) (node (lf 16980385997) (lf 1144009974407479342) (lf 16980385997) (lf 16980385997)) (node (lf 140204511772894) (lf 8707754990291166740488) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 13221798021) (lf 3506473) (lf 7231970431693979353102) (lf 13221798021)) (node (lf 12416589993) (lf 878300894658461736) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 1116998270368809024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 7896107289032050409536) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248256136) (lf 3359063) (lf 8707800059272789360708) (lf 936845489248256136)) (node (lf 132504104607889) (lf 1135014320159031342) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972615) (lf 7084306414808068325404) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 16577052686) (lf 1974385) (lf 1974385))) (node (node (lf 828746454143238280) (lf 3539327) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 1080973874818842696) (lf 12953526453) (lf 12953526453)) (node (lf 15101255893) (lf 1144008873956327454) (lf 15101255893) (lf 15101255893)) (node (lf 2023639) (lf 1112497972765573188) (lf 2023639) (lf 2023639))) (node (node (lf 319523) (lf 1144021517937393688) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 1144040758518464614) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701855) (lf 900825490133680192) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590849) (lf 90169885884436) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 8707655917696434176020) (lf 10134610055)) (node (lf 129754989961380) (lf 1080971124227833896) (lf 129754989961380) (lf 129754989961380)) (node (lf 13490512009) (lf 774704908015468568) (lf 13490512009) (lf 13490512009)) (node (lf 15503794345) (lf 9298276011418640646208) (lf 15503794345) (lf 15503794345))) (node (node (lf 1220629) (lf 3309923) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 1080962875944468532) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353681) (lf 7379481341585722294300) (lf 132506252353681) (lf 132506252353681)) (node (lf 958563) (lf 16577429564) (lf 958563) (lf 958563))) (node (node (lf 1286173) (lf 98965711314996) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 1080980471888609364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950537) (lf 9371954882630858309662) (lf 16711950537) (lf 16711950537)) (node (lf 17114833147) (lf 107761266884616) (lf 17114833147) (lf 17114833147))) (node (node (lf 125905692598437) (lf 954870333855924252) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 810731505474502680) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194654) (lf 1008923975818674262) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3416479) (lf 129752707727386) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 9518817198302440767492) (lf 3227925) (lf 122058407919676) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 783713205909569566) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 864783497096069160) (lf 581699) (lf 581699)) (node (lf 8634112179769926238370) (lf 8486403089496225153070) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 110511187435657) (lf 3178821) (lf 8191201130125690634266) (lf 110511187435657)) (node (lf 855780697969049742) (lf 123158389948512) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925327) (lf 1144008873553674264) (lf 1925327) (lf 1925327)) (node (lf 68727060930661) (lf 9150666047623862812768) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230220957885309060) (lf 3342703) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 466983) (lf 1144021520219095098) (lf 466983) (lf 466983)) (node (lf 1531287650685304852) (lf 9298113862040845713436) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8121131109) (lf 1466496) (lf 8121131109) (lf 8121131109))) (node (node (lf 87421577519247) (lf 138548129915004) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658900736126696718364) (lf 1026943869671735392) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1794203) (lf 9150449844055423057960) (lf 1794203) (lf 1794203)) (node (lf 16980598973) (lf 8191093033839028895752) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 7158066364012550996100) (lf 3244321) (lf 14899216478) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 1080971123556745246) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 1026916382216585262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681093) (lf 9371846808334429126708) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 113811198828687) (lf 3178833) (lf 8707709976285125509168) (lf 113811198828687)) (node (lf 106114751783057) (lf 900827139535339566) (lf 106114751783057) (lf 106114751783057)) (node (lf 6376005711) (lf 9150666008041444212760) (lf 6376005711) (lf 6376005711)) (node (lf 8855504637150434525356) (lf 882803942382665736) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910037) (lf 3187075) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361316282518) (lf 1116999922857476160) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1761367) (lf 9372062967922403770396) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 1112496871106445348) (lf 16443547861) (lf 16443547861))) (node (node (lf 6510092319) (lf 954870333587488792) (lf 6510092319) (lf 6510092319)) (node (lf 103915996946589) (lf 1117018061242564708) (lf 103915996946589) (lf 103915996946589)) (node (lf 16980222109) (lf 954862088592457780) (lf 16980222109) (lf 16980222109)) (node (lf 70927023841401) (lf 81373390077966) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1543577607) (lf 3244331) (lf 891790800135438350) (lf 1543577607)) (node (lf 19998818338) (lf 878307491728326696) (lf 19998818338) (lf 19998818338)) (node (lf 44535120453641) (lf 1026930675867746376) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007367) (lf 9371846814931498893376) (lf 15504007367) (lf 15504007367))) (node (node (lf 1204243) (lf 3490135) (lf 8191291226307494019142) (lf 1204243)) (node (lf 8855301943827497287824) (lf 864790093830291508) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 53331750412361) (lf 810742501396086812) (lf 53331750412361) (lf 53331750412361)) (node (lf 8657969233) (lf 16577151002) (lf 8657969233) (lf 8657969233))) (node (node (lf 50031738740763) (lf 107212585435160) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526441) (lf 1135017070347386952) (lf 12953526441) (lf 12953526441)) (node (lf 15101255881) (lf 9297942726354516951070) (lf 15101255881) (lf 15101255881)) (node (lf 1693419988264583224) (lf 1112503470458011718) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1017911383462019235) (lf 878294296783290396) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341883) (lf 1135039056821846128) (lf 8523341883) (lf 8523341883)) (node (lf 105784551419033653416149022) (lf 1144019870012129344) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926621089889) (lf 108861583835156) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 8707709960891962720276) (lf 13356032135)) (node (lf 3288719375) (lf 1135014319756378152) (lf 3288719375) (lf 3288719375)) (node (lf 1646789) (lf 7822122132363240767512) (lf 1646789) (lf 1646789)) (node (lf 16711983305) (lf 9371900862525073948744) (lf 16711983305) (lf 16711983305))) (node (node (lf 46732801155093) (lf 3506533) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 1135006071473012788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609906966672) (lf 8855247889082935050268) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111830139851395718072385586) (lf 16577495108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093878293) (lf 109960827592776) (lf 4093878293) (lf 4093878293)) (node (lf 9224227824150620029082) (lf 1135023667417153620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867253227720) (lf 9372080983420424912926) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114816747) (lf 129751499767816) (lf 17114816747) (lf 17114816747))) (node (node (lf 125906229436549) (lf 1008913529384468508) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575929) (lf 756690508969213980) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 1080987067414872160) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 107763145932836) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 114362363281476) (lf 1335429)) (node (lf 8486285992611741450374) (lf 878300893987373086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 105564660170816) (lf 1728707) (lf 1728707)) (node (lf 55531981545509) (lf 8855446057362144362542) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7379454317793297612932) (lf 3293509) (lf 8191246166121964421146) (lf 7379454317793297612932)) (node (lf 62125695688745) (lf 131954482970736) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925339) (lf 7822284261949826400280) (lf 1925339) (lf 1925339)) (node (lf 200119438647396) (lf 9372063005305799114848) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 5838725143) (lf 3424627) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 954870336271843392) (lf 1515687) (lf 1515687)) (node (lf 1745107) (lf 9150548916650155622428) (lf 1745107) (lf 1745107)) (node (lf 8389566549) (lf 806241099852414990) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365592719) (lf 878287699444989976) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472891) (lf 1080987065200279648) (lf 139101174472891) (lf 139101174472891)) (node (lf 14698569883) (lf 8855446054063609479208) (lf 14698569883) (lf 14698569883)) (node (lf 16980484285) (lf 8707655911099364409352) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 7231790287708884205582) (lf 2483200005)) (node (lf 11879653543) (lf 1135014319085289502) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 1080962876280012852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676901) (lf 8855301948771138011194) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600842271574581174410) (lf 3293521) (lf 7305793462074738245692) (lf 7600842271574581174410)) (node (lf 97318390276241) (lf 1008913530592428078) (lf 97318390276241) (lf 97318390276241)) (node (lf 647239) (lf 7084261378811794538524) (lf 647239) (lf 647239)) (node (lf 8523751527) (lf 936847137911209992) (lf 8523751527) (lf 8523751527))) (node (node (lf 31337759285257) (lf 3391869) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 1144021520621748288) (lf 3825639449) (lf 3825639449)) (node (lf 12618104419007622332438) (lf 864785697058848798) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023543) (lf 1062947929356861476) (lf 2023543) (lf 2023543))) (node (node (lf 6510092313) (lf 1080947482781679640) (lf 6510092313) (lf 6510092313)) (node (lf 7084401006900703232156) (lf 1144039659006836836) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1135030266031079580) (lf 864793394579767354) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 70927023808625) (lf 103363622961166) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 2617368583) (lf 3178801) (lf 7674539170375017906196) (lf 2617368583)) (node (lf 103915728511141) (lf 954870334661230632) (lf 103915728511141) (lf 103915728511141)) (node (lf 1477224663142137864) (lf 1008923973939626070) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175128805) (lf 8855446067257749012544) (lf 16175128805) (lf 16175128805))) (node (node (lf 1812127763) (lf 3162463) (lf 8707863116264642429008) (lf 1812127763)) (node (lf 417827) (lf 954862086377865268) (lf 417827) (lf 417827)) (node (lf 1513271052884099144) (lf 954857689472204828) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 70926084186161) (lf 16577232932) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10404369013426501156891) (lf 86871082819614) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622825) (lf 963886881576763476) (lf 16711622825) (lf 16711622825)) (node (lf 14430052505) (lf 7379562407478526738462) (lf 14430052505) (lf 14430052505)) (node (lf 2056315) (lf 108863664685126) (lf 2056315) (lf 2056315))) (node (node (lf 10773348921001831055364) (lf 810733704162213916) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575611) (lf 1144046259834699888) (lf 12953575611) (lf 12953575611)) (node (lf 123710025162911) (lf 1080973873275338824) (lf 123710025162911) (lf 123710025162911)) (node (lf 116061638510497148659564608) (lf 9933160468) (lf 116061638510497148659564608) (lf 116061638510497148659564608)))) (node (node (node (lf 9740061028098481635332) (lf 3506487) (lf 8707800032884510294036) (lf 9740061028098481635332)) (node (lf 385063) (lf 107214062059566) (lf 385063) (lf 385063)) (node (lf 14027399305) (lf 9150287705672744402968) (lf 14027399305) (lf 14027399305)) (node (lf 16174882985) (lf 8855446071655795523656) (lf 16174882985) (lf 16174882985))) (node (node (lf 83418980840614172431630340) (lf 3424615) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 878307492936286266) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 7379562406379015110684) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 16577511494) (lf 2007251) (lf 2007251))) (node (node (lf 12684861589) (lf 117657408987222) (lf 12684861589) (lf 12684861589)) (node (lf 35738222026805) (lf 1008923977362178134) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867253129368) (lf 963864889532268584) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16846119099) (lf 7231763262812585050120) (lf 16846119099) (lf 16846119099))) (node (node (lf 8412526037914533249156) (lf 1080949681804935196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8657575993) (lf 954848892573876252) (lf 8657575993) (lf 8657575993)) (node (lf 8657838161) (lf 1117019162968784998) (lf 8657838161) (lf 8657838161)) (node (lf 3260681) (lf 129753378816036) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3162395) (lf 114362497499206) (lf 1335431)) (node (lf 31338833158153) (lf 954849991749959710) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953868501719538221060) (lf 123156846215264) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13134604257418382426180) (lf 8855274923874838855732) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1269899) (lf 3227975) (lf 8707709969688055742500) (lf 1269899)) (node (lf 1369155862660497448) (lf 138551552737404) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14027432133) (lf 9298023787849274884120) (lf 14027432133) (lf 14027432133)) (node (lf 139104127639725) (lf 9372081028500401651824) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893319) (lf 3252619) (lf 10268893319) (lf 10268893319)) (node (lf 1466535) (lf 1008913531800387648) (lf 1466535) (lf 1466535)) (node (lf 1745093) (lf 9150593952646429409308) (lf 1745093) (lf 1745093)) (node (lf 7852433461) (lf 1062947927880466446) (lf 7852433461) (lf 7852433461))) (node (node (lf 999903581552459918) (lf 107213927677976) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103916399599773) (lf 1135030260728823904) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101288605) (lf 1008901985586118702) (lf 15101288605) (lf 15101288605)) (node (lf 8658083903) (lf 7305793433487435923464) (lf 8658083903) (lf 8658083903)))) (node (node (node (lf 11074084997) (lf 3375401) (lf 8191093037137563779086) (lf 11074084997)) (node (lf 101716168319113) (lf 107213927809064) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489772093634) (lf 1008911879311720512) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134706081079493) (lf 9371846811632964010042) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 114910844559503) (lf 3424597) (lf 8707863105269526151228) (lf 114910844559503)) (node (lf 132503030833297) (lf 1080971124630487086) (lf 132503030833297) (lf 132503030833297)) (node (lf 647183) (lf 9150296715071022415900) (lf 647183) (lf 647183)) (node (lf 1648386740367179854) (lf 135798813884424) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 10268893321) (lf 3539325) (lf 10268893321) (lf 10268893321)) (node (lf 8120705081) (lf 1008916280780783688) (lf 8120705081) (lf 8120705081)) (node (lf 14967038151) (lf 1008900885134966814) (lf 14967038151) (lf 14967038151)) (node (lf 974935) (lf 882808885621522483) (lf 974935) (lf 974935))) (node (node (lf 1297089473536049176) (lf 1116999920173121560) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 9298010295745849426076) (lf 1117019160754192486) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332690034775) (lf 1080966176693944378) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023743041) (lf 122055320911886) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 8191093040436098662420) (lf 9597689991)) (node (lf 103365905588388) (lf 1008913530189774888) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027399367) (lf 1144037460319125600) (lf 14027399367) (lf 14027399367)) (node (lf 16175128777) (lf 9298185939426093072448) (lf 16175128777) (lf 16175128777))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 1008913530995081268) (lf 1466531) (lf 1466531)) (node (lf 132505178579089) (lf 1116987276057837596) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177905) (lf 16577331248) (lf 16175177905) (lf 16175177905))) (node (node (lf 8043492070650799079562) (lf 11543904395) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124059) (lf 1026937276360065108) (lf 4094124059) (lf 4094124059)) (node (lf 15101239449) (lf 9371810767442782191646) (lf 15101239449) (lf 15101239449)) (node (lf 8523833435) (lf 84671522357256) (lf 8523833435) (lf 8523833435))) (node (node (lf 99517413499043) (lf 878307490923020316) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 1144050657881211000) (lf 12819325103) (lf 12819325103)) (node (lf 140202699579551) (lf 963886880033259604) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227907) (lf 107762474844186) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205152083657170950) (lf 3440955) (lf 8191093043734633545754) (lf 9740205152083657170950)) (node (lf 3154436111) (lf 105564660129856) (lf 3154436111) (lf 3154436111)) (node (lf 181425459019842) (lf 8264852997332330070040) (lf 181425459019842) (lf 181425459019842)) (node (lf 1080990369708572840) (lf 9372026963314640552008) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 99516071190661) (lf 3244397) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460773) (lf 1008913531397734458) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 8412580074508629049372) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 16577593424) (lf 2056419) (lf 2056419))) (node (node (lf 2080595983) (lf 125353990381668) (lf 2080595983) (lf 2080595983)) (node (lf 68723570860085) (lf 1080981567642140758) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255168603) (lf 1135001675372658728) (lf 8255168603) (lf 8255168603)) (node (lf 68727732019261) (lf 5682263782215928414216) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3154452519) (lf 1134992877333479452) (lf 3154452519) (lf 3154452519)) (node (lf 869299194305118384) (lf 94568604368926) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843409) (lf 1144046258291196016) (lf 1843409) (lf 1843409)) (node (lf 3211535) (lf 108863462883376) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286727) (lf 3391763) (lf 107764756545596) (lf 286727)) (node (lf 11342766215) (lf 878294296917508126) (lf 11342766215) (lf 11342766215)) (node (lf 106115490054320) (lf 1080950781652107294) (lf 106115490054320) (lf 106115490054320)) (node (lf 15772459235) (lf 7822284274044454305838) (lf 15772459235) (lf 15772459235))) (node (node (lf 84122371432581) (lf 3326269) (lf 792718205402873882) (lf 84122371432581)) (node (lf 104465417232550) (lf 116561320181844) (lf 104465417232550) (lf 104465417232550)) (node (lf 1679499) (lf 900814493675225112) (lf 1679499) (lf 1679499)) (node (lf 16846266603) (lf 9371954913417183887446) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230220957885309074) (lf 3211631) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 1116999922454822970) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 9371846795140289593372) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056518695862450) (lf 15839158380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228112399) (lf 131954482741360) (lf 4228112399) (lf 4228112399)) (node (lf 11658630518499585720348) (lf 1135024766928781398) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1827035) (lf 7379535391378320605224) (lf 1827035) (lf 1827035)) (node (lf 14020088513050675347516) (lf 7674539163777948139528) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335443) (lf 3326235) (lf 129756331606096) (lf 1335443)) (node (lf 10920724715757726105608) (lf 1008913529518686238) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7822338331541218279556) (lf 864786795630952494) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676963) (lf 8855301945472603127860) (lf 15906676963) (lf 15906676963))) (node (node (lf 9961593105864873598982) (lf 3260747) (lf 882795695508586532) (lf 9961593105864873598982)) (node (lf 97318524526737) (lf 878304193596047406) (lf 97318524526737) (lf 97318524526737)) (node (lf 1941709) (lf 9150593950447406153752) (lf 1941709) (lf 1941709)) (node (lf 139104127590573) (lf 9127780360) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642887) (lf 3473785) (lf 14429642887) (lf 14429642887)) (node (lf 1368215) (lf 1080969473014235200) (lf 1368215) (lf 1368215)) (node (lf 16443416773) (lf 9150666010240467468316) (lf 16443416773) (lf 16443416773)) (node (lf 16980549861) (lf 882803943590625306) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509813789) (lf 878307490654584856) (lf 6509813789) (lf 6509813789)) (node (lf 106115557073053) (lf 1035953271707844708) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101173917) (lf 837768498280611892) (lf 15101173917) (lf 15101173917)) (node (lf 140204511772862) (lf 891787501600555016) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 882795696851320965) (lf 3522857) (lf 8707709957593427836942) (lf 882795696851320965)) (node (lf 11879653513) (lf 837761898996252712) (lf 11879653513) (lf 11879653513)) (node (lf 1646665) (lf 1135012668878323776) (lf 1646665) (lf 1646665)) (node (lf 6913024071) (lf 8265042170506912530496) (lf 6913024071) (lf 6913024071))) (node (node (lf 114361021636750) (lf 3408215) (lf 8707863109667572662340) (lf 114361021636750)) (node (lf 7084346957107568115856) (lf 1144009972192886830) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 13893165199) (lf 7895963154052764991516) (lf 13893165199) (lf 13893165199)) (node (lf 8657969261) (lf 12013699092) (lf 8657969261) (lf 8657969261))) (node (node (lf 1269787) (lf 3277185) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 1117002668079775816) (lf 12416622761) (lf 12416622761)) (node (lf 14430150857) (lf 8264925058224903012382) (lf 14430150857) (lf 14430150857)) (node (lf 2039929) (lf 936856486645727300) (lf 2039929) (lf 2039929))) (node (node (lf 811043) (lf 711654512359882780) (lf 811043) (lf 811043)) (node (lf 8523358271) (lf 1144040762276560998) (lf 8523358271) (lf 8523358271)) (node (lf 69825364451415) (lf 1008911881190768704) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889525345) (lf 96766955749396) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11208351879) (lf 3473717) (lf 7231970434992514236436) (lf 11208351879)) (node (lf 1062952877965025444) (lf 1116985075893731368) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027399365) (lf 6420169582758764707864) (lf 14027399365) (lf 14027399365)) (node (lf 16712081637) (lf 9372062987713613070400) (lf 16712081637) (lf 16712081637))) (node (node (lf 46730922074131) (lf 3375461) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538661720085) (lf 1080971125033140276) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855446076609906966728) (lf 8264925057125391384604) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958547) (lf 13153894451) (lf 958547) (lf 958547))) (node (node (lf 1946378261) (lf 107214464483380) (lf 1946378261) (lf 1946378261)) (node (lf 138001394393243) (lf 1117009265149542484) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101141145) (lf 9298194927933650157598) (lf 15101141145) (lf 15101141145)) (node (lf 16980599019) (lf 108860778528776) (lf 16980599019) (lf 16980599019))) (node (node (lf 125906229469349) (lf 963856091493089308) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 837753103238774808) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161129118) (lf 1117010366875762774) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3482023) (lf 10335813658) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 129754989428796) (lf 1106053)) (node (lf 11745419399) (lf 783713201077731358) (lf 11745419399) (lf 11745419399)) (node (lf 811075) (lf 900812294115098664) (lf 811075) (lf 811075)) (node (lf 1876069) (lf 8855337970971087274030) (lf 1876069) (lf 1876069))) (node (node (lf 6198790635083801870468) (lf 3195205) (lf 7674728324857902694426) (lf 6198790635083801870468)) (node (lf 104465350049934) (lf 125355869429860) (lf 104465350049934) (lf 104465350049934)) (node (lf 1695883) (lf 7084360455804573614104) (lf 1695883) (lf 1695883)) (node (lf 1639378441600868452) (lf 9298240000213807661152) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 2080579607) (lf 3482023) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 900825487919087680) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12544308434414017740820) (lf 9371900838335818137628) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131093) (lf 2023552) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014032031887) (lf 138551552508028) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 1026943873429831776) (lf 106115557187765) (lf 106115557187765)) (node (lf 14967070931) (lf 9371810772940340330536) (lf 14967070931) (lf 14967070931)) (node (lf 16980549869) (lf 7231916385199915925512) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1409359877) (lf 3277089) (lf 15838740588) (lf 1409359877)) (node (lf 92919941079177) (lf 1116979578335592478) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 1080959577745129518) (lf 1630279) (lf 1630279)) (node (lf 130307497681061) (lf 8855446060660679245876) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 6420178585566483398790) (lf 3211601) (lf 7305793455477668479024) (lf 6420178585566483398790)) (node (lf 132504104607919) (lf 963865987097739310) (lf 132504104607919) (lf 132504104607919)) (node (lf 663631) (lf 9372026936926361485336) (lf 663631) (lf 663631)) (node (lf 9298240007368015970476) (lf 1112496869227397128) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1677910025) (lf 3219847) (lf 1677910025) (lf 1677910025)) (node (lf 1515577) (lf 1135012668542779456) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 9372080982320913285148) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 891811143516471332) (lf 16443547829) (lf 16443547829))) (node (node (lf 4362313753) (lf 1008889888743620632) (lf 4362313753) (lf 4362313753)) (node (lf 139100905971885) (lf 1117018065000661092) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135030266031145164) (lf 1008905284121002036) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 70927023841393) (lf 84671925010446) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2617319431) (lf 3260715) (lf 8707863079980758712334) (lf 2617319431)) (node (lf 19998916654) (lf 900812293779554344) (lf 19998916654) (lf 19998916654)) (node (lf 44535120437257) (lf 1080973871396290632) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007335) (lf 8265096213702441074752) (lf 15504007335) (lf 15504007335))) (node (node (lf 1543675923) (lf 3539287) (lf 8707800060372300988486) (lf 1543675923)) (node (lf 8855301943827363070096) (lf 878307492533633076) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62128917192777) (lf 837764099160358940) (lf 62128917192777) (lf 62128917192777)) (node (lf 8657969201) (lf 11006271524) (lf 8657969201) (lf 8657969201))) (node (node (lf 50031738707987) (lf 85771571781660) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526425) (lf 1144024265844047944) (lf 12953526425) (lf 12953526425)) (node (lf 16711950551) (lf 9371729702649489375262) (lf 16711950551) (lf 16711950551)) (node (lf 1693423836756623416) (lf 999907980940656710) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1351717) (lf 94568470110236) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 1135039060579942512) (lf 4228243487) (lf 4228243487)) (node (lf 105785658228184424664121374) (lf 954873083708735560) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926621089857) (lf 114359142055956) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 7305658333200028598407) (lf 3408183) (lf 7305793440084505690132) (lf 7305658333200028598407)) (node (lf 401455) (lf 1144006673658003496) (lf 401455) (lf 401455)) (node (lf 13490495625) (lf 8264843990133075312664) (lf 13490495625) (lf 13490495625)) (node (lf 16711983273) (lf 8265105225299742343240) (lf 16711983273) (lf 16711983273))) (node (node (lf 46732801187861) (lf 3539301) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 1135014320561684532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609906933904) (lf 9150395794262824747036) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023669) (lf 13288128563) (lf 2023669) (lf 2023669))) (node (node (lf 103914386186389) (lf 109964250185800) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126003273486450842) (lf 1144030862913814612) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1008923978503880856) (lf 783720904437121064) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17114816731) (lf 9127854088) (lf 17114816731) (lf 17114816731))) (node (node (lf 6641602578041397330052) (lf 1026927927893983260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575921) (lf 94568470151196) (lf 4362575921) (lf 4362575921)) (node (lf 70925010329681) (lf 1117015864433901664) (lf 70925010329681) (lf 70925010329681)) (node (lf 3178761) (lf 108862657576996) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 122058944790596) (lf 1597573)) (node (lf 1384489) (lf 864777999202385950) (lf 1384489) (lf 1384489)) (node (lf 1859779) (lf 109962706681928) (lf 1859779) (lf 1859779)) (node (lf 64328745918533) (lf 9150593962542034059310) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 7379454317793767399558) (lf 3342661) (lf 7231916400593078714404) (lf 7379454317793767399558)) (node (lf 62126769446959) (lf 136350985707640) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794187) (lf 8265006119719660945432) (lf 1794187) (lf 1794187)) (node (lf 1639378441600868452) (lf 9372081019704308629600) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 84023517438318590189256710) (lf 3473779) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515671) (lf 963875882702389312) (lf 1515671) (lf 1515671)) (node (lf 14295916741) (lf 9371909845535072895004) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 882803942785318926) (lf 8389566517) (lf 8389566517))) (node (node (lf 855771350710796430) (lf 711652313336627224) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399665325) (lf 1080987068958376032) (lf 103916399665325) (lf 103916399665325)) (node (lf 16846119067) (lf 9371954888128416448552) (lf 16846119067) (lf 16846119067)) (node (lf 1139548161054703804) (lf 7231970428395444469768) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 6493947546356924235790) (lf 4630683653)) (node (lf 101716705222821) (lf 1144001176099864606) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217785703672605851654) (lf 864793392700719162) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 9150449853951027707962) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600842271574514024582) (lf 3342673) (lf 8707746011679214305340) (lf 7600842271574514024582)) (node (lf 132503030833321) (lf 1035923581135798318) (lf 132503030833321) (lf 132503030833321)) (node (lf 5302181903) (lf 7895918118056491204636) (lf 5302181903) (lf 5302181903)) (node (lf 7584145455) (lf 1112503466297262088) (lf 7584145455) (lf 7584145455))) (node (node (lf 3825410057) (lf 3416479) (lf 3825410057) (lf 3825410057)) (node (lf 8120639541) (lf 954873085252239432) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856248573974) (lf 900814494077878302) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 991351) (lf 98417297588260) (lf 991351) (lf 991351))) (node (node (lf 1297071879068287000) (lf 1080947480969371672) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 9298023808194401697964) (lf 1144039662764933220) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1135026967093543068) (lf 954865387127341114) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 70927023808609) (lf 107761669537806) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 8707556838504631844884) (lf 4764852231)) (node (lf 130304007577765) (lf 963862688562855976) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512069) (lf 1026943870007279712) (lf 13490512069) (lf 13490512069)) (node (lf 16711999717) (lf 9150593972437638709312) (lf 16711999717) (lf 16711999717))) (node (node (lf 82814444134824463330082835) (lf 3211615) (lf 1062963869859545168) (lf 82814444134824463330082835)) (node (lf 417811) (lf 954870335466537012) (lf 417811) (lf 417811)) (node (lf 1513271053890756686) (lf 963864888726962204) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722499121) (lf 11811577904) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10404369013426366930962) (lf 107212988088350) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622809) (lf 1008922874092453972) (lf 16711622809) (lf 16711622809)) (node (lf 16711868569) (lf 8265006123018195828766) (lf 16711868569) (lf 16711868569)) (node (lf 8523849851) (lf 1062963873282097232) (lf 8523849851) (lf 8523849851))) (node (node (lf 10773348927598900822020) (lf 878300893853155356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575599) (lf 1135043454868357240) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862815) (lf 1117002670294368328) (lf 140202833862815) (lf 140202833862815)) (node (lf 116061638510497148122693696) (lf 90170288537626) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 9740205143286557491204) (lf 3522871) (lf 8707863083279293595668) (lf 9740205143286557491204)) (node (lf 4228243471) (lf 98967590363188) (lf 4228243471) (lf 4228243471)) (node (lf 14027399305) (lf 9371648634557661675544) (lf 14027399305) (lf 14027399305)) (node (lf 16711753897) (lf 9150593976835685220424) (lf 16711753897) (lf 16711753897))) (node (node (lf 83418980840616371656237060) (lf 3539303) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 900827140340645946) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 7822284264148849655836) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 13959299123) (lf 2007219) (lf 2007219))) (node (node (lf 103364630364308) (lf 117660831580246) (lf 103364630364308) (lf 103364630364308)) (node (lf 35738222026781) (lf 1026938372113596502) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117015867118911640) (lf 1008900885806055464) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9372081034554964132026) (lf 7305550239107557474312) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8412526040113556504708) (lf 1080971123422527516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8657575985) (lf 1080949682140479516) (lf 8657575985) (lf 8657575985)) (node (lf 1843423) (lf 1135033561478299750) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 11006902308) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3195163) (lf 122059079008326) (lf 1597575)) (node (lf 31339370061833) (lf 954870333990141982) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940559313576148996) (lf 131952939237488) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134604257418382426148) (lf 7379562419573154644020) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1171471) (lf 3457353) (lf 7305793448880598712356) (lf 1171471)) (node (lf 1369155863667154990) (lf 139649520590974) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1712333) (lf 8265042148516679974936) (lf 1712333) (lf 1712333)) (node (lf 139104396091621) (lf 9372081032898448162936) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429659287) (lf 3375481) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 1026926277485690944) (lf 1466519) (lf 1466519)) (node (lf 2007253) (lf 9298167905236374257692) (lf 2007253) (lf 2007253)) (node (lf 16980582645) (lf 98415821193230) (lf 16980582645) (lf 16980582645))) (node (node (lf 999903581552427150) (lf 878297595049787416) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100906021037) (lf 1135030264486920288) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980336797) (lf 1026916384095633454) (lf 16980336797) (lf 16980336797)) (node (lf 70927023595583) (lf 8191237149027105013768) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 13221568645) (lf 3408169) (lf 7231916388498450808846) (lf 13221568645)) (node (lf 12416524453) (lf 783718703467708456) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 1026926277821235264) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134706081079461) (lf 8855446063959214129210) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 114910844559497) (lf 3473749) (lf 8191246189211708604484) (lf 114910844559497)) (node (lf 106114751733905) (lf 1116988374428614702) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027448519) (lf 9371657643955939688476) (lf 14027448519) (lf 14027448519)) (node (lf 1648386740367179822) (lf 9529876494) (lf 1648386740367179822) (lf 1648386740367179822))) (node (node (lf 10268876937) (lf 3359103) (lf 10268876937) (lf 10268876937)) (node (lf 3825541145) (lf 1026930679290298440) (lf 3825541145) (lf 3825541145)) (node (lf 14967038103) (lf 1080958479173025822) (lf 14967038103) (lf 14967038103)) (node (lf 2040055) (lf 882808893070671932) (lf 2040055) (lf 2040055))) (node (node (lf 1297089473536032792) (lf 1134990678310223896) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 9298023808193998979228) (lf 1117019164512288870) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69825498701915) (lf 1116994973712973882) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023611969) (lf 129751902421006) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134560903) (lf 3326257) (lf 7231916391796985692180) (lf 10134560903)) (node (lf 1062952877965025444) (lf 1026927928699289640) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912455614601) (lf 1144046256412147824) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175128745) (lf 9150666030031676768320) (lf 16175128745) (lf 16175128745))) (node (node (lf 10403111059) (lf 3342687) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 1026919680415924276) (lf 1466515) (lf 1466515)) (node (lf 132506252353737) (lf 1135001674567352348) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 12616958003) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8043618172539944263818) (lf 13087637648) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8254890043) (lf 1035944471856726100) (lf 8254890043) (lf 8254890043)) (node (lf 16711852233) (lf 8265042151815214858270) (lf 16711852233) (lf 16711852233)) (node (lf 8523833403) (lf 90169080578056) (lf 8523833403) (lf 8523833403))) (node (node (lf 125906229436579) (lf 900805696709787676) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 1144052853146370172) (lf 12819325087) (lf 12819325087)) (node (lf 140202699514015) (lf 1117009267364134996) (lf 140202699514015) (lf 140202699514015)) (node (lf 3260675) (lf 108861986488346) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205152083657170948) (lf 3522875) (lf 7231916395095520575514) (lf 9740205152083657170948)) (node (lf 4228243471) (lf 107215270019136) (lf 4228243471) (lf 4228243471)) (node (lf 1695949) (lf 6420223625954293252120) (lf 1695949) (lf 1695949)) (node (lf 1117019166727536808) (lf 9372081006510169096264) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 117110136316053) (lf 3260781) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460757) (lf 1026927929907249210) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 8855301932278463594524) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 14898937907) (lf 2056403) (lf 2056403))) (node (node (lf 4228112411) (lf 125357412974692) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860061) (lf 1080981571400237142) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376087579) (lf 1144008874627416104) (lf 6376087579) (lf 6376087579)) (node (lf 70926889558125) (lf 7305577260705321746440) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6912548903) (lf 1135014318951071772) (lf 6912548903) (lf 6912548903)) (node (lf 869299194305118384) (lf 783713206245113886) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 1135043457082949752) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 114361021104176) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p38352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbac5d4866108a6256415e8a3a88a700642478ba905d61984338865b0882121c00880250cce10a44be8453012a3de442288a10892026c061896c9143026c13d8f76908b026c13d8f7488a725f40fe8019091e19c432d8441090e0044012866708521d4414884970042155c2b185690a0226a45409049067208a441e883f108a1fb43f287e9118a23c445d88a108a62d7c5d28b5b16ee2e3439d84f3086217bc2984b5fa27a2d7c5bd8719083645062798508a27b1cec300864b086217d45b9504981362c8c58f8b1720922c4a540c019091e11042438011004a10a41628093228126a601284990046196c333860d0ce21cfc89e497d8032123c338865b0882009424c80230cce1834243801108521d4439f849700422a044d485570ac615a4280897d227b2cec8a98b0f058a44f28a9c7cb0f7e2d2c5a7876522a31e9c8a1c31b0e0d25f6038809b177225d44b8898112fa4126218841b04f641224d4c9a91f2a0af44cd4a8180e625b415e8a80a2730b6418246618cc2026c038915286130b64184466194c607f414880190022198489c8569228544e68a885632272455e8a79155892e121c04e85af0b6205dc1d983ab0591454e0618984a2a300640089143812a44e65dc89849ef3026c13d8f789773026c06146618aca19842b5855f0aa62e545dc89b516c62df439d833f09e60444114883d0fda23142f9853285d72ea4175913896a7123c2438019002211e40498095227e15a427342eb8136450c175807116a603044c4514d8a9616c25a9c07108e6123c243809b16a603042744b5389ca25b42b484e51f2a2d4a8a5c9af137e1f2c4d24f9580e6252a7b9c49714ef121c2da44558bda16d2175d1430db611cc0118011229a0bac3a986670ea229dc131826103ea0e841d783ad08aa292c53587cb14b62d4e272895888ab125c243801900223e547b9809309ca16d2229c45308aa2d4c2188ba508362d7a5a9cb7708362d4a7b9c019091e11048a58f7305262c3c5918431162e152481c4f73813609ec7b95039892e121c2db4f9595522b0c3e58ab309ca258253bca73147609bc53b4a8f874616d253bc011004607cc24380250852026c5478a7704f640e253bc1d314ee0b64184914f1f1e18647ca514f803200445dec13f01290bae8a691430db611cc2658a67177a2d1c33f8abf03fa0bac54b50e38ee2438a175c26304c20dcc0e781e915d20b441998227107e21143f287e910c6228417682eb08a61c5c38e843117ae2d9c5c083b30a9627e407489baa29b450c36d865b0caa2a5c8a68b9909ca26228a6c0230022098c13081f507420ebc59587cb17ad452613083a103e9450e8a1865b227e26228a3c4790125450e8a4809b003200448a19147091e121c04d8025003200440478961131226043338671085225f4220896d229610c44ba854912e2106c7ba826d1f1d452e04d8f7704da3e428a1c48f090e009400c8011227e262433386710aae158c21484412285452624784870136009400c801100e203144c4895912c2199c32d8671085225f44c0844112da01cc4a585570ac625d44b884310836412413690aea28f03148a2c4790129450e049896d228325f44c0897512e2106c2188f9ca27f026c0635139891e121c04d801900222f2489c913f012a024c2b484e7018d44fe04d80c1130944e604d847908e603144c2513591e2250441e51338f7e2c9a5d4c497091e121c04d8025003200441449135088e44cc3a18211051e0f5c1f283e3227e298c5e48b2717a228ac32b913908522ea45ca85690ab6153c04a89b516c62df42f580730836172c7cf513f8562196c4c4513581360a2489a82b1131244f6338896ca26b026c1448bc916861cfc2b28b9522722c9c1568984a267026c1448291226644d45318bc9177207fc39f873b130a0ab4593833922722e542b4855b0a9e26d45b18b7d00e6044421884f3045214d441e913b9282231289cc7cb0f7e2f345e883e5226f1d943d351358562199c4c45133888e19f415882a912b90a2e7b48f6508923d9a144c28906420a2a898c1c90429363e449880f9212203a64ec58d02b90c0e16c830299370b6c3b5836e99330b6c1b44407993632643468c9c8807101c18984029b1b363c6c587b71b1944be72d8e910f9e3a5274cce5f1d321ecc74d512d87b61ea2895c53d087d44a647e8891923a224229bc73d0a6d11062098440a24f2f6c5cc87bf1655048616f812121c9449608d81190bc6125c01640b3813602ca891c35321c944864968848a23f102c30c841ea23b102c30c8039083d214639387068fc31f84428511b8dbe13b288cc0390816107c0eb9117912a20e646e8838a22b130c147484b925e212a889c2710145444605190eda1da212a887c4c309d5443601c821b0896014403c510b84de0932884c01d002a441e1238092a20b0d3c20251038dda231c880c937122522664968898a1ff1b2c34850fd928221b287dc239012543e602b80a2a1ef090404950f587ce1d9487350f3925a1fea878c92d103943be40f90ed925e1ff241bc91d106d13c626180b289df13bc23f84f0a1d71c543c250e989e614ca873c7410bae1ea2872c74304120cb2871c3e106e143861f0877106d9437e3a090dd8422194a86dc543023e15da86cc245046a0cb20ecc1d903c600b23a4c7370e913246198833b1921) (ReplayFast.packedGroup 6 0x1d943a085f70f4946d63b287410bee44b28d3c941123d1eae3a09155234e0f6c2fb87aaa34f0bac8d391b3a3661f143e08b26a3672f343e78b2ea34f0bac8d391a2a36306a48cf8a32a35f0f94147518186821cdc8c051a785d6469c8d6c98d0f8a25a28d5c90f108546a604d82a90511469e8aa809b234b139415e80c6a34729f43e28a9a94c729ac3e08a62a3432dac3e08b62a33f027404d85d70331467616d877106e1466e57687c115c921b6187886d0fda247c3a651998222043c5104abb95761f0456151978576098c011801105761a840fa825ca32b2ccc3e88ba092472494491519387ce14e42f1518ba3162e843d68b9ca3171f0c3db8bdea2f70b144c65173972a1ed45d0515585d6125c2438021002245cc2d8918b02ea042424384970b5e1cac8aa9187231a2a2c58d8ba10f9e1d948bd8b94a2ab100c1a2840107b645548c8c7cd0f6e2f448c7c2bb153d462e1759173090e125c2d785b1013a462c0bb518d804600443e8916714fa1cac393878f03ea09928c5c3ab076645c28c4c1ab142d26a64d4892886170b64185517385d6148428f9172a30f1edc3dc8b1aa207027416d9102a30b1d943cb518184521d348bfc843121e249a8becbd122fe2a7a8b3d17d22cd45fe3518262a2e7125c243809d22e605dc2da8c9b22fe46043e6917d0806460c0d889f50576273a8c1c99b057626d28c0c09d02ee2b6c4d789eb15f603a41bd8fc8a2ff02740bb82d9060e0d148be89af13d606bc58d517d8f9a1edc3e88b3314fa2c9c3b2917b8d461e5a8bac69f0f2d45ce8b285ab22e6296c3e88a4b075228ea8b9c3730e6e0d048b9917515b626bc4f582d10e2203a48bcc2ef22ef218c3f289210e9945d63e891750752273c0d8899aa2eb26940d889daa2e70e941d7917194fa1f44545516f861218ac0f95165892e121c2da9169074e45928b6c74d05da45ae5d48920a2d3459c5ce87c51635459e3e187d1165d459654587c31535458e1f38196a2c31484085419d87b2065a0ccc199064606725bdc74116f5457e27987e9118214320d0c3e7034145765cc834508020f640d58a2ea2b70b14063515987b610128abc5fd0b61454e24b8487013a026c0bb80c3076245162fe85aea2070f541b441a1813a026c09281a09f2b0d1439882d9074a14841834819926e2062488c7ed12221bb25ebd13b102d2ea649b8862974b1dc43d44b538fda21b41874841924a210255fc94111e129ce88190e894cf026c2fd80c285d70bac5398a67157e2e945a98958974b1cfc2b4855714b61f4c3e38a4b14d62dee1ed87651ee21ea25a9c6c5174a026c8a24abf813629bc3dd8a5b0ad23e544ac85fd018529ce17586c517522afc5398bdb0f761ef43d78b9916562f5c4c48497091e121c04d80250042006400880c3018e11e47ca86810d060d3c2ae8551084e140421f8b7a94e7026c5398bb916a6455c3de91531635455e04d8ba122a715a48a2cf9501852ee63e987bb16652d4e4b487bd132129ce53985690ad6158c5a98b7393221eec4bc4b538d8a44fc5dc82ad22ad29ce04d8f950186252c4c887bb0f5e25e44c6855b0aca25b403985a912e2252c0108011129e04145394abf96e63e5455f8b5317520bac8a2915322ab25e415c8a8aa2a7026c0628978a28b3e5404d87c7227a1d94061898ca27b0f6c7c94f95803200448a24b73957e2d4c1ed82eb003200441a7913d16e6024c20282b9229e3e5454b514f8e821eaa89ec3db0e8215ac2aa8b991ee21f1c3d4876517ad2dce5d48b5317722afc1ed874105d626242ab8f710f521d944bc87c713192cee5b98b9108622cea7b8c497091e027404d80250046006400885e3224a065a55fcb5307b62ea417586c5091e026c01280191ee2159c1a785690aba15443408683087e10145c08b670c0a0a4486f8abf03fa44f40618988a27b1cf43a0809d013601c48a7813d032e28bc08a913d107a1fb446290e90b761eaa89ec229044a0ccc0e78ae91efb1cbc1844f71803200448a28b5317520bac36285f70136030c1ed809d033a26243a98f71080a100454083a705953dc601080110ab61594082894b12da25c44a9894f00e603ac04e809b1ee23e040c58f7ca1c715a44c450498eca3e4e3a087a69f23155c2f14b538e822ea41758b5307ca3e447bc90490eca1ea47c98f95892e123c04e809b0032004423c8095027a155c0cb85e29f27026c06190e30136030c4b44f9196a617dc540c74115013dde2fb87a896a72ea417586c51eee0b3489e89890d8a123c2438025003200442b4855b0a9e2d4c2b28969084e10fc4b682991f2a3e4c7c884491f1d44f64b490e38fa625e27bbc2eb0d8a026c00c80110186031c23c8095229e0b247bb8f790ac64552824d0490fa61f1c597504996361f245ce4f7996561f4c5cc4f7785d61b142438025002215a42ae86810d062cac21386050f922f5c3b287270d4e1e5c12a864297530bac3628ba5891e121c239866096f71c9c30287430046004415c8653063a0c8438384010f160e945afc1ef0c852a061f287aa94e703ac7ad445382ce3d72175c48f090e0bac22984730dc219862fe84e688a70bac5d484530cc126a63f4881a8cc32aec4b082bd14e5114e17584530cc22f220d0c5dd034125f616d90e291431474213484585b61d043b887068cc3262415e8a9688a7)) (q (ReplayFast.packedGroup 6 0xaf44b4481b85d61f9c40b853108a6206c3db884307522a7a4f3c7370e1e43a43a688f1a34e231240dc34f07b6206c1d584009037125c243881a90870d3c201840107b646423f3c8170a62114c17587e711e22e843da8b95108614c422988170fce125c24391bf1f2a03ec2d848439086465c54548f1869e0f6c200884387522a2a3f3c2eb0a62296c1a0881708a61cdc4e38b1b0e821d943e78b9513ce284c478874d124e1f9c4218223039e2a2c3518261057a25e24f8c0fb01fe16c2478c3410e6e1b94384870d0e1e1c445c68b5715b6152c2b082d9069203fc4f881cf0a2a088c383883d0c0a1fb45c88b3b11e2192a510c223143b0c3c87e883c94270a4c55991a9151527c6395830893cf026c0fd81fd235e2aca4e3d1872329259657880ef16dd206e8a68b7a902f0bac298916923160f6c229834f22ca1002298c45305d60064008855d0ace14c440b85fd0b52259440d91b3138e279c0388093227e0ac414889f1230207f455487c5158527c6385870f16d5279e8a991ac92cb259404d80c3013a05dc8d689db874e25724e3ca6b0f8a292a4b8c1fd2301259600c801100e2024c89f829112ca1c444b88a6323660ab48c081fd157525c616282bd23452596576919b0f8a0b145664817813a026c2fb81990aa2159c2ae80e501f604fc40b870f0e222b5240bc8170e6e259452989db14ad259640b848f0032009421f8737013625c45098ad515a22b6408a84f30e9a247c49087ed0fca231445d90e90a6a143c2e5844b0862106c5788ae315be181486f8aa303fa460414880c112c925c639b82d112e2271c1b99178938f0b4439b85a9138e45dc17849c78e6e073c0e989db170a2a245bb87c104ca1a845be497185a21cdc3a689210fca218c17782f106e6073c0e98a8516b616a413286a1234121ae39b91768fd71fac435481786820cdc52147ab85a20bba298c2eb08a6157429889e30e1e15444f384f3102e272c1a08737138d14c640b84530aa2157417587ab12e227c409f85310bfa026c0618a1b834a25a2298c45305d615742b3855113e204fc0088487004a109c50d85fb14ce28744a985d7144214c458b87b9171128865b787b9162528765028a4b0bae1ee453745318b76123c00c8025087e254c2eb8531169e1ee45874531868213cc38787370e9a247c49087ed0fca231445d85310a1e112c1454a1b813a026c0cc8a170f7228dc4eac74113a927c639b809d013617dc0cc89fd140a287451083410e1e276a4b8c81708a615442ae82eb0e6e027404d89710bee06644f8834113fa2874387874d124224dc51084f3117614324fecfd1013a026c0c48181206127c62fe8959227e0ae451d497188a60d3c3d5855d0022121c0128567084e15442478019087e125c04e8021027e042c1d2910308020f6c1ec85eb12e2293c52b8a4714de28140a485cb212242542258f8892e3008400884530aba042c16c834f0e560e9418281cf08020f5c2018291027e205c2a882eb013617f4061897106821cdc387874d1242249c3f287e71176210c286822309e607f455749df81360b1406049db89e6271e3a689a98a1a24844cdc9371175205e229899b102e272a4cdc4530aa2159c2ae82eb0e6e0d043d5881713c6277c4f3870f0e9a247c3f688c509e61cdc4cd843113e21d0c4d489c7022a43a42dd85cb140227563b287a49353027404d81990236175c0cb8a0107b21ee44ed499b813a026c29a8531022a16ec0cc89c6902f059c04e809b0bee06642fe855d0022121c0128567084e15442478019087e3f8c7d78fdf1fc23f740c4844914351eae229855d2071114e1758019002245543d5899b13aa205c4d487b90f5a2cbc5358bb113fa2f042ac8095169601cc2298f5a978340e45d8c09d02ee0e9c54d49a993aa00640088a6f17be1f143858b33176215644d48095169e01cc22985a31401114e04e84529763027481c8177074e2a7a40dc09d074605da40bc2eb0f56266c4ea915500420044072881714de2f7c3e287c10e162ccc5e8881b135204141d1918f080526a61a187370ab215145a78b8900e604443a689a90271206e01080111035205e17587ab133627548aa802100221ed43dc87ad179a2cbc40b881b8206168c08448178042004440b8105074645ec201481794d603941a187370ab215145a58b8500e6044409c881710361fb43f488c512521d34373870d0a6a2ec42188655178127564df87ad1385266e3d582eb237627544e187b523060ea44cd5183a306100a4eac9d500e245542d487ab05d6027404d91990bfa17dc06181990346254a8ccc071013628043da89f5129e139406149d585d60d0c8dd9155004200448de85a913aa0394081810502720e941a2854508020f648cc49d5a2aa46ec1758343237a46fc4ea8139013a026c00c80111eb617dc04a81990a9a46624ead1550b52027404d89d5238317dc0cc49d5a382275407685a113c5470607481a3142546f617583430e6e206c3f48929237a1c3c3a651bda3761eac8aa82eb237a2dbc3da8b630b52026c0108019002204144f191bf15aa03a42fe8f5b22b6023a8dfc2d9074a0d143958306a37b16848aa4b43969e1ed45a151bb8f564554175809d013617dc2d4819923761ee44e181a9146d46ee04e809b0332276c4d281a3142d1eae8aa91b70f5546e615e8260a36f) (q (ReplayFast.packedGroup 6 0x253a4b2c2c113d6100a431ca1b12a51f9e16180c68fcb139489f42ef85de114c1aa87e5164e027404d85f70b5206644fa81a514551f962d087e508060afc4c247e596c616a44fa809d0136008400883a502162b9407785f7033227f451542ef86aa16843d38355236a1e9c22982ef0cde19643f2809b08a61f9c20182b3153e1ed44dd47e587522a5c3da8a9e8ccb0c8c0a242ef88a61e9c1a683550b52121c0128021002210b433287b514022dbc5da82ef0ace2d0c20d87e502160b6439583a5060a08ec20147e5a37e25947e542ef96de1c3c5008737013a00840088105138646fc1a180eb15e21d3416889210fca218c177837306f6326c58546658b52125c247809b0042004453e81790cca2a143f38105237e26ec2a785eb151226845358b6e951316a45358a00934327f407580ef134126ee5358bda8ccb00942438011085a16a404e809b0042198c3328b67175a27e45a3841b151204144dd85f701d641c4829818b20692a265ed8179092e123c2a88b810bd6172c80b4a7d813a026c544866314f92a2604d87e714d62b1c35b8bc4950b15a42b3867894fb47045174a6b8d6a1ae455b47e785560a223d3c7a706aa114c3f38a1721ea2ccc3da8b2b0cc61ad459147e78f4e0d542298499092e123c24380250046008400c801102f229ac59586770cc6156c2a7866f161e10fc2138b2316262c5c3f38b1f08622ccc2f5841b0b9642fa535c7a706aa1ed48db8b3294c7189c3834a4b92421f9445d8508942704542798534918b45ac3d547a786aa46dc3d348438e82174c3d483230a851fb643487e98fd2230428447e78eca1d0430686790e3e156c2a785010e0e0c6c7bb47a78f7a1f3c1aa845317b619dc33185690ab6153c3378b4f178a270c5b78b89176a1cec300871909e610c4088841b0a6a231436387ed11ce18721aac7a706aa210c22987a706aa292c39f871f0cc6009424c80230cde1f9a1aac7a708a60d543378a631792299c5094a6388a60d5433787a714ce284c5314a678e820f6c89b435586aa0ea43d38a9306aa0ea45338a6a94df11cc2734a6b952e1f345454a6788a60d543d3848707520e941d5848f0cee139c5338011004607dc229834d092e121c04d8019080a031c190824b0122158c2d84a678e7e0fe415f913716e5298e5ed87bb1731295e168881b8e22206a529c53d0bc5290e28a8706936b0f6420247a786aa1e4c3d3481b8e6e0cdc8b647a7804a126401184530cd6197c306867310360c641a687a7138d206e229867310360c943a089c70582101240dc4530ce60d544da881b138d28ee12583210809206e1d582c10cd6009432f849900461834202831b1476125c243881a94771e3438349eb8f2a1b8a4dac0250932008c229866b0cbe1f9e30687a78eca1e9c3f39142903714542d847e78eca125c24789d523261e9a298c3e5040a0a3a1aac4530fce19cc3f3845306aa0b641a3872b060e14c42908a3a8fcf114c1aa82d9068e1cac18281e703c20c1c24c8497090e1ab43cb85210eca16c450980fb0fce292c8ae89ba8fcf123c243867709ce206a1aac4530932125c2478487004a008c01087e713d60d5438f86770ce619bc27389b514862e544f88a531525290e247848709ce290c52989f116361ef45d049b58e3e1d944da85010a722752529c2b304ba0ffc1ed881a9487121c24c86ad0f2e2a2c3b287bb153d27ae2298a4314960d3452b8a5317321eec4f58bda94a7114c5218a4b069a294a52bc4531486292c1a68bc914a7284c1ed83ff0566294a525ca4b172a2f243e88b2694973de452587cd1635294e5218a9715161f345494a4b8f9e1f445ca4a4388a6290c5238a4b056e45c454b4a4f8e4e45d2525c7e7092e121c2d88a4308a6291c3f38a4b013603044c489790fa225a2525c09d004200440bb813f0211291e1a683db05820ffa521c453138e0b042014a3b8cea15da4e3c9c7224d1f9e2d587e6942745cc3e687b717a1210e4f88b1b10862e824f8cbb922662f4240dc09b048208ec062897913221eec4c247e78e52027464d84530932009401187e710361d943cb8515136a27c43518a9693e32f247bc834d13d70f6c1ff82bf131126d63a086630cde18348a8481b88a6125c24780210022206c893855f0ac6152408185e10ce6198c4f889b51636210e3de8b949037114c24b848f004a006440d88430abe158c2a4843f0bc219cc33189f1136a2bec56d89eb135e2cec1bd80e920d127c62478019004a10fc5858af114022e245a789c3178a0dec074843120d126d63dd89b516fa2b944fa8b0101d217041bd906a90870d3424b848f013a2e645828ae913f22f6c1bd87bb17920b041ff83d9145e179c2e281492119206e22980210022040c2b18b9917b6100c3dd82c117911f9e229872910361f9c3b2878910862e843da8b950582098c54548438f9a1edc5e882c104c62a7a3f3c7291036114c3cb913d0fce1f343db8bd1058245f23f3cba10f6a1f9a40dc9c70eca1e5c8b38b1b0f9e1f9e5ca86a31515114e17588170fce206c229918c8a63125c24382d90e560d244f8830688a7205c17585311036271c3b287410fce1f4452587cd164e114c24b8487004600444218acd05b21cac1a483b1075e16c428a852122de1c1a421c37306821cdc16887110e9a29f449086a30fca218c17681cf04c2) (ReplayFast.packedGroup 6 0xa4c53a4ad985b60db256ac31707f92b4629085ae959b0c541434ac387de0a7a42fc88910bd13ee27d87069227244c376415782ae002c1284abb81da06da55bc0db02152ace1ae8f86955f00740f94aa982d23f82551c16902da415254fc60f0d212a5e00f849a91f723ec49788ae90171fc403fc92f101501f603f800100f92a4e23984ee95170a8c3f9c7f3123a2162406c91d10192a2601b9012950b24b444648c9924a232253ec205050d0dae16d836a94d7026c02e80bb0161296e0db881d903a24b44144a3f916e20c64448830930b026c4c24a3785ee0cb2519c26319a122ee25784b92199206640c88ba945f09bc14f4a2b91f21a4a512c0290935285e0958104940b1dac1b549f5893627c620b870693b724bc4ed49eb84da0a7a441c92f1105276e47d869293870d341ff49bf85ee04224d7d12111f111ee23d8980910b242444249a58a3a16c2417c909105d2636424892d10a923d647a8925128526262c385e6930b02d405b805d019525b6394879692cb027406d8c9c92a7036c2c9815c92971d143a085e092830b840fa48239212208a480c2df05ba00b242ec8dd10b922ae02184a30a52109a2f4c8dd120117962f4848b0bc9218e24684950bc51ea63a083e1174911be3a087a886d31dac3cb430585b60e5c183830506d201040ee80db005910ae01f846f0855205e16c80fb06920c1a3fdc0770fcb1fec49687ee8f4f125c24385210b6d14c6455847c85d7223c45741a186a20f6c1ff419d923a1fca011c1a1033a008c4b68952834306744fa82eb0342069c2fb897885d706740118531131a0eac20141a1929e067617581a10136031c2fc809b0342030406380230022006423a819d22b20d3c1a68094834314c404e809b0332205a011c531004606841758b2f173a2f7c3df900486ab1ff4177c92f11f506860d0809d013606645028531131a0bae1aa90048343008c298900503420bac8028531092e123c17789f50bd6026c502855113850bbe1aa8a32834340140118497091e179c4fa8a25142e1efc51b40238f4e0684011919f13b5008e01188630a620bbc3f291b1137d0bbe80281a10a620bbc59747a78046026c0638a2f12d2467c4e14023834214c404d8023018e26144c687a72009205e4fa8a328047008c8cf85310fca28ac51947e5a00a0bbc0d0c0110032026c40b87e510c628bc0d080c70182138c51f80948fcb467c3f289c312d1205e802853100461f941aa898c80474014298881700460bae1aa8b2e8047401404d80230fa2030404582ea902f40142988355173914c63bc89411296205c4c48965134a2c6c29889891282269458d8ba10f6640124b2c487091e139c4b284ec934b269440b4989902e26244d2c34f13e1262640b90050f961ec44c489410ef2125c2478a1713d63e444fa4989813a026c08d896d032e0f9c5994965813602340604817929625044ed86c5102e296c4c4900490c7259458d8863135d25965358965134929ae0da918894b725044a589db102e28bc27180110032026c0608095147e06843bc90050a62452c8c48b1a947f19cc2ba4a2f804625a240bc9410ef228bc51f819d22b240141a68816947f027404d819913ea254a0cec497013a123c04d85e7033a1782517c9411296276c0088019013603042718095069a27c68ac89f0833b14fc0ce49f19282125c247900512da179c4fa8a250f6228da4edc487091e026c27384ed08ea03024a5c9410136031c4bc8a2f147e296c4a581ab13e227f41ec89db07f9296e52d8a2f12821de424b848714d6152c2d74a6b892e123c7b883db0bc1296e04e809b033227d44f84a3f92821de47b94a2f9282026c063897912d21f2c8024a2b8bf627d24a0c9410bee27d2502c5f9018d25068028a051282285c4f8895309ca28ac3d787c1146e28bc50dc3db06a210121b2c2d302920d92506c2d306c9281604e809b033225044b685fb1403031c4b449fd813a026c4c8c3170626065a4b6c09d013625b24a0c09b200a1f243d98941233e2f444fe80c7132127f68cf84e51321250680287c913fa27c451584e512a524fe4a0893e93fb27d480287c50bf605e404d80c721c6270a4f8c09b13e127d604e809b13ea420c0be904093eb027404d8181031240da4f8c0c712a527ae8b48b2a938f15fc0c58152932f0c8c2024989938e114c33989f117292606068815292eb1ff4447c92f111d25b61ec8405062e065a4acc89d123a1ffa298c79901361b14298845312b2410c4b684bd04f61b0c48588dd100602924b6c09d0a62114c4ac9087013605f482149598a6202740088019013625b41498959018e030427184e5012a296c09e81ad22c628124b6c975013a004400c809b147e25b406380c109c6139404a8ab3027a06b48b18a0c92eb026c144496d852625748d489608a63265c04d853107d2008c8cf89c30ace15442b4865f091e0064012843f013625b44b089751302262421891ad216209b48264023813a009401180110032123c04d89eb033217741f38197224a25e40da894a93d7254c0d689789387254c0d4894a937704fc04849978ce6265a432c92510c9268607687aa90f3250443c49978136031c06084e309ca022c2ba81a110c626bc4b2c1ad132d218e0d481b514491d3e39b874e86ab0bbc1aa8453013a026c2fe85f70b5206643f3896510c6)))) (q (q (ReplayFast.packedGroup 6 0x145a8c7c32d0ea61a0a8c6c1df0059054e0c0857f02a5462e0208946937f05044df4b27831e2c9a896c0db225a2e628c4c5810b06461e2869183918222a2896c161031e44b28bec8eb117d45ee25a8434a2f313cc299850d1336231a8bbc6dd018d45ce3928753227117ae0b1892f0bd545c62928426903b20740dc516f803a07d28b6cb53107a08a28b4d0ed0149459e8a881b922cb20bc4004bbd80762ef24a3c171128d457601e8091012a08e40635133a1e644ca8aac06d065911ee0be847b0141454e06880f2a2a312f40c480a0a29b036c8a5c03b2287148409f8104a27f14e4280513d8a3a109a89bc6b70d2144ce13d80a48a57129c3c7852b0b6d44b644585b6a2570f7c4455095a12a1c1a893c04b00ed0d8e098807686c30d841b18b2aa1c7438c3fe51258a5a140c2b951238976062c05241db83b600b2881c3d707fd440634390fd8d0a1c1a87cc103020a1cc489c50e9804e03340f782e101e9438e4258bb583862ed2870c0ed19dd437659187070d0e126a86dc87311ad433610b80788c83129432050b18a76425606e8500a123009c0f946418c822ba25a5cb4b060d04362968434820f04340098106a107129c31f862f2105423625386a9210f1e3c576c78916462bb43835083964616d42d8878914852d6e0228b5a94c718c4531507187ca3e4a835c46111c141568798912a0a7187c47588a4a09b11fc821c48d0d594106141832c96b712943208b5aa06f43cc81ac27b1721244e25e8912a063208c23e4f9596f610727c8c6c50d593dce7b985238d0e1a1428bc5170a461c1a7c4c63503e53de636e86350d593dde44c87ee9ee7129436e86330d591dd630c81c30d2a26bc126436d8eea0db27b8d0f30141327605390ed049932460e1824c97bf14f421e4bdb96f6107a5e8c44b08392f3643788f8978b2f141264bc98386186412689af0d212f164298530978311e42bb4bb991d223ca5dac27b04992ec60e4802c928b21fc4a24bad88da10925d2c90b0d812e8601e8239011d2e761ac82509733036c0ae4b958946010c294842c9667012c0504a138096028a502c4c700d202da4a4d0f3126d251e06d8104926f09b4052493584820252498c5e7125f1dc41f0836a925b062c4e380050141249613886c2923b118422042338466090c196491b898e01a4058491984da028c48bc007049924561368b909227012c889490f8e8a436a484c4ab1665241639e8a1291c31314895464b8e76192a20ec40b0839108620584208847102c211441f8816107a299c73d0a6522f639e90e88e971cdc3a5474d8e6e1d3229ac73d0a691e8e39c87a2886710342194437881a10da176c2d105d90bc616882f0886b103421a488b85b6281243fc88b10fd211e4458846914f24944534813924a204a444c92511791f8e44487e2910f222444348539112214a41dc8891075209e4448826900b22244024873925e21ca3edc92f0fb520d649788348b0b23842c248cd91c22332460c8e1118123ae48788ea913f243c44f48e9926e244a43ac93710e9035e49b80d691cb24dc49a48dd926e23a243dc93710f5180e46e860291c723744a4476392121d8a46ac909128d228e48e88a2822f247408b47dd923a1f7244ec91d113921be496886e8fb324b43ec48d3925a2412468c92d11a91d8e49887628ddb246c37648a992321bb2453c9150dd9229648b86ec8c07239430148a391c6180a2c2c8d30b0921d6468858488fb229c23e4873914a11f2438c8a908f921be451847c861f21d4187481590e60c3a409c871061d201e437830e822f205408b47df9026045a06bc80701ad00363ef800c8fb71f6c00647e38fc600323eec7dd00191f663ec800c972312dc87c4b8d807e10a2215c41108552e263a0912c970b027464e415f813a057a0adc09d02b5058604e816082c702740b144458826111221ec413087902be04d80ae816f026c05b47a58e821e925c0c33d19210dc616d837086df0b6c1b7415d813a0572280c4150a01109e208842681c70b7c071430785b20c1a5bec74321b9194e3a186528887104c221443f882610fa306c4170c1910962088424885b10442164429882210a20e6c2dd039902d604d80b48163026c05844f1813613c22a1c7450a8522ae20888aa94d7130c53548d9921223625bdc88f0fe12dde11d81f29647162c5914b738826115c45549a589462692529c4c514a52dbe23f848b0b612dae140913096cf0a04196490b91ba242a5b1c6290c6e1c1a5adc4110a3a10b25abc79b0d852d2e02081f280bf017c5a54b4f8b161e5a5a5c0610659288619f8a20968f1de43078696968744a43484b3b8a062cea3fcc8890ff12cee296812b0add2cce22684d48133091c04bc097001e0262597c41109461474022842696570c3c376910110dd07e611f832c83e307e400a81f0964f06341964b238b121c1a45dc4b511752c7e23c809096371f844124877861e222c43b481f925e207a58bc5770d06448c33c4b138d061a043028652961f19ec2a9867c96171b548144b058e3e1e5a580c03d048207e2450c411094611c401f88a095f7098c0fc4af1882212742134aed882a126a574c411008a10a24a9c09d12a52b9616d90e095c72c7459a87b716592b7e2c385b0950b11dc2774849950a212256ac3d915aa067a1b6c2db07be0db256dca3d14fe) (ReplayFast.packedGroup 6 0x154470f83f320163e6c85e8dab089e12b410b84d3241201f270fce1f204d39160348e449c3f04ac70f8f9b217a113c25684d31162067494d80490096014482390b91c8b131c21f4e1f82561c2470f86c51f56136445a88b711c620c43eb81bd037e05b496784031c8a390c969c5cb25a304548bc52cf858a0af46e24fab889e3eac25684d7116a238c3cd87d69c3f1bc43848e1f089e3eac34187a50d9a1e6c731909d857e100a70fce1f08060afc3414e1fa59a39147248e1f1c8605b42798337135326a492c4dab87ee0fcc7cd90ad0d06113c01986c5057a13640f888af11624274447819d083e01f40e98daaa59b33d467b841b19f94b2e1a78400a593159c21252c58aa210fa662c2b1016d2ade0438cc5201e05a40b68fd3156e3f9266cc85d13d53316046808b025617b480783f3037e20ac4418cd9198a100c162868299b34b1467e92b519b14b16961838d06664b1495a8cf51a0233dc20d8625258f1d3446e8920a58b07c47fa52c383a60e32512ca2502c14b0622b8424a57f113c26952bd8f1e40ba95dc00f22dd4ae626084e8a56f12bc36884d48ccb0d3c33284009c4b0b9c20d8e24a56b0ae420152b382fa0542958c91f0e954abe0208109004e07d2956c52d255712dc93852a998d633a40768cf6a54f12c426952a583162cca62bc4a30849314e6258c530836315a951c175020d4a862eb8da987ce453a6d3c321041210141628092982f30742678c1699a301142164ccd9b4e36a4666837519a136a66d3837706f636a294fc04b1ee201e294ec0691239369e6678da7070236d25edcbdb00ed4a4e0198bdb2535047607f92928233047408c802ca537113c0198076a53312c405147fb8962012c3fd80a2925b43c487984bb12594a5e02580571ecd4a56091802ca5271cc4184529189620292053c057096e029a947c03708394a3626a803724d1474638891d0a51721e4499528989561352943c04b00f14a160208102a5070a7c9008b908873150c21c8576a503104c8ec88e100d2030293fc4af10dd49f636b84d6a4f705e429685d0a4f305e42f145b980ae10da2d9c5b3090616e293bc3e3050d46d60b391b4a38309c48e040918122024c10291a8a4eb130c27452738f36173a938c057086949be2818bd0a4db0d742988853049d49ae0288434a4d30bac20e447b8262059c06880f3101243cc878847aa4cf46ac452526588c602542ab843ea4c707fc11346b38cce07ca355c6ab090a1aca930c0732301497e2e98b888ed3164c0af420b805a2404105832c8ecf1d9c3b4849aa4bb1124269525b8822128c24d52598e221d3292bc75f14192b661ea8ad8a4ab0e8c200525380d2131c05952518e2a0cec1c189a0a49f0f948244b8d893a2e32926c3b1102d492e36b8908a49312c426a920d0145491e3b2846ea48b1b6c921c4a109cd49060c5857f23ee0282911d20512113b8e80592231dc63d8a91fc50121f928ae2d885b90af21de44378a2aa47b1234431c8630bc20f9c7c9523b825e45e291cc1c50402093291bc7db0386071c0e2922c9dc712bc223900900a23b8c76f8033081648e49138077025e48ec447841f083a1c6491b88ad113210dc21a860109e645e428688b9122215f48f9523b915e48da91cc19d116248de26992358bea4042919c5670b6148c68d58866a38b47145cc522d844648b430f52038b0e480a917c4950d5948b646e883ea45712542d852298abe16c2913c02f06c5489628a851f2201488e2369006a4434824269521f8b1a058290ec40d23e53dc67b887ee973b2e740b0521b8e7e19ea87ec6b30d5a1d9c87e52198c762e5290bc1c304a148563198b94a4271c0c3445211808a18ec21640f5928203d2907cf711159483640288b6a41705f4050483ba40e20ec48152098ff222da06bc0d7100d481e0e181d4a40b227445852038992178a900d0f310a9475625d81890149447e13690f322424752424c0391092447a8ffc01b012947f62c9819ea3f741ac21f8541033d47e6137824ea3ef20142984975806612dc2258b3312ea107a4a9c19112a5478639791e0a3eb070c20f884904992e965d28870a3db112c01991ec963f04fc58f5117a22e07528f9c4b510e547c65b391ef832602c28f6d10d0c322f6a8f5c6050e0d2f365e68690a3d300e430c8422a3cf015c25b80a0a3cb150421f4a178066107403b8503142d478e23c8096a3c307a489c517188da45c28d8c46d1155149629291b0a3bf0584895815ca3bb09040fa51db87ee29fa8ecc0630826118c47051d7a1e609c48eac91723a712f488951d1866e1d2a8e7c327050d47362da85b10e521d9c38351cb80d241ae209906aa39303440a951c78ee20f847c951c587be0582888c27b22222ed262ccc4b18aa10c462c478391ca1e0a8e1c27b176a43b45c851c182fa12f48dec0a523771b048dbc90b100511ee025847aa36b00bc02583630fe21fbc40f90f308f546ce28e91b188ae109a8d7c61921fd46b62fb85aea353050c09e832ca34f161c25385f70b6216d428f851513eb1e2488089f496cf02c45b380b2a3470d2418351a19b1e10728cfc41b1641466e3718682a333146c8804ba180ba02e45d05197816e46560c9819506592d9e1f18b66a32700f402e80b921f546460b880db02c11dce24d81610ee60daa28bc5870b5d10a621384290c52)) (q (ReplayFast.packedGroup 6 0x178a1b1c90f2055047e38f87290f1e10b40a9836d162e013495e87930de2047c1b14893905a0674913804b0fe90d8e2b68473204d047e1f9807101ca0d8c2bb8665023e391c72481450f6e0c4c7c98e4c86c70d8c3fa482ba1aa14f486747f5975a409a1b1c52d006e012c1b187ef21e622648a884352042116c29e90d4809b2c5c0a9836d052210b495e871f0ef200dc1f9816d026217d40df882f105622cc44987f500fe220c269841f083a489c03e84ad0a0a0014026804f258603c41728223107a211c89d892b0a6649647428e770aaa329a644c92b0e992c5e3c78793201d0db63c78793201e4af41f986f50e3e1ca4216836d0e3e1c9c394878f0e564af42168153088e315c80c86f7162d31de1908652962f111c0728b17057a0b0c16281f1191217d463b8e2521512c5e2bb856d023e2c5c341831301160512644ce530836393a1b6c447093e1b841b684e698ef07c485482e71b5931b62c384c50bc12eb605e8fbe93870afc4e14b9989462eb256cc04b09622ade91080769353483426b4153885a4af43c787290e4e1c7c0a98fd3156e17cc2fa902b204e243c4d490211eda112c019805108e615dc2b6812b0a5a01dc3f7889922f52ade55b8fd2935311d409f8576921f116c4d4436d897e1304487856c85c70144225807682a71e3c3c9900f0e3e1e4c39387290f1e1cac95e842d05c6054c384836d07e62b642018e231cae0cd463682f1039e099c6e34ad98e3e1e4c39387290f1e1cac95e842d05c6054c1f9870906da0a445cc92b5056a0a9c7118e571ca6362c704833515b12e6638f87930e4e1ca43c7872b257a10b4171815307e61c245cc836c98eb08ec0f84b998522371c6d78def1bd60ab415f83351b3a35dc56cc1fd03a625c6111892da2fe1d321b6c36d07e6325a1b6d2b51911054e0a981711fa5054e56c836d0256403c4b883f302ca40ac7f281bf105620a4416881f125a06740a98fbf000a02f405c902725363db24b8c3f312e12b660bb8ab7972a40621b6c12b201e05941f981bf105220b441790f3033a22cc1b6902712e202fc05e8fe51eda3efc019817d00962ccc03b84b7088e40844d4c53d0ad925c620182631b8d0db61b68447089e11248108f6d0826018c470436d89a612c42558fbf23964082171c42d257a1cac3c787290e4e1e4c4b88b990b62161c2c68ab7172a4064807872b0e521c9c17189a906da0fcc71192b51b5d0db6378870907020dec56c8e4f1ca638cc20d836d0f52391c6ab8e5b0aaa4b4c7284ad9a56a2b646dd49a98e561c7c37889a918ea31dc0d98e2898ef4ad46d94c7587020dec63a92b515b236fa63ace3706da069c6ad49a98e561bc43e887b70f9a26a41bd8c750806275471c836d034e357263acc7518ee1ea471a82bd1b6931de73182bd1b9931d69658ad9058a0f6c72049a99352100c96582c507b638c24d4ce2b248e0f9c0d38d5085c71cac38f89a905c633bc3e887cd19d2291c67642e38e521c9c38f82e307e61c7c3848c751a024ad466e4c75866e0bc4636cba918d90b8e64782e318ee111c20d87d118ea4b32647cd250fa21f3467e8d23148f0b1420142e385c61c240e98c770fa2323c2aa8a46991f33d495a8cd298ef337495a83f31a01291e3e887b70f9a1d34490899b148e31c467b8c75a56a3352638c4f30a19291e6638cf91a2e291c68949a98e561ca4393871f0e12347468c8d0919d60cdc20d8d030aaa344427989a898db248492c4c6787b24b2a5ccc78f094640643c987270e521e3c39592bd085a1c7c4b88fd3093e120c23f812b0e1204fc06580c30522403c6368b99105a06747b69027253617d4227804f1a3231c403e4b9987e604ac0df81b70be617d40bc90d524062e642f3855518ce0f6c9654c719a3a33ac19b81d3044648c41784c6d81860fcc0b48f6d204e3f942fa844f1732254c0bc902b037a12b4634c82f1166134a633c3f3259a318e0b48fe4956f41b41f985870b1a41dc82b85f302d2060467d8cb910370f640cd8317080110b695e872b0f1e1ca439387930e3e1c242d48ab7085a206c4b8c1071fa5206e4b884031036319c1fb90ac90374aa440d80eb18c5319e0b683f3255125c60388971192a4aa41f9900e92e30a4495a82ad057e07c4807816d12e20b9c7fa497199de330c4b88ce2885b1ca43958ab7257a1e3c39387930e3e10b2631c0e91c41206e6478c6a885b16a4083859b0b4a1de440d8cd1084a10b422384e1001e3f4c06180cb192a31a46318c7521c2342a631c5ed18ce318a634d0bb1f5242a409882e718d1319e45b8831201e3db41f98131037d318e2f684d909a61f3c3da84a918c6319c87a80b705064122633cc7701da343a631cce919e20ab487a80b69037041c70f8f830bda3eac6348c6d18e231d41688c63216e3e6c20d85fd0bee402c85e84ad09a622c40ce807d03a6206a631cc69066e0fcc1738c6b08060ab415f829118ce318c0fe925922fe088a7d5c1311ed93e0e2f6906d20e63e0c1f985fd0bee41d483b844f095a134c45788b7110620c40dd81790302415c0af83590715387e0838c951fa5086610c886c992b05b480747e5809612c459987e52535323e64780ef19292ade2d2878f0e521c9c96490190ace2ada6d5c60116552ade38f87930e4e1e3c39592bd0b521c243bc8729156e04ac2f685fd0bee) (q (ReplayFast.packedGroup 6 0x10417d810a99c702ec6714cf78be233da175c41d05d613629b3c483092a1ac23b9c09b12ca05c43b953658dba4d2a9b1c853116d4d8600b802b03dd4d7e26480b685e70bcc0f8535d8e5e44e26dac3f31b694d6e28a85b6a4371d0c90d53598d9a344a9abc8b509a14d5646988ac96af12e45ab4ce3898611dc671535385f607c29a8c0b90165445e01c9116a48312ec920442988da10a296fc9d525bd43be13d90eea68712e408f5293889e4a4a932c06324c924963658924a663095c9a152b988ee4cc25c6c02f171949c625b9270a54b1f0495c52558e1a1d3223dc02f08f53de61a292548c07095c7bc440f881e180a451c40f1145473e19b92a4a2e30f1c8e745b9896e16e2870c3cd21c1010e0219170a4b30cdc92c5257879a495a89fc58f227d1496021852496872d0c20f534f899206541f280b69a1f02ec687522f874a48ba08ec34902394936395924ca69b1234357534b8f2a1aaa9a4c25921514d1e9a284d4a153129c8544b4b969607c29a2c2eb083d4b8e13d92e2a687129c12386dd007a3de431a81f30392072c2468479003a4d0633e868324ca194a99fc2d305aa094299ec3d7259545360b8914ca677046c0cf533987ee0a7a99bc79526494cd636586c0a667090404b4b1f80762c7a998c0bf220d47fe01e91fe99f3010467c47e38962102c16b82d50096113c01984d50fc622da006c80f00192e3616b82d1026203c24b2c17112c911ae2358b8ca65f014494d532d89561134449532b893e17f493a5329894e1e54992819b264f161c8d653258b1a05cc2db409181760242487c49f121d4c8e25086df09d543ee01e90faa6431304330531f88ee02fc370931d8bfa13ba98dc6530cf94c662589132a62f46a404a506d827e41b2238c03f08e2441a98ac4bf087d25264a488aca3af22bc456884b23ad4c4e262849aa623112488e4919915a43cc457884b12314c3e24580b0a61b20dc426511b8942446a975c0f90059166e2cd849a946f12b4975406d80da28da985c04b22a14c26261930788e61982982c171142d4c0e2fe84ec8f0b24444998784a603126c4f8c41513e14bfe2c69156a393059c8e4515382ce454a97ec6c918d331a448441d580ea001c0ea52fb897e1982022c04523654be603486e6a5ef12bc36484d4a5eb003c8d94ae988d218ec57452f38c662eb2978c4a508ae18cc21252ef8c66315a976c6a70b5d46ce25191b2a22f445c20f52eb8be2134a938c44b24e14ba623388aaa5cf12ec050513d88d6127401f913ca2cf06248b3409180ba29ac0488d0ea5cb09c4971c18921dd4b8606d815a80db104c0368bb08bc714fc2f152dfa29e1ea41ed83baa5bb1d6c3c252db8e361eaa96cc5c306d94b5e39880ff234542b607d90aca5ab0d043a5474f86821d3a967c521060d4b362b18102a59321e443052bd80e608a295cc70b0e954aa638b87aaa54b1c44176522f868a48863959138a3ff08e40f951cf8f661e8e3ab87a2a2d3448412751558e961e148a1c8e5124143be25e9169176938c625e8e30a1c31d7c3d150d5868e1cbc0f3830880a7014c02a8812a17b0f6420050bb86960c1a85cc8fb0d251dd613d8774a16f24fc41e50ad813a05da854c7950d5d25e64bd8979005902461f18090a0ef155c4d350758a4215ba4ddc03b1375271e40288de814f062c4e390ef014d41ce1d38402a0db00ec8ff9142a0af0294900829ea09f17b42f3504b853a0ce414f50478386442a7d5c7930e0d3e0e2c384c11f053e6e179823f03dd3e0e2fc85e69ca7244c1388e529ee312ec9524e8584da39de8898e53a4020a723b9c18f01b61dca728d20909b1344e028844d1a262422727c349060538e610d8e389c830c8c8e74e3983860a7442b884b049938de0e186c11ab60932719c8b512161af25efc4c517bd38c66d780a29c5314f46364e2580c6024a711d037115938862638b669c3f034403f881f110603c40a881a9070d37be249802c8307014c0c180a09bd704fc04b4dbb8e4a205a6d9cf7100ed2abe0078aae9b5f200c48586c29b5b1b046adc8531219354625f845f1a47018c22048e1897e2382405c80b01e13466258804b09aa344e90480789a1f01742784d01904a1f841284cfd868e0c0a67cc2fb03dd18fe31f862f0e0d33de25684d68ff709ec3fd4cf1890648ba677c2d3079621da676c1ff19d718043254ce9895e1b2426b4a25813a165c1b38a24973312dc5cc4ce38db612842754ae9893a2ba2668c4af09a9250e4a187a2998f07cc0f881cb05fa1c1a23ec35d08fa21c441187e102ad330e1f782a2992b17ec95c4c8f8dae135c634c8fb0d212f06019844f08392eb6236851d18ad2e6644c90f300ae49c4050852d24f1198624f8660962f129c24a86990b6d243e25f85fd11c3116c274489380a210da415c76d1f251fd631a86aa8dcf104c22b88e08a2701a4285c41311c110b628986e70a150db608a88bc86c701ac8aa435381160d4c0a24153897e13042a1411f8f361af2026c78f0e521c9c0268b99203101361b68153085a4af43c787290f261c7c026811f1eda403c05c8bc102560d8c25684b10956413c8ec904a86c717d464a83f318d206fa08fd027017e3db2026c04d162e0db40a9842d257a1e3c394871f07e605b40988893037e06dc2f98179023e12a43fa84b720420d8c86a882b0b0e) (ReplayFast.packedGroup 6 0x3f840a68ff1204e4ea47ff414d9ffe0174223803d04822ef404a8fcf02561b2c0b38fff1dee3bec068840b06c2106c283869111f2240c177912111a6217c88581c702990d8606880370816108c07986170c222044404807f10ba242c3f0814d896a09bc8fc910b10de1b04825814d000e07142c084310fbe0d82135c26b0992203c7ff90270322261413483dd1fe22c2c5e443dd84d613240c8898504d201742c98447274e203c80e8fff204e026c01e8241177a02547e78143027a12d401b8bcd084620cc307826307b92f36365841b21fe23e42fb93c2906700dc2c984230c1e0f740b98b850ed2009c1cb81f484d7111c9d3880f203a3ffc813805d08164094259826b1fc2323c7f880390c322f342bf81c326fa20ca5e6d0271fc240942bf805d191e3fc430c840b1799413e1fb85f30375323e2bf840b04822ef49dc8fce84d7203c81293a7203a409c55d8ff123d23fc47ff902704c209ac8058b0b0386186401c93a511f223f4890883704a2075c1ac82e723223f3a135c4b3161609aa419c833178a0a54903426b86e6070c30c8039028e3bdc77d840b179a4e942bc857b0afa23e447e9121106e05cc648825103ae09ac1ac8a0d05c21c740b083bd10fa03843c68793114e17fc3834abb9ffe01740388447007a09045de8093012a3f3c095814315131b2c2598ef71df6102c5d286450c8e2a24647900b1dee3bec55d4c8f84de12cc1f7816d053e215c42a885b23e6234c41786c30b9206da55dc58d04de1b2c205837302e6057c1ac91f90fc24484425887111f2241c2bd857d0d221a4c5ab86170f092a2659380ab2261203e9d38419089e203c145482da4fe22b20fcc23103f1203e22493a7088e4efc26489451fbe3ff481086d7099a3fbc8f48ffd0c3200e402e81c3274a23e447e88ff224220dc4178c91240e075c1348217052626145de81791f9a059c55d44cd8892111c02e803d04822ef404a8fcd0256059c20c844915123ff436b880f099a20b420d869111fe20bc647482d81a2059c079880d105a323e0df83f72045203e2248ffd01a2059c36b880f0bd222d4647480f883211245448691083603cc40788b3191f135c2fa9022928b11242648ffd20421b5c0c88593130a09a425789451fde46bc47c85e911a622d436184d70f32413a4a2c449204212bc134859303223ff436b805d0992111c20c840b013600f41208bbd012a3f340958143027a2a24647860f08360f7413189450d2623e447e89030bd24484406885f116a093414f93a309ad25161b984af0322051c2dd8779128a135c2f681732406152c2d94945915e22d4425887310ba242c1278759053e1b0c1e08a0d128a45c2647c4af0dae43fc64788f90bda4f0e46985e70f321b0a1eed09103e6058c01583dd041544d636b826f174a323c14e904b19da44d493153c18b1a16da9dfc449089e4e9c810901f1ffa1b5c67b88b510ba22bc2f884ad1ffa1b5c7798eef0816323c43986170c2215ec2be88e911e609bc5d28ced05394e9e9d393a0a75309bc9d44b1b82d20d748fc8b1b02a94ef60c0857f0b994eee2bf93b9a06247229dbc2a305de215a23ec16908f94ed61f7835d053e45a442a487b90f6201a9d9c0db02de4a129d8c58d02bd4ebe2a285b6a74f4e9c22393ada04e4eae2638fff1dee3bec0388069088219145d2906b20494ea664889af235d2e9613786cb081612e45d286c10af615f4483890d05de212c42f91af0d22442c825829d0c2e18440e29267044d4e9e6d693a0a74b186434853a1898e111c03484410ca2032c93b5393a39a126a93bc91b24ee494a6d6c447098e01a42208645272636b480186c90c324764348939b200136b60e184af0da209bc6d6910aa72b0bbc8d75393888e131c03484410ca21914205939520063fa436484af23b200f41209001012a17c40a184d7116a22b4485937f0d824e4c7ec5395888e131c03484410c8a4e848ec84af0da209bc9ca902aa743111c26380690882191436b93a123b212bc13793951fe54e8622384c700d21104322803d04820254835812b0dae4e8409f84af04de3f443608037120e243448582ef00fe212c42f88b521fe442c14f84d708364e8e00581b301e54e8636b84ad19ee4e7e45a890b273b09bc360539384d24e4a0acc19b02b200b29cdc8fb19ed4e664698854a72f234c47c53958d824d5467b5393964e26129c8d38f0b621e4c591538f8b6a16cc28f8b228ee716343b951918b1a46429c6c3f303754e2e04d805d007a24028c6c1ed23194e260f891bf059d42460099090a6a308dc17b81f0a19b01248668aaea3df01749a8406580ca47ba9c3c01b02c5120e24184950d5d4d2e0338b66962f1d0c3a28069088914fe25386ab162e1ac2094c2592695036603281930a7e036409d8128a70b1d0c22250dd894e43729c1c1790ba14d3623f934ca70312d49355345a68a28da9bfc4ad26fb15fc43740058262489c00280f0a6f71b743fa42f3846e0bca9bcc4c900ba02e48f841558afe06040aa510780ba02e401d9106a6ef0b6416d83bca6eb0b7c16d816096f7113c02081f103ee085c0139285021604ac281807d16f62f029b9c0b1031a2d9a9b8c44909a94236307908ca5131124944536f8992064405882a7016d4db600d80b0a28b2c8c8a2536b8f2a12840b9858d0bfa16d29b4c0db02de))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac02891ed1a2622bc45a88ad11623b5410b821f111e217444c819d1782107c935932f244e140c38c860f022204ac76492af05f63b941fe83ef1586312462283d10431093e11e80cb029a133412782eb1fd2447444888b1112a1f848b88ffd24ca494a175c23d049e3d840198edb1dae13340a6840b039e209425484c709923ff480080510be228dc9a286c905d622d445688b11166185c3088d1326fa140c4858899033a3f64449926b265e489c0ff87a109e6044409b8fc70d86088c9b4883d1ff22d4c48883c90efa15f43b14825839e08f41278f6100663b6c76b84cd0196053420586c9095e135445788b5115a22c4447890b113206745e0841f0a06183c30888250092019c034929b00f2489c7fe812b042e3f1c44987a1255e1b0c17b82691d9e2612412c4af09aa22d44858edb1dae02cc13486c10d8619143d0891d1ff91e8601984af09aa22bc447841f17821c64458819d115a2264689926b265e19242798111026e088c41e8b530f422442127c825099a08f40a68ce5049e3d7a672c6d7162d2096266814d104a093e01984af256e22bc45a88b1111e2174485819d1782107c38c8611049d323e263929c9073131c93b82111239093e4478bc110960bbc36b840b04de4cfc126824f273a21cc349904b053e48e4003875b07821cec27a929b11d204bc4034825839e133411e814d1d4e3a8c95b88ad113222d445784af0dae209441c44cd829a400c2668eb71fe9133611e8f6d0066400c0a6840b039e12bc36892b7115e22d4456888f1216107420f871920063c14784826f273a21bc361860109ea1d74829423d847a3bf411e814d1e16133476e4825911e447441244cd90663bd425586d726e222bc447911d1daa0bbc39f87430d22183c12084790cfd08f611e84cd1ffd056619383210392056258fc05d163d21264248c90951315fc86d93bc899b08f45448ff12736053488e84cd11292a2611e939b1512118c9d54a89807a0174544847921ed2a2611e901d1df24e6c02e807119ca409425989350256022c0468143027e3f3c6478a891fc1339611e939b029a017449a8241226a11e46cd819119c9366e2fb85870d96132405b92030bce09a42ab83e5050e4db4108860f0cfd33967e78fe102ce00dc01e8ef9015606548d481c90d9609bc5a193b51b363394307900b27430eb40fa4935807a11e449a539b847a409a9b6c691168623e40019317a242093206fc0df00591d2e8bf874aa5470b6416e81f4a51f159c2b085ae9da71b8c6274ba58db24ce211ecba5029a08f47fa90031d6f4adc408c8af0a5f212c823423d84822e94801814d256e22d448588af111e1b4440890210956017423c91351fa600dc20f860f1da5045e11e822f065901660678059025a14bc08b4ba5902205345d28ffd1d6e3fa488e8891116245c2932c269192145c625586c926e144d623c8bbc9d9f3b645938fd926fa46548004eb78d922e94120805d08f22ef47e3803710223ff42558edb1dae05342058ecf26e12e960a68ba509561b5c9b888af111e447445688991d6e22d20b7c16f02c142de348910b0c1e07040f981f505f6098a767c8af116a22b4447890b11324a3c20f85050a0e183c3088ecf0c8a3e9e21b84330d7a016493f875d0b8e29ca769cdad1d9f1b8c33e4eb780e220926d6c64527392f362fa85f120592e9636b8811029a2e9458b8fee979311e498b4ba5839e20447798eef00e2053495b88b51073217425788390be244d255dc1750b612096485884b081621cc137883922161b0c00385c708692046263805d029a20448018465088212bc36892b70c8a4e7a408c825029a2aec7f4911d23b2204258bc039161718645a14abba3b2131c02e8465088219144128071029a204488e8ed31d9e2e947f94825904a2aec4129003029a102c25786c9130222b49be8fd90be2104c9c5803d098e01742328241087e110404a86450ca2050c2a88e33164e357c2e4927e957747648004981895a17c42684825904a131c02e814d08c64764220902b0c8a12b451b88b512161b449ce4887804e07ba41dc2fb254501b604d817112ca036c085818d031e01b2412c14d104a22d495b48258dae17a401e8463098e1a44307824124ca466a0a6c14d104a20cc41d8eb708963d3241dc44f08923aca419c4c7162d20960a68efd0e8a1d0c223805d0886112477a480f90761a42266c0390c3217a4419869084d713240c8936d02c505360a684cd274209aa0a6c80f099a053444a85e9204e3ffc80e8825110e3fc458593a4928b059c4c048879ffe01c40e784b510731b2c485885d0bd209bc34986c30d820a7414f904b22e242dc9314825899a203c80e8fff204e053444a85e9104a3fc401c8619274a20ce3f08839240e0a54648482589663be402e84471576323c7f0480f888e4eb4266c419089e1334407828a904317d47d3480fa74213364078449029a224445888950bd240847fe86d719ee407c4a28fdf099a4e947f74811912222c440890010d9233da408c891116222542f486d719ee46bc7f9480f901e36b20a6c14d1df2203e22784491d4a3bc4209938b1e0e3b6476886d723b21864780939b21fd05369d3880f029a09aa3efc26f0d850f76443890283ab04c48e48825104220e40ce81d486c32c9c4b2426b9ed2112c80e414da74e203c80e902704d6) (ReplayFast.packedGroup 6 0x47bc02e80b90162518c36e91ef04d247d423c91d9220d47d601c81290c1e47d2a31c2830172066c08d945ea8c302e42318098a8bf091c8f1545d807247d2a2ac4c9098e123402e80b9048e1b749a4945b08f2441c04b9455015d516e02e80b9050602bc1ec82cca8b31064a26532b88ea4caaa26c4772899515e3c4878f0d3a4c02994c17522954a3e3ca84a7264a1564a29408f80ba02e426480b100ca026c2538587251e17dc994808f0a8e005c2f0849b0d0e3e4a987d35d24421aaa947c795094e017409e8561251e4ca498740ad891602b40b142c784ca42f416354558236066aa29c79527855146341867d0aae39145be544f85960b3412c8c66a89b343c14080b909864c8c8c982470dc2025c9ee84ef0ad22c4c2a893c69f571e347d54c17982e307aa25c4830b5d4f7639f87430dde1bec9ee544983a6295a64ccc991999511e3798688a88b48d48055443a886441e25382470dba504c05c8097220e0a041418b13235215a42b1870525962df4167867d0d4e16cc2d7858d02ed510e0578c6705992dee17d8b7aa883012c913543fa3fa0582a1ec3ad021150ee28a8500a87312f46d942378b0e294a116c237045a0cb2a1bc49f0b1a50d62909156a62b234c5ab445f80c6117c98a453f883e107430785030a7d50ce2f9879b1cf14e2612b9388a4bb12ac92e53898dba08ec31a938926f550c60b992df1a0d50be05f847526394fde25f93f6a85b2df433d5095894e14ac2db87892129037687e80dd247d50ae23984c10bf64912a14c4a7232225941ef888aa84f0d7490b488b82520dac44586870d51509624a85b6a81343cc44c9408821b04342b75423897636caa10c5fd16de198256fc5f915bd48fe678923ea0db11e4836541f8f2a129c358541d8dba4132939c6cd19a1062e25e857f031649ca3bec7950a7d0e2e3be835f0715506e165933d059d0fb69f4835d0b0605ec1f683869bd711e46f54bb197620d82a0cc49f221d505e1408283235144d60319134a7470b7c9d1541588ea13aa58fc0b9163d504e3a1873f0d01504623c9192a81f0b6416e81eea81b11d46f5540b88ea3252175c41f083a183c28182eaa8132e4435b85b885d7010412a82fb02ea0baaa02d21b2809463e86c918ea80f117425f84eaa25725948c8912b277d3ade1708eb6a60b036c9825405a47207d2a01c473265550063709306a7ff04448bc53fd8dc24bee23992faa7f71b849fcc0bd09864fe291cc2d924714fe624f9302a7ef11742735267a4ce088a9fac83b02564a4a9f9c25502e642445c253f186b2485a9f7c52d22f54fb62b385b2a7d7010426480b3003a019c0fa82f723294fa61ae93e784a2002c0a8438d8f020fcc1c653e582360512903c61919224c3490353e38d6a3842179c25505e525c61a08970a7c34a7448588b525ed4d569aa8b56a7bf095416453dd8c8619fa9edc6c70d2136ce0258db2905b20b497b53d9804e005408553d78f024f56363869296871b1c5a153d384aa4d4a9e8c8b125ed4f3e3648692a79b1b243484bb98eba2ee2934d26909a938962328e24a79718e439581f089db122424084eca79316bc521c51f14854f1e034843ea78b1ce439d86bca78716340b985b4a7670bec9d9440f838e103a9e0c05d017643da896c1710b1a44b2568c49f0bfa2b429dfc1712781145e24f85f90a2d43a600990e881eb002c0e080f4a77b05d42d9495382e2254a9dcc47921ed04de45f81372356088a9dac13f12694eb629081069073032c41c439587aa0e54445518789e61d648c3424f849e01da4dfc041137d4eae30087190c3e457c47653a7964e28129d2c3430e994e8e16c8108a6fb12cc9be53398daa4ce29cdc57d10dd4db62c68162a55f1c9c321529d895e1b0293bc13f1075499609f85210aed161606980d10b0948e61a2832ca1ef00f487b51ad80d2131c2209183a4a6084493b51718d7a1e6c81449319262058a894c6c9168520e6034883924a542de3bc85030b65414e4398906923b131c48e4ee5a5ae0c1c39585b29dbb1cfc2ba4ecf89724df21f6c8e907da201a750c41f22521a5210cc18104312c5e3658a2e94b714bc3f8423d8302296c8e440f382da03ca10cc169036d053610c814d097212d481291cb2039053610c823d019605348128fff204e1b2c81486e307ee1e6c6218c5f16170f6c8a7498588c23b4a0a6c219029a409c7ff86cb162e3fc411e8f6900662c2c44a88970bd21f843fc8ea11f9e01044c28079042e42da750c985244d2c2e10c814d204e3ffc3658b171fe208f47b480330816107c20e86170c2226148e5901d16163a8275bc07700f204ac10b92ae9d433bdc77d85f71d421fc43f78899270214b42798c71240622e40c889111fc2160c4394ea19f9e01042dd8fff204e1b2c03b8079025e085c8bc938111360bbc42590b6961717dc91387ef11321fdc485858709924e0429685e10f321f7a4c2c04900a241ac80e45198a32261241dc521107501b6020806c91531b2458545858b0a22a26cdc5390e0d33960c0857f0b9d285e0b4835d02a9261606e913e904b33bc46747a180a2285a3b1c02b0396126c3b386888e6b13cc8c18c70899b161c3bc91ac87a30fbc51742eb8216009c0fb424f81ce1f6210cc23d029a032c1278319064a1cd439f874110663aa47858edd1d423bd401986d72496)) (q (ReplayFast.packedGroup 6 0x3dba5d0d3cd173b183c5d644f988da4bba0accfed02b213e4028880d089a3f2c0988077163f067445889afa4e6406a406cf49001913e60328f6486bf17d436684d686b7014480a86c9244e48246684113a0361e6c80b40d38ea650b2006c00d202a11c404d88a3019e05d481382590f2a4ddc06640cfa04e03948058efb1dee01442258039096a10340e180cf083e517488b8895111a09e413a821d0fc222643ec886f242e4e040a784f90226035a067c6dd01ca3bec77b844b007212d4206860f0c361854a148fe106ba485c42687e1112221c48c4841c819b1e540ba8259094e1b749b2934909064d343138631092616dc28d90dc801b405423888a3204e00343ca825901363f3c77c86dd26ca4d249a686270c62124c86e81c300a2112c01c840d019a3f8406887d90fde489a066c795094e1454992400d9f9e103401c80512016070c098800d01a23f842c686dd05ce05b477c8efb1dee129c22584b52232183c30d8615019a2134427819d101a2274442807b01ee224c10b85030c8a19f433d8565205216bc1f9877925850336173921719220d641ad835f04ea0332006c00d01e1033603280cd01a6033c0b188e9031a063c40390d9065e08741818145190123ee4418388914701947b4483786ba423a238c47127f63fc2238d3fb08e212d403288371ed1222e62f92a1180d21260058252906f112c88e888d1132224c88e88950bd2186489b884888e34fec80a43dd871a0f7434b413d8682088a05cd101283d0196a0880b900ba11c409e80651dd904f609e809b00ba20dc01fc411007e240241bc0651dd104f658f813c812311d4048469591f21a42219c5f509ad0ba653c81d3152108ce0bb8c9881e300d40b682e701e104f611980b900ba11c4a268065202a1b242578fed1f96091c23c8093012e004c0a1813d26f22d9c80b848b098e17c4809840d27763f74219901b0f360ba442787e11096236445a890713021b0c35e826908624e0c057443381720174238806504663fb47e5900702da0b9c80d840fa7ae0f741c642e982e6090e9f88160846702e402e847100ca08cc80c41d785ce075a119c2470dba516c05c805d08f2025c8d48281182d05667e580351fd9026647d93cc811f026c141820a80cb2c7c12180650832513422391931da23b5405c888b24a6505c04c4065a8b2090c03294111fe10196047806501720174123914680cb090c05c8015007a3b547688fc502b209a414182e91fe6132403293790466478a174c6c9130222d44858b571fed05667688ed50d9212bc205805d017202cc92980af09923fbc7f993bb13023f5c45a88ad031e06344858899046611e404b91a9042a191435e84330b8e49fa047c08f0486409c7fa8f071fa63c2c5d09417007a2e848c984af011e3c2c783840b00ba02e404d80b3015e1224264902b0ace15840a18b6f277605645938fe484871064a268242858f00e49034243848e073c04784190172103c22380970286090c26491d9264647bc224828105064f7497642438172103c2238097028604f402e8093002a004c047840b04863bdc77e8ef91df640947e7902716ce12e424593bb1fc2505c0e18619097200e40e7808f0816017405c80af058e2c9c1b98173042a0584322835904a221343f09121106e228c43888f903ae15ec2be86910d2a0ba436387848487103c22480b9088e025c0a1813d039e023c20c93dd1c4218641218269192226bc9e642438172103c2238097027a050c2248419039e023c9ee8e210c3212bc02e80930026102c0599253015e122c121901f058e070c9dd93cd1fbe23e40b9912117393886047805d01723c1c7109020881f023c05c840f099247bc13482810506073c20c847927ba025c8d488491e0d103e04790411dee3bec8128fcf204e447444a87e10bd2223430c84b90072102c0e18849273621bc128913722322d0c750857b06fa103c1748784a083073c0478419017211e49ee8097221204f40a1808f00ba02e44548f0716ce131c8208fd2915300e44545041895e023c2058f07205640842f893bb1fca512c1409040a897023c205805d017202bc59382150c8a510c26888af116a22b4439890b11321af42e38432a8871b349c4c6c9205d4dce7668ecb06594c8e77a8ef126f14bb677c91a8a3eb207c46b85cea20f4094166c4b92775023e58f80b9011e111c16684c32645305ea2780ae859b023c223805d0172129c16691ef01620a0414191071066091c2859461278e110409e91a90aa2152c326819b1df21b74a28858d25da305a883c281094e111c05c82470dba504c8838097162609643ca85690ac6512a166c08f088e123426386dd2692441c05c805d015e111c12386dd012e0b349a48c6691173fc42248fee84873f3c2248fcc811f02e404784c308ea4c8a047c0b92712023a056c79b1fed023e047805d017202b476a8ed111164dcc12180b923c7050c8f1488b891a131c02e80b9048e1b7423c93492886025a056c0ad23de0a0c14082690172091c36e8479012e504c8d4870528a2183ca2e40ad811e1b74123945b094e01748fa826905025174307921b111602b400982df179147d624686dd2692091ca2d80b9059a11e49658096811f102c05c809b28aa47bc140828323ea3f5c7e28ff11daa3b4425791a927763fcc03291a70466025c0478176a3eb) (q (ReplayFast.packedGroup 6 0x22b4997841f257e06d43078eb7070d05562bf903102a90bde020809b01b625948c8817107be0b6c1b586f90de214844df912b02160d84240806706090bce164902704ae3fc420c8db0859301ec072868b04ca071c805817f05923f840bdc1c7081a12d423e8efb1dee112c17988950bd205ea179c03305cb107c20e86170c224622164c0410136036c4b2919102e202a41ef836b0de21484895810b09020bdc18241c78066112c25a840d0d9244a497b86170c2222bc45a88ad05de212c44791f3121622649e7933f17824f148c3938082ff112c019807b096a103477e8ef9201608ec0ac8fe108fa15fc81284c902fe09a405a93eb0c1e2d0c814417f86ba45a447c817ba7ae40a20accef91dfa010406d896502e20634290912b021611fc17b934b06c104b602889092412489a07bc61b0c2a4622079d21726c628da070c80d214101ee09680651ed23f3c01780510262056431d9015089601ec3078bda81a70384a1d407b825a01947b481590c764054225823b1f9e04c477c8efd00f605940b6816720163f8412a82f301ee4fcc0c8818d20524b7c81281450f36328203dc42f02b2034c096863b202a01947b4844b204e3f3c017805102623bec77b84b5081a01ec12a900b059213242c385f707163f840bb847d06ba160c2c080f311364e0429685e1240640a41f38ae50f02412467940f386ba034403f881f1c3e1f6c07981510e3a0b940e281c702fe05ec595438b89924dbc0c8801b12610b26096815900f60954805842f01a6409c81290290d8e17cc3cd83f30f024f5c3eb88d511fd01ee03d8159025a18ec80a80651ed2112c11d80511f9e04c40f89091059213242c385f70716103c0bb81911261103e632838d86923b921c5c23b03e20b840328f69005e04c477c8efd01ee3f84068880b244d0b2611d81f105c210bc06990271f9e3be477e84b5081a40949dd8fe101ee402c207902881ef163411d909103e22abc0b98b2702c22dac140838f0cba0b2203dc42f02b2034c096863b202a01947b4844b204e3f3c017805102623bec77b81cf096a0a4481480f704aa2d0c80586170c220fcc9eb88f911fa23fc44c819d11222214449938100f610741c6838b0c9213cc1e9c33324cd03de0968159047640a421780d30c7640540328f690896409c7e7802f00a204c40f882e107a6402c17985390bee489c3f887ef00fe226407b93810a0614b42b793e5240514e681484b5081a40949dd879b28623f821e9c78119a6321c9268dd88713111c597435b891a17dc29c886281a708ec06941378476095c31a86dd26f64d940f886830f1e42ea096c35b02b2019409b8f5b173a3db4364803700ca3a9c751823b0892073c25a840d05224bdc45788b5115a22dc1778883111e242c4718831083a107c28385050c1e184463486450c923dbc2fa8e2f025a09549eb8f62825b01947538ea3155e07c45b582e1163e3d8c0b683f30f0206ec0df83890fae0f4c09681330ebe2caa58fc0651d4a3aa41798b271eba4eec7b584c9163e46546624b2785e62c9c9f94e2f8d9219ec33e85650ad6154c6ca8ca51d0649fc112812d107a44ec488857d0a6531a644c86c9096a10347d3413786b611240ac81cf052201440198b9d18d21b2497b8d13115e22b4458888f113206745e0841f265a4e04913932f0e32192409b8c70973b08ec21780d384ae18d436e937b094e4d940f893cb237e180c18382c90d0a034a58fc4c923e10d6e0ac835b00ca18ec7b2435b82b2113458f863b20320d6c7e54b1f889a014411d82570c6a1b740f8921b05b22e747e58b1f244d2e864588908973b095c5ce463b8c762eb20acc15917423fc425a806508923d7c7e28051244e0674458835f1fed2e860ac8419174236c677e800c974305645d0844900ca22a47b68c6980a2112425a8fd3244e0674458835f205d2e8636e8449007210bc0328c691eb63dbc3669273115e223c20f860f02522e847b182e707e636c461a82b91c4d31a636e8449007231a47ea85f50d9a49cc9ac88af115a388410b888f11321d4c3a8841f265a0c2430781d30c8a38bc2b2867c9c43014422488af115a22c44478899033a107c99680790c1e191410b867a98d3014422492270fe21fbc0ce884b113222c499690411211090e253945282b305641218ff100ca3d7c22680511f8a04c40178077033a4f446344b9d9ee613e2121c159048638845ce844d00a231a491392f31fa531a6226819d116249cc28e84f9205d2e763648b9d18d1410635b8c909c43090c0ac84b51f9e04c4646c46d1f9e3be477e84a30a3a2eb427c84270c1e18dc314902700262c8c81486c707ba402c64090250f3617cc6688fe102e64c940b089a51f5627541cf85010aa23232668c181239215fc8fa43dd82da0b9c3c083dc97430c2c3978ba0982f004c89f4ba1a2e60c2c18183470cf61bcc18a86528487056445192f300ca3d6c7b6840d096a128c5d08f630a3a32641218c1699334c9c9928f6b27763d7260bc6c90ef24f3c7b785e90bea4d5a121c51d17423d8c7528ea90946111c62b84270c1e18dc3148013279a2c8c47c90f1224232047b58c17239205941218f5c99034c9c89f8faa982f3dac8e48f5d02e64c940b089d51ede0e7c3cd8ce09743305c97b88af05de2e8260bc51d05ce05b42238c570c1e4f3447f8885071a) (ReplayFast.packedGroup 6 0x12bc03e84d5116a242c2578069123a472c32281130d7901f603484c7095e111c22086452396405c67b81131c65013e03486c9095e113c26a88b51216013c48e91cb0c8a01f2066d36f032242440ae407d9fa2047c7ea404f8066113c36484af09aa22bc447841f0c22185c5e08503116a242c45688a9081601a4282886f009e24748e586451fe602b435e404f826222d448593c511620674457807f05de0a4434987790eb200140b2816d0b66013c12a84c708c24f1c2a88c86809f01a476f87850bee247480686450f3638ca002d227009e04c403e8005171a0f4a03dc00d203a03347f890150c3201a448e91cb0c8a409403d8691097223e44699170819b01947b4901508163f3c098800d203a033406980d71fc2472c88340d7801a40740b984c704aa11848e593c7190e409481492df0aa250ca069c069098e102c77c8efd0476111c9e384410a5a14f4322865100f6409481484b90f3617cc54486bd1fc2241c59382ef153d033e29d80d2819b402c006901d08c201a426384410c8a472c812807b20524f5c9cb934280f71b1c814400d819e003421780650516026c032842f00f6003406b80d901c21b7425a8ea91d4a3d947af80cd00723d8c7b785f50d9a1344457884b111e107c3079429284e3d72070c4a70dba010411d82570c0618d490d937b281e123424984950d0a07cc84893cb21ba072428d85010ca62c3a06cc0d900ca3db206cc42f00ca036414580651eca22a47af40d981b201947b1842f00ca0a2c0328f651d4e3a8c11d80410d9212d420680e11eba05a41ae847d26e2160445788ad05de207c425888322d24f34128827504f2183c30b8611038225041f640e18d9201944a98f6b130222bc17793d71edd035e00688a2811f026c0bf400d819e023c03d800d01ae026c7768ee9019a129c803844d01c23fb4803844d0a4244b47ee835d242e1f8445a89ae81c31b7412b937b047618d43bc81f12852406c1708fdd07e649cc1ae816911f622ba06bd0191dce3bac07280e1200e035c06c8fec81af113497b88ad11324e0445784b5081a21cc27b932d0c9222c40ce884b0d92014401881c31922485c68980770fb209e410e812f029e035a06ac04104aa08ec17d80d481c3113497b88af05de4f5c80d40dd891616da06cc17505f60954020852104760356085802719f1023e006808f01c2033e8d8807a811f003403d921920290036047844b00f612d4206800d019e09640198175094e1e5429f888d112221bc458857908aa4afa067c0cf0896035444888b124e64bdc81740d59782112c019841f0e32039425a840d038e3fd47828f090386037430a8fe5231247cc5e2889b115e4cb435b84d4819f0954028817516f6183c9fa400d883201ec04780cf1dfa00347f840cf8066112c17588970ff200cc225805100ee04ac41d408f80f60354067808f089610bc03280f301b23b8c36e90110d9a375206cc07b019e035404780f3060a039404d80d90992129c290932702f6326c188831b1d963c34200835d1b69036606c80330896014425a840d07150366019844b1fc61b742f89345146e103c30788b51c420fa435588e30e8e1de406c8fe681e7039407981c7201d03ce019844b01ca12d420681c71fea3c1478480dd1fca0d7490b884d0fc222444388bc101ee107a06ed19112a60d64079902a811f0104072842f00ca071c047900f04761b7431a84a70d5a07cc771868503924c6a047c04102aa014422581590136023c06e817f899205ee2c385f7129605fa0aac23b281d0376253844b096a1034290817b02d20d740aa8f031e021b749bd863519361e3c81680dd0bea1b3471d854d1c7d05ee019844b1fc617c451b86dd26f622d4710877911c63f9c3a383f301b31e6c3ea408f81ca12d4028844b02b2071c0208033081a026c7838fe51e1605a41ae81550476148481584c90b0e03642fb818d090205ec264804126a207cc55790910392023c8cb418d847616bc3b181f302f7183c20f8891116249cc8174159808200cc4b29191031a0c141ef82db06d61be4378822d02b24bdc45788b1111e06749824159a3220b6c4a980db20564d1429089bf0c1e0d840e48b4a819f056420c807b1fe211c4067415982f6402c03d81591552056480584b5081a026c8138efd1df23f841ae8155204a13240bfc587094e148428c93270f1e27d20acc2c902b105ee03d817f05923f84805807b01ca05ea164cef91dfa010404d80db12ca02a4290912b128e12040a08bb081ab112c03d840d085e019416482f305ee099418280d51dc63f6c36e90110bea1b349398e75115a17dc767900c81ab12d42258265060a00cc02880e5081a03541c382bd05720e2c207c033089601447eb8fe3268a28dc4588e21033a45cc7f380790d9a0fcc0e98e2681ab00cc225805101ca103404d85bb099214e41ae80d50b0e129c76a8ed1081d14e62c384a71d963b34207d4570a424c9a1c3c0330896014425a840d070e0e2e0b4835d02aa3fcc06ac1c3242e2134448889d0fba2f0420f938101aa1c648bc43878066112c0288fd71fc61b749a28a37116238840ce91731fce01e436681d318690c16253852122590bde22584b5081a095c17b8fe5201e05a41ae852102aa40ac2fb830521e2448444c82512702002c296815102f2480a182c033089601443f78881111a)))) (q (q (ReplayFast.packedGroup 6 0x2b0a027ced9009e039c0898ec082df4bd4373414f85b60b7c9b64135838600d601a81d68227044c258831b063e0b6c16f8f071d9605fc09a8165232216340b981631dc2067c0a790f302dd053e2658829115a063445091d91dd23bc40a79370831b3b1c188831f05b60b640618ea5028a04c45f381b706ea2f92089c31b063e051c0cb817d09960b6c0898ee1038e0d740618c0082f722b4674411386360c7c0a3819702fa12c426582db02f6044c0618ea512aa3004599814b23ed044e0b381131d8d05ee0bd831b063e051c0cb817d043a32c20bdc31b063e051c0cb81751d8e08740bd818c843b05f412a90ef1da106360be84b1141234f49dd85a90b4e168c9938f0081cf013c76c831b063e0b6c16c80e7028e065c76084b102fa06340e382590f2a0ef41db816507d23c342fa81bb226620a20e3c14705b63b841ae81691966044c0bb418d9d8205f418d831f028e065c26582db018630041ae818d1dc1063e2678d3e820f05d4083418d84b22ff20bfc17905b60b7c7608ecb0312058c2c98f0082df2ccc8f3818d1de104d618d831f05b60b7c0ad91fd26e9039e027813506360c7c16d82df02de16340b18179033e039c7748ec106360c7414780e509960c4418f827b1142030c0a28ea502622f8a073c68b02fe3bc476084b104f60294073818da3b23a920bfcec10892479c87988ad254e05ee2fa8f0c82df0c7418d8311063e4dca09ac31d06360c4418f82db1d8e46449b940e78066113c205804b0ffa1ffc447819d1782107c94d92870a0e039c09a923682b31f845da414f8da63c32083c79526ed013e0278ed90996041c0a7415589960012083d1cb1e01013e76c810706360c7c2dd819b1d960604265814f0b761c0418d804f08de3c343cd86cd1ad5041e0838ed8829f0034778410780ca0b6c16f91910b1a041c0b1816502f2053c03284cb1d4a113c774851d09f20014783414f8be23b1c7528131037220bc4598a368227148408941418b2609aa01fc05d007d047e0b98106822700ec09f93a2820f16349ba40f7876207c203dc4a721fa1e3c355406d8c624372002c00d00ca001403d806d020e03dc36484af115614a45ca84a3088e183c26a88af05de133434740f79ece1b242579013089e00cc45484d51fde22bc11d82ef111e107c30793d301ed041e036807b000a003480f810720261b2467b88ad11a222bc17785f1095e14a45ca84a30c1e1a3c3bc93bf1fbe06042bf85cf0f36408a083c0651ece1b2467b88af111e0bbc456840b089e22a45e08ecf1fde140c7ef936901ef4024056d3d7204501f618a8321080101b60028b7300d241ac002807b015a01947b585f1095e3d942058f6b1d4a01a426388330d16247423085210c9a19449e3852d0a762a247ae817123220d8403681411ebe041c30c82f505f20d147b7807d1ec502b600280ad00f50386004927e815b038445a890b00d21b24257891d0c8a1af408986c9116a242c034891d0c8a12bc35e8521115e223c41980e50816113c0198bc11152107c3088617023e03dc0b8858d26ea01b40568ff2823f12bc36488b512164f14456937f24fe3bfc8c440f79fc603ce3cd8fe681c31b2467b92f7089e405a03dc00d203a00145b9807a81af036c1b3816e80f7001480a840b00d2131c8358461204a4f1c25c852d00f6035c7f0407b80f62a2206bc521098e11849e3853b0a8201a448e864d0ca2405477c88330d1605c44b2919106c201b40c781411fe2041c30c82f524720be4814900b00fb190c38383f30f021dac72e404f81c2246a002c00d00ca013c7b3804f00fa001400680d70d9212bc251851d264e1de481190b906bd035e027800d000a01f47e6901f0d9233dc457881f23923f7c177851d0b1a03cc0b2846d01ad03ce7e686c919ee22bc40f91c91fbe22dc41882ef0be204c40df858d0a3a11b406b902302e60fcc804404f800a01a4373804f00fa001403484c70d9212bc0328457088219140798f8119ee38cc3cd8f8481e71b2425780651ed6131c22b93c70a7601a42208833013614745978c571ebe1814307851d09463a9420886370caa3dbc59187070f360f7492d87670eda2f4c64c8f62809f01a400286e7009d03861588a04809f013c03e800500d2131c36484af08ae11043228fd119ee38cc3cd8fd4809f01a400286e7009d036637f9212809f001403e8131009d035e25185b7168e315a027c4c708b24f1c03484411066019404d85410d9210640278bad0a3a17b42a8854f0caa19646518ce9195a26dc64188ad0e1e49fc1a0874d09ea292a027c64d009d034e9d785b480fb01947b48fcf026201f2066c72f0e0d01f6002800d203a01a43739025097218ec6468ff080f717cc814404f8a7610442518bad0a3a18dc32b8439028a0c4459187070ece16ba002c07b001a00140328f67009e019403486c9095e135445a890b123a472c3228f6b023e3dba027c0650d9212bc22391cb1ed633dc03291cb1ed601a426384410c8a38cc3cd8f6e800b01ec006804f20261b2425782910816113c01988a909aa3bcc77a8fcd1de23fbc45788b5116204c411d888f1216067403b8bc1083e012428385050c1e18444398579000a05940b6816720123f7c59380cd20460a04898901f0c8a4d0a002c6c9095e1354458819d115e01fc17780050eb24f3a027c04f0d92) (q (ReplayFast.packedGroup 6 0x31dc68085571c8a063c63392cb24060f6c6598dd3034e34da680d2d7102e504c1a4830701f244e416c86830d0218ac59185b10902326410680691625063ea108e4518ce4b2c90183db1966063c0d38ded1a02403c1e9900a9a0305a41458fdd08963f7a0c7c18f201e402c80892350da6358a0c7caa9031e34f2659ccb3001a00148694c778ad2154434186811c8a4b2c3158c76998f0d2409f830687db0d2418380f9102e44e496b82d904ae129c6638cf10b624b2c2a8850107d9331e31792cb064a2c8c663908299f718d43414cf9868204542e589e6996f33046658cdd03fa32da679cd2b0f9a347a663c5512129065e1ec8196998b14043bb87068e971d041ed923884430d043a5822084230f5c3a182112471065e0cb8213a87e056a106c20d0426081a65fc3d5259532de09e870b22fe1d22659ccb3196e34442e58d20996f17142e18d16996732e465b85c1197d328e2aa84410a8532668c6935c840f03f49754203840e080a646c67309dd2dae2058b6a94df128436d8a6e991343cc43780a10af249e2643c189284532162969380990702f4261911a923312c448c927c98d704ac2ba4c6984f638c2269c4b1111a224487988991162479c95585c309a531960f083468407080c0164c478eda1e9261bc2411bd5218e2fb858710c5294e2fb85870a7a142c5298c6d00d6458a61ad0071f6a3f6c80484b102fa4dc490691e69867121491547838e2247443c18920982b207c42593e898030d7450b81c31a011bf637886fd0c852f9e6b48d4d0d7235b25f2c5d703352a5e2618a9709e12f6e13d8d4f1a921ad46a54bd3a3ce483492e4bc58f121a643c7930082f749fc0bd4bb18b26294a5cec60f01330264674483b80a220ea5c6c5f90982139a5bdc50322a5218e209853d09361a1c4314b6b89624eea5a3c51f264d2d0e0ca8470965f025c049806123510d1e1a3922096570d2c9674b2787b2067a58fc1e122e52c3e26184e69603350470085cb1bcd2aee55d8de51a7a172c6f84abb957634ec2e08d449577170c2e28de88b4f1b9c74c85a71cc52ade51b920d22a118b6208862d21b92a7e8a8920d19ed20760c0881c8dcf1e6437345838f72160a0c2c40d26f901660c28058924b12f44924a4b81b64712178c71d05e1165624f8c94819f16540674a3f88ee4f02504c25726f528061a092a493eb00fc7ab49bb8426369a4dbc4b91c6526be9518cc6930311848fd4959892a47324aac76d093524de0c484bb126d254e29689498bfa41d24a0c2632795029e13d80a6926305f447e491d88c626ea47fc4b10da206244a48cf691fb12c4025920f257d23ee37080bd283120768e485f102ce04c440e48d58d924a72459c4b92669228e22d8512910b36b41794883825624d2440c06321ed21c623c93328c4f00c410d807880db189c036485389aa4824893484d89621b5c48c84d4907712ac2268ab6904f0fdc808480d891a1aa2405c4bd126d1f8605e84f08fb7127c2fe858d0a3a16bc23384250e4e104404e86610ece45d23ecc26f26711f564ac92aa8f0b4e840f94015803a005404947638b4e3a643acc5a70eb11b9e3b18e990b4e1b9a3b1c7b50f7a1ebc73247598f923a7a2d3c7cf0f72169a373c7b50f5a39822d3c7c51d39160e3d687b71cb1160680980571f6d14fe05d932a81af165c06b4539a6ba1aa2294c4470ae5093e017824e8a470534062451b8b26027420993128a3343b412944f98a46496a26cc5f9157513463659056899b06442f3447d8da212bc26b447180ba4d7a22ac17d23cd103e0878cef19110ff61769231044d0bc619a80ed05e10fb6192831b21f90f8e1f183ed1cae1ef474a43ed8f761f4c73343e38f9e1f343da8e5a87bf010417d81f687a71b4c808438b8da2474c90684d8870f02cc1f180b0822f00f48b7809481bf00f40f98347022e017c06f412389fe048c071436b80964b9a0abc82710a6055a1b0c03f1e8d0c16911932c85f30f6c17bc3d50eed0bce03484c708810b76258804b222104b616e82d9008207d2089c44f256e4834489404f80ca053201fc04f05220c7418d828705e6013c148811309960534774812d013600fa096c1131e0e013c36b829109960bcc0a68ee901963a949298ef125fa1134307812d172a3b1a179c04f04de0bca0bfcec102fa05fa179c04f05220c7418d82850996031c1888405184e013c1fb8f0c85d70224041802c856328fc0dd4113809e0a4418d8311080a3c34175811305620b6c16c8795077205d4763826f07ee17d45d28e051c12216c2d1882f1c0e03b40df42eb86360c44089804f05220b6c16c81650f2a10141dc42b1863a013c148831b050d08ce86f86808227013c77083ef052208cc12e831b06220ff426582dd05b20bcc01e82eb018e0ac408942f3809e3b841f7829104660c6c18883fd0996032c08986a318861b4402742eb809e0fbc16e82db05b200f49c58acf15ea0df459882b18d4e4772119cee10996013c148831b06220ff416e82d905be0fbc1588c1514fe032c063805d005a00ec119814f015609bc6cc42c984b618d458042b181362802147c91504da0872140c26d249109ae353864284a30fbc53f422d82ce3c9a10ed0ed1921075e226812c838f071c0d581a319f5071e64b81a718d506360d58c8482270b6c16c8c33186e0df462340e7a402) (ReplayFast.packedGroup 6 0x35cc6bf8d7522762fea0e6c083040e048404283a50746157406e8349039a101402e83d7016d073624f8083010a0e8409080c7040e12041d283a30aba40e41a4813f0ace15a42a889f9080a0c2419083db0dea1bcc07181cd05d60d4e0638c2117fa306c6128c0b19f23062117c3d917e22c9a0edc58d0b12038a0e4c349027e159c55d4121810a020c3be834905b205142b382fb0ad217f4090919b05b20d240428083074a0e8c2ae8567028a03e417d8b950ad215443d385f7071e048417f83d30efa0fe433f93dd229e48e4106864f09223312090ca3b07f20b048728678810702141d183a5069216cc07f8145010a0e8c1d285b3023a0e8401e808301bf08bc0e44083810a0e8c1d285b3023a00f407f83a10a2a158c2b080df092e12442c6858b01c6020c1f640df810a0e8c1d285b3069203fc2b085630a2a14742a5874b023a1df41d0838f05b216d423f84870902121424f85e10eee076c0b0815f0036009c84883d9033e10fc8ff80df06a604840a68f4b1e923d142f88c5883b700f404283a101c6076c1f6c3ed135d076e2408487010700f404181da97eb2abc4f980b722b51df604283a107460e949b3877d094e15742da4bf180ca10125a7c0c7010202da55dc9f3061127e612089f3955e43da4f1c48109261ac21b2c3cb06c927461bf92dc8e9f248c3a740af80ba02ba4e5c70f0e2a34aa4aec93f21c1253e8bf892d868207f41134919a0163e5c22690b48df346ac1134085810a100a340c58d0b5d15561ec93b081bb11fc06e438d811619fa180c5f112310ace2f78918841f1bcc0e6420787b2066a0eec3d7041e48e2042c085245e0acc5a741a78f861edc697418f8f8634a20adc7c119e502160ad81a7031e1d1c0e780f90566021414892d704760e343408301040e07742aa4681855a0abc108867b129e46320adc23b031e1d1c0e782b3010a0a4496b8681155e0ae40ad4681a67a0d248f0818f039e0acc042829125ae15521c6c9cd13ca0e34387821112e207fc4f945559982335409e8cca871b274c4e6813d13c9063e0d382b3010a063c96b83490ad6342c1c687191a4a478466e438d856602140c7856b0ace34742aa8d15071a1d2c69685c125ae342c07292cb07b24b4465e438d86424b2a180c9e313f2272c09e89d085670acc07d8176856732fc0d380fb18ce4b820d3c18f069225720adc2a5125902160b28085034e0b1465f8681031e19a4633815b05662e5437086dd0cba0abc96b834925962aa41ed83010b662dbc39592210f2e02d4557858b0bce1554222838d157618ae0b48fe2871b1b1461a42b38ace0e320add2e102b6424472741c9839207ca0d3c3490d020acc9ae872f034e0c0437c863502ca4b5c3cb85b28bcb120424885b0834f0d2434082b30e5e0c1c9ae862b03be02140d38165031e4b5c16c8b230bca0b2c1eb9239041e081c24092328bcb0b641a4868105664d74315872f16460c1c65f919101f2073c0c786350cda183c04281a702ca111c14892d7055a02342b3855508e611842d985b10a02030c554877909021c1c8c687650152179445d8bf118c61b2426a88af05de1a5a5f8d011288a403c3698df91d02385409e8d948d0305940c792d704760d1c9f642b3831e0acc2b5867a856702140c78211059611cc1a4818f011a159c042816525ae2dbc2d9922101862abc63380b6810b1a04240847f05760a9415982b9034e05940c792d706920c042d9838d244203f40f481dd040e02142b584610cf60834a02806f07b202d2340c68102ca2d3e0c792d727d9257623c81448d0305941a492210602095c39592d7169e16c2180c567031d069e0c78567092e121c96b81650b61063e96b818f091e00642438497215a069c15f82c50b62504c2b492cb06424b1458941a7831e4b5c24390ad092e16c40c792d7090e42b40d38497069216dc91085690d01069e15d895c831f063c15d82af06920c0489c8817058a073c160829125ae319c5f8856917de30740d38bfc97e3302c6088c21027a30625f6c1fd12e124b65f68bf517e22fe409ec1fd027a0d04387892c88771cfc1f6c7430cfd0c06397818f05820aec16283490602393c55790fb02890c0639792d718ae1c9439586f30e12063c16082af05760b143628cbf01ca03f407d83012322319c965832107b607345f786e10cfe2aa432984131c4a494c1038a53009210ec5fb8c07201a0fb42278f6287db2a7c82243d3890a50920c7ccbf25ae0b640c786ef0e561c9439783ed1c9e03ec8c883d30d060afc1598bee87a716cc34184cf057e0acc1ec83db0d5650842fb8551155230946028c0707a6403a603cc2306fe304a602cc051bf60dfc6de4c05a01a40446018d690b963a22601c7ad1bf12aa6554900a97f7172c1b64bf79a6e373c6ed92d31ba1133e86c868287db063c397872506021a041a98682831f0d2489c83ed031e1a042ab8569099d1a0611d86830d0207a410882ca899f32fc1a4913925ae205c5b785b30476508418388ab2322039463392cb0f2e0f6c1eb858b283617840f48bf7099e2fec0d38c0297f739cc7358d5f1cde39e438c92d2899f133c5fd94450be22aa25fdcc5d18aa172c60244cfa01a2aa42678c53202d133e26781a7180d2fde5fb8bfb0d722fc20c7c349227208ec96b8817198e50841f68307115632fc8c882b90186))) (q (ReplayFast.packedGroup 6 0x2bc84182431d9902be80c8fe5011300dc21182131b1e43a2043c06101020d24042822f05f6035c04183a3071e0e94202832507b6021c2d984fd0aaa038a043c1ed03be02240438a7680c3021406b848707420e8c1c783a506e601841ed85b30a960372030c349015e02141d1822f02460bec04181ed0c9e035c1c783a505b20184109801b277101862d9856101262cbc030820c824702141d083a317de0d24042822f0246020c0f681df0c9e035c24383a107460e94040813d010e056c4e7918c82b712042da413d871e051c17d81cf07460e9427e80e30aaa1014162813d031e34740ad8d1a831f063c69587c71a4d04f614883a107460e9465b8cde82470d24042822f05f6073c32780d7090e020c39783a107460e3c1d282d9046a051c04680810ada1d1409e83d907b60fe44e78089024613fc3b4815f0b2e07340a991eb194502260f681df0e5e0b648c68089010e079a0e6c081018e2d3c50284710912150c27f918c827b051c03883a3080a48e414882c503f6073468e8d09199204f467341cd87420e8c66e83a3074a0e840e6818f044233020c7c7cd031d08d604283a107462fba057c065015e1012117c083069204fc7be405f85b248e402f821483cf1ddc4f840d78106035c86a813f0106035c1a481e7147608d41a480d7010a020c0f38a3b07f243542b383530e5e48e437d822e86a702141d283a30742157404180d70cd6076a117c8ab0c85084631a86e2841b4dcc0b38ec88417104424086af0c85076e1e990a8839b272c3858d0c81f3247c0ee40d7890e02141d083a3071e0e941a480f919ba333c660873706822fbc0a38ccb039a0b1466d821101ae247a0e6c1471996337c66e840507b633843d6826f2009051e1eb82ad0809035e16986b9079207f46708b530aa2035c66b8115196103f61eb82af080903e62ae8487010a0e841c783a506e60d2407c80fd1bf635f46ff8de11b82308c38782c5080a45641ec8e031a861d7c10540fd81f2121c04283a1028e03f46fc81cd0aa2379a0e6c487010a0e841a4838f1b7e1d6c0ed8373041a0f640e68404841b38046a0836510fa23245fd41dba2b207361628c2081fb051c07c808507420e3c1a481cd1b7a35c407e8dc322b20b1460940fd810a0dcc3d6875701f907360a3871501f202141d0838f06e60d243ad81db1af208346bf87ad039a43ac4998879127e0fb2106d159058a302a0edc75b0e2a02141b981db04170d9443e892303bb0d043a641db810a0e841b9834903ba0d4c0ed41dd810a0e841a483db01ae101469f82c517f9076e6fe8d4507b210141628c2481fb03f487541478aba121c04283a1071e35cc6ef8db706821d6c0ed8de30f5a051a0edc55d010a0e3c1d08db705a6121c6ef873706e60d243a5855101ae07ec6ee8d3907960d9408a887a828f1574042838f074236dc2438ddf0e16274407ec74f127103e62ae8487010a0e841c780f901fa35cc6ef8db714021c2c3e0914313a103f61a4808506e60e3c1d080f901061c5407e83db0e96154420281fb0522035c0a387c1039a28041a08927124246ac4cd88e5044627440e78db91efa039463841cd9ae2076c698414781fa1d2c0fd8715090e020c04283a1071e0dcc1a48d7b1b7e379c169875b0e7a13cc6a0836510fa21fc4208889114e24f42ff87870d16051c7be8145039e01c411241478e5e039417d85110832190a06bc3db0bae08bc237820701ae051207ec487010a0e841c7837301fa380435c86b5039903f63e0820b127224cc4918879127e28046bf8d710eae0fb41b28d3081f31b142ae8487010a0e841c783a51afa37fc6f08dc106821c3c07c8e030f6a051c95840f9810a0e942ae83a11bc2121c6ff870f153a2a6c1a4874107b61d2c20281fb05224604038814501fa03e410681dd1bee1adc6d1464f810604fc86a414790f224fc0a3421199ba280466f4147810a0e941b9875f06ca495c87081470b76081c5f38d6904221ad46b343eda4ae43840a385bb040d082e38a83ec83bb0f5c0ee820a890f02141d183a50ac615a42d940df807a037a215d0f310110fb64e890eb0eae370a1a9c7150eb60d043d6915485d7032c02780c6815f0f641eb80ae841f24843a64203924e2484475899b0c461bac28441db8eb60d9494589d081bb306c6118c13183a048406e8c25126617044ae41cd9b4208446fa41c98962214a090c7c30f62380206ecc231826308438592dc811312646f74087892e12440164083824204fc0e4858d0b0e081c2488085074a0e8c041855d2072048406e856903b6159c044867f0422021c02e80b6810f0d2404283a10106159c2b483a5074615740909039039212440ed80890d0603742fe858d0b0e081c33f821117ea0c24384858b1712154421580710406021c0e681fb0642101414883ec839b1d0c1d081cc84070d2404283a10106159c2b483a5074615740909039039212440ed80890d0617f42c68587040e19fc3a1858b171215444dd81cda4720fe41a9408986920224120820305d6083c18441c98242020c04283a3071e0d240e4815f0bee08ba0e4c0830bee02141d280830aba0e8c2db83a1024210ac03882070ace15a42a881cd05220fe412386830cfe0b143a1914f039248e438481fb07db308c6108c250f5a0fb46ef8dd7160237cc20d90c887db1d248c0891f1a62) (q (ReplayFast.packedGroup 6 0x50f408244978b12125c245806c90830d141a681f48297052c43748098e921aba3d3c38315cd1e468ef8c9a8f17112c3bec47315050f7e12d83de8ed311cc58847638ad202523afc56516211d3e9508b1c8e97124c2488777166a27c43d6872516591d263c5879113e10b56425826f278a21cc36184f50eba229416a82d304a51c1639583068df71d9c4b646f78be6062a07dc0fb1c9d1bd624e8424879317cc1e446eb8b26057234bc1710b1a2594525819e8b2f086c2cb46958eb60d92327c4c109ba126a320c3a708011816224888d11222e6445885ed24b917fe29d8e448b1f13042c7849a8bbb119c320452b892a14ac8cc4387870e066a2cdc6db25f5165e3658e5280a709c436b88f9120617a402988d310be22d4492829f0f7e33a22b0c27b21c64a622aac5a50b3514c65a780ca8a231c3c27988e889fb0fb40209172891f1c5c1c182ec88d70d2c3928b4b22e5101e27980ed0a1d0fe62c885e087db1c9485d43538e4a0d2c1844127824e4a5208cc11900bd0d2607d83a30e4a468a09cc11102710c7e08884f301da14d45eb813883d7311c4ea86ae80df00fc0378ef882ff112c449412d897a4442037ced908e623ec037828f0636130425f8473063a44547608701063611bc18e87050ca60c7c0cf8123025a112c13d8e111c1e1ad4706412d8e020c6c237831d0e0a194c09183531e9d01be037803f07da3b64091831b063e3ad475d84a108e650ac1e78eb91d56067c0c4930702461c14380831d063612fc88a865308de2f6a037c0e106923b641f68ea500de0b64778812d1d8205fc27e89750c1e31d2096ced927f60382037c3f9088e3b640f687050dee1a2c096864303d603841f68123093e0f3c24f81230bfa4c1c244806e87f33b640f687050dee1a2c096864304aa183c1f68ea51dc200cc1fc8ea0825b3b64235823b04aa04b41f68ea5063e0c441f681450d16048c38086f706360c447708ec702623c34200879707e6101a235c0e107da3b6423580bd091e13f67528ed11de23b0430c817f12e9123e1a480e0890f12f4298446b81c20fb42358ea51da23bc430c844b08e63132235c0e10246127ca0343f98f023c321f6c0e11db2048ca1741ed829e3b62037c123063a0c7c9fb84e700de07b20a7c03f1df2119c01f8ef9093a048c18e831b06220c7c1e78ec1171a22ac7808ec707da02fc752819f261605fc0a787fd26e6207c2bf894487db00fc091931d1df10f3e05e910e87931e6c668435588ca348a1a9c18917b50d2609192fa85bf1b9c3b18e68851f048c9834235898e01a4722865d0889048e09186e101c1048e07086db02463c1a0e6c79b0be63592091ced901c21b14380831d06360c44143812309ca09bc7c984051e1a0fdc99c8e0b1c12215c3d889da8247048c18d831d050e038426180b50e021c14344809b093e2a5c2c6831f0399078e22d82f2839b161c0cd41239db2078c76080e10db6195432281230d8a08d40e6846b051e09b479a84bd1c6d0a3e3628271097a1b0448382ef1da246bc77442359d4a038436d86c504e208d20f1cec104de078c75280e10d8a1b6c11ac235053e244c3fe880305de242c78389251e1a1ecc9ea4235a0aa21520f1c1e303b2038436d8d51063a0c6c14686c5046a3c7478f8f111e3212d49d490471e2e4484425846b11f2241c30786670d862d5c34b8f1b0bf2088211ac1d901c21b6c6a886c5097a08d47978f531eaa4ea4823911f1e86212c47c885508d6241c14f860f0d861ecc34b423583b20c6c38080e11f261b6c18e828d0d8a2e44401885d053e08bc27282611b4a36743df828f1e6d08be1308c10843b07fc1fe42138e1624b43d6884712564b520f1c123039a00f4a0786a10c1e3b043628f07223e1a520ecc26f04f63c52091ced90d8a038432f8675024612fc2208049042e3b0413884bd1ced048e36280e10cbe19ac33986db0246090418e831b051a0c7c16f806f1db209bc0f1896312c2076460841e38d8a085c07086db0cbe19ac339812304823b6410984e5063a0c6c146831f00de1c047c9826f042e0a7442b82ef0d2608740f18f0d04422b1c564890084431eb43d88e16843b36846d287ad1e19048e18d87011f26085c18e828d0622092c2358d51080a098476c826f0426048c6cc8da11b4a1ee479b412384de048c30c8d9e82473c5c0918f4284273c740918f52841b1a8c3d68b3083db123c48041df889e3462070c03f1df1014e25788f911a64f14481885f21e609c449291d3014a0a7c82583c701c21724029875d1285073601e92a2831f180447988dd0c4504f64c6829a8247015c25b8e8481ff1a441aa911281bb264c06bc7b9131502be10e8914811317741f3812508de1bfc2a14087879e043c5a94085889e0722041c04b25250206192840480c31b84549405f80be035c04283a3074a0d242d980ff0289017e04280d707460e9402f85b30a0602ba02fc061010e02fc03282c5010a0fe40408349028e048c11782fb0106077c32780d70c1e0e841d1838f074a04ac16c80891e1e3f54814805f02ce18147f3938f2762228423f901b130200dc81184492251022606e8fcf02ce16cc4508fe10a06022480a40dd8bea1b4c6f640af810a020c11782fb015e18d47e940af810e019404283f9024608bc32780d70106183c1d083a3071e04ac16c81671142) (ReplayFast.packedGroup 6 0x3f04027847915a6105c20a8f0f1e1a3eac5a683a716221a2c25581751faa05cc7f3839d06e6124c24887550eee1e643c18b490cb2168c2b18b3d036a26aa32cc49109024c9c2d7902d0bda3342274c41320462d2c048902908920a9c27881751faa00dc7878f0d0902105c014805709a62adc20e902d0a063202048c2a709e20e7420b84151e1e3c347d5841320462d2c2498491090212242fe85af14861ddc3cc8091088e112c27384e91ede1b1415e80bb200a3f0402b842b84e238c2048c491054e105c20a8f0f1e1a3eac27884810bfa16bc2818b4b02ea3f5401b81731fce0e9c2099023002e19647b7809108ea3f0459e8b11036a10aa32cc037026246848a944f1854e105c20a8f0f1e1a3eac24884810b6a16dc2099023169613c47f385590bfa14848148fd50892059c4f044f1854e105c20a8f0f1e1a3eac24884810b6e124c24484f08bd7120420b84151f564c92278ca25148513b62449306858f19643318732854f0b1c27886c50bd6120424482a7017e5052153c2c709e21b142f58417003e12242098f6f054e13b47e042a7969e2a6c54b84112036112c01982c709e217aca0487ef224e2d8c0d482a723ce1ffc44e85b908e61adc5564b638d8a12242409302969f0b1c27886c50bd6120424482b926052a6e208901b152e112c5a78b10858f13c454b85eb20221044802840320360fbc54d82c71edd2a6e362847509121982278ca970bd62a6c80284f116c6261c95a80bf16522d2c7e08f6f096e00cc2258b4509c22e5c0d681b51b652d8e37085ea960309c49414a9b96022a6a5a7c4730bd52c0614885eb0db6098a54bc413204513c605e8b01130d0826104865289db02f427880b109da2df49508a9393061ad44c945eb8826408c54b90290922122401484ab15262d2c22493711f8222b402b8ab721e62264816845523ce4aac7f381790a5a17aa5a5c41120352a4e8148a970f224014208901b0d8a3f045499388965f1cac0fa4a938892134c787803f0926105c012848904ae3fdc01c8a929603007c24482a9057a02ca54bc41320460034208901b2052104c81184492022401420183ef12d62c4423c80ca8f23404414883ef0806031c4b547698d5a2a5c3574251a022100c1284385892200a44ee83850f222cc2163c44b0ed1024e163809295db467c58a4ac7802e007c95c4abb94fe0dd453c4a9b8522404420183ef16512a5e3188aec9527423420f4a778da24dc2404c087107a088a302c4930902096440444d38826408c248848909a618148164997862e265a529c5f1147733a498c88ac940309ec94849fd8946147496043df82ea0f7a4fcc02923bd277e2d781010b69003e00780130a761404245843e93b71cfc2b648538212214c8b949d18eca2c124e7c0ed0c9d26ee1a682c122b125b61d28345055e440a40cc37707023872287cac50f8a2b02266c5930992133209cc4f30272206428748259bb6273c4128ca106a225b41d483a707220e8473f8d071c7a38b4074864f10c221e434a8d6107b231444dd840485570f5c1558404939f25744dd8c5092bb0dcc20148258ad22094716834900be158c09d91bf0b652096412895d1b260ccc4e783510ac610042ab8e6d06e639c438e87ab131b457c434482592ba364c19985691cf20f5c1ec83d51c22358471e81fd0ac6155c4c68e6d1ce24b6439e882492bb19cc73e83510cc639ec4e8895d080927461eb86b71c21273e2b18e6d01de272e6838c511376100c1d38dda93770ae46ed49afa1b6173a4c6c10f022a32842ab8e7093030ebc632496da56a31424aec2bf18a125562c385b4928b1cf418788cd0a6d250e4aa8f92905701cc49f464f866a4aa22edc0ef01d6268a2ecc9cd13ae074c4f7447196160b141ed92b5074e0ea48828405069a0d4423884e30c9e176c2ec84e50ae9176e41585da8c9f0064008809513bd176e272815b0c9d11c61ed82c5080a0c542ed80cb018e2c2c14384708bbf177c7e5493f8e36074c1fe45df82ce3f722edc3db256a0ea41d38b0b1f264a842ef85db02b51a965d4892124b1177e3b6876f07b60b1420289fd1616177c35249398e76080404349238dc6138c33f46a58936193c35286e2908327c431c8840918b1c4407488c524b110ae22a842b22a50f0e1e181fd067245b2480c5770ade1d446cd48fb8236081a472c171286d21ee24f94348dcb244c13884bd23750b5638c939d0c02187c47582d48c4318843728624858f085c33982490cbe09846a886c5058e3fbc7fb8ff51fd20fdc25a826f0536215c42a82ef11a64f543618b570ef221ec3d88ff30bee03f46ce42c78d8a23ec4728ffb058e09a413d8d0f1f65239613782c71922239480d48fba00640bc823826f11cb0fdc09e41538a86054c2f344978e8a3b721e9c5b707a6124424b45138a26294a453c25b0d5522961378b5683b71e540ed40b984b602e20edd0a90a56076a1efc2fb27b20f7a449ce8d1d1e1f1472a43e187c20dc2437c5ef08f90026879886f0012474a24bc4970d5118369c793910a2a3eaa293cb23272512fe3a287430879117636d84bf08ba490a212cb631759007625185890b162d8c212852709161254591864d0c1a007422048899d2a3a5c3e28e5a833f0c5c189819e90ff03bc3d5436986e60da4666487b90f6372c3d68dc890f71ee43d98dfe90a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305439f8a4108221c7c49d8a650f7a0a5c5388f3917b524ee0e1893a982b29045268411003e12245bb8a690fa21ee452e8a7121ea304e05b893897ef1cfc3c1420d965a1da459a820d16511ade3e287b917c21a8c5ea436da2760db20e1c13d0122070c35b8aab17ee2e645bd4bf781222fdc56487410e920c6c8244bf78f7a1ee455e867315811ade0e1813d012602442088bf718261adc39f874904de3ce2609c0930822007c244874118161d2405b8f3904da3c5a35bc76918261adc5944c138ed2304c3dc8bcb0d462a62609cbd50d462a82605c3e720912fde09e80930122104400f8489173224e405b829b0e9e2f643e887b9173e4a845f0474f81222ff43e287b325422f7214dc09116622cb43d687c30e9e2cd20e1c13d012602440e1829a9733124c24086730cde1aa249cc27b04de40fa35bcb350cbe1aec592434787ee024214dc41104ba30146038a7f15320d1c3dc8aa1125e29ec55d900684630c9484341c3827a024c04881c3053608c420889390d6e26d61f983f721551ade5948aab0d6e2c9249cc4170826194a14dc2410db61a8c14d80c512bd0a6e00f84890535070e12086350926120400f84890d521b6c33981c30537032c05941c3818a2e620a5c98f0f8a262a09ec093080624e45fb8c0707d2024c048849108221024014841304b60e9c1c88161027a425c84f907918161b3c13784b505362a9c4e9814b10a904f6014893917ee301c1c88491074e05841a680930822007c2448413027a42bc83f81c31816304c81f89b5016d304e25a805704f63274553814913a5302e1eb8a7c827b302c49c8bf7180e0e441a683e90126124c2488481082a101418d83db0eee298c35486c5208e09bc09e4c0b92720d340498080980f124c24086af0cd6278a5fbc939069a024c5fb8404980b124c24086730cde1ab25fbc093064a0c6c5244939927224ec6028a7117ee299460383d70d722902603c093080930165fb893901260f6c1ff83a914792fde49c809306320c44524c749080524ee3518a3c9273024c0488417082629b449d8a690f5a1f0c5388a5d07b63e4c9508771140e29241699159062a0cbc1a783450ca626645228a6124b2247c49c8287148124ee0488093180a29b434584930902196c333835114c21ac452f86010e261874475893b180e440c0d08bf6980f0dcc1c88a490eb61e1a602ca6d14ca1f043d78a69143629c25facc0517ea29b2602ca65069a2ca25fec7c50f962e6a5fdc9bd0f8a269a5fcc3e514f92fde52086bb14e12fd63e08a6897e329b43d98a7097cf1d045edc76513e1123e198848e97af03b482d4b99931e262c3e2896a972b2d245a687ad16a12dee2878aaa96ef2d3c53641ef8cde07ba5b1cabd15821f045624ac7958e2f0a5a7ca4d0f8a29a2563cbbf0f8a2c92448cb1116921f145a6409389261b749a480928f4f1da45ea8bcb0f722ca2049c6dd0122104404987a706320c9439f87411e921b345ea8bcb0f72100459447a78822024c80a86dd09261204301809108222b1c80388910d9a1e9c5a5c2b9130d1e9e5e78a97165245cc3d34ac78dba1b3454a4783892612043c14a9b892212042b185690b5d0be6249849106a20be42004a9789e22f3c5e587c5165127864f08b9b173e1f045cb4a3f93fe27dc3e089fa93c327845e787cd17b127863e387c3179522462088093091212041b084170926009484347918ed22f543dc8bca8f172b743df8af28f07105c0128489210d1da63b487bd0f9e2f723bec77d0f7a1f245f0477d97aa1ecc5e74769966a1ed4596465980e62702278c4f116621f0459644f18f9e1f245ec44eb8f9e2e6a128c98b0f82263a049c6dd09d9024612880910926120420b802509123c34787902f0ed2024c128902f01221b7436d84d38196257a128c2510122104401580172036134c307861916ee3fda269c41120362a5c0498f6f089600cc20f88911162104480d8a9701263dbc22584d325ee40a2269c2510dc22234208901b152e024c7b7844b090211cc1e78b4528123f02128ca9701260244208900520363dbc019844b04a2183c20f88911162492c3be902884a32a5c80280931ede104480d91ed1fee01442258033012200ac00b81f3042e01e40ce88b1249640a404880931ede104480d878b152d024e209902304a22b1c049825119c6134a049c25109a611d42408411002e007c24480bb147e024c27544d3a00a0244144826f14e9094627884d300ca0942269c4d31faa3f042789011005245348a58fe702ca11540be85eb982a1ff2269d0291f82104480d844900ae2adc81684f10f22401426984ab0122124c24884810056122401b841f0c1e17dc8ff8b991fee22b498893711f2240ba278d0290822406c2248f0f095600fc04884930902105c20a802926523eac7ea84f10ffa22bc92e93710bda1b149e190a91fce013c22a8fc089e3104480d80371e1e00fc24084170052207c447841d0a0632042f5902d23923f9a128d00501220942274c34d05550a9e7d593c28123104c8118f0f1e1a2d2c1538481082e00a4278817302ea3f9c7ea8037012240a422484e91ede0144913881d02621fc4816807f16f63202274c4e91f82024415384f1075a105c20a8f0f1e1a3eac5a5804f0cb2298c4f88a430ea21cca32cc2a709e20eb4209902316960244814844909d2) (ReplayFast.packedGroup 6 0x3f2109c029092208ac0e182f709261204049820d0246068430e8091027a1a541cb86b1074e058436d82170822005c00f8489016e02cc1ec92a1220a032c08180710bbe17644ff89fb13a6084c50143978926124420a801f09120e5c2028319062a298c14387770e974a8405b46958db6085c00b801f091218c41ed9159062a0d3c14380b308e2278c3348095019518c6318869517461eb45cf46958f6e1f0c5f0463197b22f743d88b9a8c3b08ac17b820d0246070c04983a1068a278c1cb8404845708ac0e143978926124420a832507b60f543bb8a6285ef083409181c3027a085c24884810822009424486a30d3e20dc91782e91e5a2f120d0c20d0246070c049873f1492068214bc93914e90686106873f024606843a889f0834308340e18667092612043588351012612441cb81a0841b070c049829706a220542498481041a1aa4318829703861cfc357809313e218740d0c351092612440d082f707fd18761a884930c390e5e1c88396852f124c240820d0d5218c40e18c070126024420a8297144a1a543a58a628d2b1a542014a258386024c40ac31b08091d2e1928329050e09bc5b1469589261204357861d872212441cbd1590eed0a5e24984810d5e070c04980910822005c244802906320c441a7834513e2100c1d38a25050b040c2ef8a3e841b083454a8c070d9e0242106c1c301260ea420141c3980e2e640488c21027a2e640e18b2d06821cdc0488c23041a024c34586a30d422cc4590829b0f861c2c50c8b1d050a2df48388a81164a1dc42e981ff0c022bd458c861d05a62052142c411003e12246098aaa8387070c611825b06e62e6409e868b0122104c39f828502461a8c35086db0ce2196c5988b2116222c940ff8601052e1c4c30e8acf11ce0e5c1d6874b157e21e457a89dd19da1a542188c259432022458c42978822104c199871703a6427c850844d07f90a1639f81c31846096c6038b99027a024c2088b29052a2aac6128749052e0c6c18e828506c130965cc8b290386308c12d8c07027a085c04884930902104400b801f08262cc435487c717fa19b458e8c1b0ad2427c04a821b1f39308e5cc8a7e83872e640e18a7e906f00ac00b8f888387024c0e1825c902b0f2c47581151029070e5cc8c231662070c09e80930d1602442498481039e07a459086a90c4223bc4238c25155625ac41b8b2d0f8624b458e8071189b139406548378926308c24081c303d21aa432d8836984b2df441bcb99038607a4590813d039e1a2c31088e7157e2c9467688dd124223bc4238c2316621c4c24984810d521b6c41b8c25186b07745964c258ce22c44226843124c62c6419f9076906f073c3458b99038607a4590862111da230441b872507da2cac072842d162920de6118b99012212442088029041a0a6c4978163106e2bd25bec41708262df2611cc07173202443518c218d9e2ca20e1c13d042e070c049825c983b2ff433689a7183602540398f9c906f20dc805430d82924222115c09308050896115830d0449306e5988091152e2ca432b87c7164a306658e8c158862153c58c4c07812610447fd4bfd96222ff43368a96980b2ff454b866d16892ff6334866711212e662088093068e3fea32cc65916992b6e49d8be10f7e2e7a49dc7cb0f662e8a3c8cbfd17b21f445cf4769850e2b6a14bc411052e1d2479d8eaf04363cb214bcf391d5a086c79541c38056005c31a81f4827b024c04884110912070c14b8b99027a1da42ad855f248a0d845fb476992761cfc3c8876914aa19cc33b866316ca2cdc5b087d308622d642a78b5492771c7c39f802b05b21d244f891730eca18d449d846b14e21a8c3de8a6492772c7c60247698e7e1e443a9871f08221da433986770cc6301449d8c0713e21d941f990ab0d9e2f545a28bbb0f7e10c45cb854f16fd301e79c83f11e7d24ee10284110e92096c18d836104960a1667182848f2310442098f430e9224ea3b4c73f0822005c0148a450f2229742b48999021203b43b483f120bd1e463df924f14e11da620890671e421d2235bc37501da419a09ec2970386493c09e44f18ab22d9209ec4f117320a5c0e1813d0d1602442488481082e009424484130ed21adc0918b7d0f2229a45df867516922f1420884130e8a3d142188b828f230cf43dc8bb7178e1c3430092c70c391ade24984810d5a1adc5e544f197320a5c09e80910d3e1e4414b81c3082210543a083e50eca491c2788a62973304f45cc8a7e97f30d0c92a4b99827a293414b80910d462ca45cc8769166a198c5edc6b516492e6609e8297149a260456786a716421c6c0e1868b082e1044209874121be0f943b28b25248e180430e88dd12424964596871f13e213c6a158360852f070c09e868b01220a5c6038b99152e19ac33a865f11222b1c2788b2d041a2c84598829b15021c4c30087c3143216ec30e8b1d11ce174c89d8b190862045429b44f1812204f414b8b9909e2301c5ed86b717e32f743d98bd897b7024c0e18bf9052d24ee2088413215e0fc485a4297838604f43458091082e104c5268a6d16ee2fc43e487cb21be299452e8a610ce2199c9508a8114a2297c50385bb0ba61c4c3008a590c3a10c408a88e7227614da0e1c13d01260244208801f0912070c5268a41052e29b45f887cb14ba4a8460942978122024c09e81c3149a)) (q (ReplayFast.packedGroup 6 0xe7435b868d0ce62932346c639082242648b981d3159d18e62088c231fd918961ce86b702a6024c048841108262ca43128b31152e1a3486090a50c7229340e98acf157a29fa31cc15318320242312c5a9163a1eec3e68b35165a27441d98a7e873b1adc0158017073a18e4433862507620ecc0fb48678d6e0e7431c837302a62c843f48acf0e36219c6038b2c8fd30eb453f463982a60e7459081cf0d6e024c04884110c722cc4389862520321e0453f87e9165a1f0c58e85a3162a219c0f08a4d04060772433cb21039e00ac00b8acf03ea473c32f8867164a23ac476c6010c451fa631c8625073a1244240802b002e1fa42d7872316562fba3f4c411082602440a986391662024c31290190f0242d432d8671164a3054588462582a60e745908b310e26073c35b809116522a5c3e3868d163a153c2d18b19162a13cc31287e911d918e61ce86b702a6024c04885a90b562c7458a863916521eec3e68b3513a22cb23bfc20324b118e60a98b210e32073c04980910c722cb43db8b3504061d9492c87970e562b3a31ccb210e32073c01580170ce6196c0fa8b2507da1804072862322fa10b21cec6b702a6024c048839d0c7216a43938797163a1d9459a87bb0f6e2ca43338b2c8c73054c0488411002e007c2098639152e19bc54d8c1d149918e60a98b310126024420b8411082a104c80c87810efe42d47a0863917fa19ac3338655149a2cb459287ad0f860d040ff8431166a2c7458c8845011215446098af4873b073c35b815306e631441d983ad073a09540f28b31159e2bd452687170eb60ccc1768ba90fd6248449e878718a6301c61a4c5382a60244208841316521b545fe8c1b215d31460a98a7e983319cc331867716522c9458887c71831308e0e98a7f075a2b3a610c44702a6024c208841508261914218867f16321bf44214c139432103c4d34c078056005c33386730f092fbe33981f497af10c42a78b7886cf10441548b7d06cd2f2600f8489254202c25ccc09102a62a5c04991b9131d2d2e54b83ad07ee0fcc7fc8b2f857a263a55ec3ad22e52a9e076843120dd214e4e08411002e00a45b6885317ad292620b84111491101e04884170822005c20a801f080e07a4337872115de29b4333866d0efa2f3c42287d305322c245cf83750ad2196404a8f9704aa3e3a203c1cf0056005c5d98aa715de07d438d8abd173e156c5b6856913820bc443488c10a9e101c5c34abd81222ac63e98673179d2a9e1d681e107da36ec53680e50202270419c8b6d0e322a9c0da8b9e954f27042b2854f0cb204e45c34a498e42190a4e4c4170822190c33793608d6f054c4ee80910922105c2088415003e12240148a490d6e27ec3e887b90f9e27b450189f70e82493c87a8765024602dc0ae89c91f5627c4572872b13b2275c1ba908902fa411235bc15313ba29240498091082e105439f86b713da1f4c3df89f71406298e0918fab13a11ade0a989dd14921c7c39f84170822005c20a80290b4215a408289e5132a17f41b08fab13e20fb43b589d70d6e2762524c091092212042da89ff0b6e1f142ad89fa947b2f2c5ea87ad179d20de3db8bca82b712440ad42859e423eaa0a9c83702a62a5441b828502a62d2a512c02b002e1c9c5974a11951a1f3454c484184764d8241bc0930122104434a815309d9205658586b588e62e3234ac6c70d9a431230ec55b0b6d0a160a980910922104400b80290806187483983a107220ea40b08695080a0d441a782848d2b104400f848907ae0f6c1ec80b712722af456487af158918760a984170822007c24484130c3a101419083d707b60f6405b89390ca62af456486b515711876201815301220c64188835105ee0f2e54e839795321f0454a43938bee066a109c9fb041b28c40d189bc82a7054c20880910922005c014822b0806084c07e834f068a0e4c83983910752058408185df13fe27ec3d68a0308e208321c9c21301fa0d3418c8b7d0126054c115840302460244208802b002e3e6c54c82f7153a1f0c3d68a8d15420d9e83886e309be1bf433f42f7882e10547d542138126054c11584030246105c20a801f0912084c05980b707b2101418c8315069a0bdc54c83671f562a721b3c1230122005c00f87c3151a13945e480ca85ef0c640918493092200ac00b8391075211c43bb884104c1084e0a9822b080602442488029042641cc1d083910752058410680c708e21394318422b857608aa0a9c15305ee0aec4af42f782a6007c1a880fd091202cc3398667012610440158017080624e48a48a7482a70d4407e865b0ce2024c2488411082a007c2448413058a265c8ac840507b21b8c05b84e51272179c0a98aad14222b2455c8ab51562171421890be852f0aec201422b858a257a109c411052d083620880170052262c4c789510f5a177c4c98103069e45620e1c5d70f51068600b802902061574085413d85d228f2049c093041a0a24106861d05ee06840e1813d012602442088939154a2b1456082d106661c443d687c315922ad41ed8f931616174c95087711562284455381150796101439b841708260c543298ab903fe21b2106c61d04560bdc10686db0246070c09e82170126104400b8415003e00a4109839107aa0e4c4f18669080a0c641a78a63020602541b385df01962fba109c20d0386024c10983d7159a) (q (ReplayFast.packedGroup 6 0x1f144c7413984ca03ec35b8093012210440158017043a099c09c90190d66199c0fa82cf13a2101c3c09006859f04e4167856501f6024435b802b04ca099c00b86b3043a16a420387b316a2024c20890190f02168c091873f0902105c00f84130e4a36ec49a914512310b3e015826504ce005c09c86b3043a073c07d86b70122104449d84070b56199c0fa83ed1b7619c432d80e5136a0af416787bf13250b3e5ac8a5d067226c459e8b93085a01cc0ff86f9117d04e610e80fb0d6e024c04881390b5227440f7c6130fa61ef45d1413984ce09940e780fb0d6e054c048802b002e04e40f781f5080e195c3e48a9b17762b9c4dc8a65180a07fc19883830e2e01cc1fe4139812203ec133821d04ca1adc24884810e4a0fb46dd8b2b01ca277c2a78565059e07a420387c9175626e45b28a6516fe2d14389833b00e604e2167ca9d0f922a52133c21d04ca007c244867304ce2c7c1f693b504764c1c2694267812219cc07d86390cde09940e786b703de101c3e487cb059d087617480fb01221adc284826504ce07bc20387c906e6073c0a9802b002e1e1432b8a9b180e30144dc8ae714ca2eec039833b0e2e0872174c2650d6e301c33780fb01221adc284826504ce07bc20387cb0f92073c167cae7172e2eac38d848f0b46153c4348b6516fe23048a041ef8056005c0f781f684cf142435b873f04ca054c24984910902007c24482d90e4a0eb41cc8a9b13e2301c98389350eee134c11d93df059e099c06193270bee02ac2a4920284cf08ec54093de84cb1adc132826722e605d41a9426784ca03ec35b81530126024413387c5056e2d2c54e42b7812216a41d882e884cf099407d86b70126024415b82670b520ba639591850d190ade1d68a9884cf0244049815304ce2a5a132c1530126024413282e9073a2a5c15b8bd915d62a6420888670c4a2d3a15bc2e904ca183c1ce86b7012203ec3c885a30e66054c54b8417082a1f143dc8aef17c221145848375056e2e641db42b7882242640e98a6d056e2a721cec2e901f61adc04885a9073a13ae34a84eb172d1a563e987d117950e7604880fb05d21adc2d4868d0e82099420b8411082a048c7d586950fa22bac3bd81d3073a2a6415bc2b713691dee20883f321311a5609180910d1a1d043b289f10e12493c56e8b9b156a1a5452e81d305262fb234ac0930d2a493c55a8411003e41244ea934f0dc224e234aca8d056e1b8a346c68d17461ee45cd468d8fa21efc5ee439d94ba1f4453442e981f61adc0498091073a16a4174850913a218e43398a5d0f7e29c231cc0930a12274435b85a901f6024420884890c264c1c34a461397aa1efc5cb45098e7e105c208841509120a3e7d5828f06c10ba61ce871f0d6e16a4132860f01f6024c04884110a121c04795879707660ba2284c71f0e7e105c20884151f5627c44e8876b0f16074c84c837515fa1efc586439d84ca03ec35b8093012210441ce8aef06621c6c309850914da074c85286390cb62f0c0ff86010c4623bc3f5884705da0fc411146398822104c53681d3213e183c20b801f0efa2f3c33e87d305321b4c86f8b9f212e2a7485087e10b46214c2fc903b0256428c02b91668a131c6c07d83310d6e024420b84150c72168c5b686730efa153c5c384f30a12230c3f58751153621144e08b0906ea268231cc09115622e7a309c4910902157c2b285ae873b099407d86b701220e74309809304ca18e453c91b912cd18e6208862583a63fb2309c7130f961f245738b970a9e074c2d18b7f091e2d9427987ec873b099438980fb01221f2c3e486b7073a2b9c5cb854f0b462dfc5b284f30a12230c3f592510ad226e21cec2650e2603ec04887cb0d6e024c20890190ef619cc5228a5d05a2168c2a78a5514b21cf427985091172230c48887eb0c26123a132c0fb0d6e054c04980910822005c0148413073a09943128a4917662b8452f87c90f962eac5c7865f0b4615942a78ba70ad22d7459f8b79136604245534625952e2ddc3358bb30f8a2eba1cec417082216a41ce92af08a32e3c3e88bae873b105c20a873f14922e3c3e987bf1756298c5db426581f61adc049809104ca2ecc57087c90f8a1f2c38b8bab175e2e3c2d1854f16ba2de4279897f0a1246e446182e90fd6123a132c153012602445248a9704ca099e54c91b913150996048809301f629243e28b99153903ee0a9809301221244240841708220e7407d860f0c862924393872f0e5a2ff45968b31152e2b3c2d787ad0f864064335865524b22cd459289271842227c04c845081f70e7435b81530126024420b84151642189409180fb166216a458e8265149a19cc59687b7166a1d047d58a7f056e099a132c153164203ec59884110c4a048c1ce86b7082e105413283b30fd23eac1748f2c84cb054c35b80fb166216ac58a87190b522c741ce8639159e074c132877f16590996208839d02a603ec59886b70b522c7431c8acf03a64264049871f0f2e1dac57a8265157518e60a9809301221cac8b98797165a1d943db8b3481f7024c208862520320e7435b81530122104c38987810ef629fc3468b2d0e6e1eb43e18b35163a168c58a88eb149a0d9c1a08aab03fa18e484c8f3d0c26074c56780fb134e1d3448f8921010e144461248eb873a024c433c2b704c11a360a980930822189480c80910f02) (ReplayFast.packedGroup 6 0x15a416983c1170e27040888b53107a08a42b286588203023404980911766040408e8202820302345d9809302022e7c08ec565169a106c2ad8b6c820302345d980930ce22d3420d8b6d0ac606d44e040c98e460402046c091082e104c3e5811d011a032414789ed15b6080c86f90710cce2e4c3788771171e19cc57e8a5d06f20ce40ff8671167a09942b189b100e624fc56e8101869604041838c0706110a3e064808d0126156c14982b70aca2df4167854f07ca41c4950914f0eaa1dc42dd85690ce60ba414783c505fe29545b089ad16aa0bd457c42ff8836297c5d389b316f22bfc17ac33903fe044421882d312890ba65288b37167e26ac59c8af716820ce40ff871502221cf427982d3078236aa15bc29301221f240498213056d0a4e04887c907d2105c20a866f0e42195c2b486670efa2d9453289b91776153c42283390e7607fc5bf8b0309e6044416983c1061e233429a843118090326046809101260324149855b25421df42b28667059f2d445db841b16e10a4e04887cb08262b6c1018ab501122dd433980910406297419c81fd0526196c333867117262e3c59e82650862158c67589b111ee211c95e40c9811a02443e580c904062ad4513867314ba0a4c048820315b6105c20a865b0ce22e4c59e873b04ca158c39189b1108a043c0398afd05a60f0a064c0c9011a02443e48a2d0ad206a44dc42b78aca2d12064c08d0aca007c24480b7056e19cc06442b7950646944b740c98ab6024c06489730836199c4bf40c98aca024c27280c9057a199c2ad82a99522106c54340c9802e007c3b180c8851f28a420d8a1e811b1d3c04883e90f8a0a3c5fd80910f220fa40a48a97082e104c15b90df07ca2a641548093003e12241448a7d016213940a680cb0d42023433f42b78f220fa454b84891316139454c82bd0a610a3e04887c50e9e06a4518428587ce439a133c491090216da132c0930122080c5ac8667043b106c5c742139756106c5b2411d82ca084c04887c502ca02443c88491090216dc2ae81af137903ee2ed8ad701d226b2049c0fb02ca0474049821282d72b6c59a8b310f622c72085c1ef166a1eec5944093823a1cfc20b8411082a1224147811d0e3e042c07d81650126124420880290f2e1dac0b08fcb200e05ac7ee410b843a047407d8165002e00a4085421d843a047439282d90e7e03ec0b284910902105c00b841500523eac1f68b2b020a08b62b485b082174b34085421d81f6059408e82138922120430e85b48407080c5e787d3173d080e3e487cb172d054e3958be682731a34571411d81f6054c08e809102722cc459687c3163a080c102c29b1431080e0b281e9892212042db81a30aba269a08ec0fb02ca024409c87910292070c4be811d027203ec0b28153077208b208ec0fb02ca024409c87910292070c0a98a970126080c0f4822d07760bec17a92a1023a0aa41b383e5040a1b8c1468a6b0495047654b841102ca007c244850f016e24e415e8213023a12040b284910b6d084e10e8212845b03ec0b2809102721e440a481c32542104411687c5160e0994518422d88222c241328a3483d3105c20a8ae505fe21120e1c491005205840e1815c82932fc43e287b917c104e609c81e90291080e20885de83d3024c0f080fb02a602440148165092205840f48203075e29fa101c411040605a47ee42038822401a0f4c2d90e562f9c20887b9161a0ddc80382d90e562f9c1d78aa0829303ec0b28017005245840a4414b8e821d9409189f08293054c0a48acf0122054c07d820302ca10440f48b350f6e2c742d08b1501de052c833837b070a2bd2101c165092210449ba822d1e4107a63b2874102ca12442408417082210540148fab13e21ca458a85b101de43d4833815d06f62b9457a41498122105c3e887b90f9e05242d0868d172e1d043b281231485052607d81650122124424084110b6205240f483f320cd07a60b28491082200a40f490f502ba2b941018265159603bc57c426586ee0c32101ca1501de287a0a4c491090205942d88417082210540148793029607a43a090f5108a3eac0ae81231e4e28b40a48b0283d32dc40778af28297105c20884151e460a1209cc0fb02ca054c04884170822005c20a8029165a04e42d08b6902962bac085838101de3c8c79081e8829703ec0a98b2d012607840a541e99f56419a0f0c72b0ed60e6c3cb414b88222c1c1bb9007075e2a6209cc165092212043468b9b0e821d9434a812313e21ca42d840fb82a6024c04884170822105435b80fb04ca04e40a581e10b521a343a0876503d22e6c34a81231f5627c4512823b136907a6048809302a61adc07d82650272052c0f085a90d1a1d943a085ab039e105c20a833d0fa21f3c5cb8b5902461c3c7d58a4f08a2080c3a641e1839e10440158017152e1e4480c85a303c22ddc0fa93610672195456381ff03d21f145b68aef0e1e25c41f88a5683d32a5c5758b6917b21c543c083fd00e2262c27282bd0195078654b866b0cbe2b1c0f088ef11ba1fac49081e915d6123c5ec41e98f8a496457741e183c21f145b68bb30c021c3c31141e1975e2f6438988ec8297052c049809102721adc07d82b704ca0784133414b8126024409c81530d6e03ec15b8265029607a4133ca9d0f8a2a620a5ca970056005c3c281f3082226d415e814a843b)))) (q (q (ReplayFast.packedGroup 6 0x5262a68b190ace15644d38b1501da26344d0411d811a024459687c3163a0324567871702d62cd42dd85d30bae2c6450c811502922bd41be811d134e07a44488205117a07ea102c08d165a0cdc4638ba9134207ee2ac8b1483d30234596833702922bd40f488cd125249620f4c08d165a045439b816b166a07ec2074149811a05ac8e38b34823b02340b58b3501222cb43e18b1d0ba62c642eb8a19022a16ec0648acf066e15744f38b14819302340648205011a0324596870b01221f0c58e811d03d2277208ec08d165a02440b58b350b462c5408e88910a9a2c640a486f1050a286408a8567134e0d0c4f385bb0f49052659688910a9a2c6439b8a9705b21d0420b841513e221143aa8af505a62ff433a865d16422ddc563860106821444107411d811a168c58a808d02d62cd40498417082a106c590872f108a2bd408e89a70fd2205a08ec091152e19ac5bb811d011a2cb41a08737081e0812064c08d0126024419880c916521f1c58e855b0a9e15a42b28b151632269c588841b09e60444590866f0cae306c5268b250a6a0cfc0ff88cb23561b3c95e40c98126199c33880c902922c82198c08d0122099c58e87c7165219c4588808d0126124424086671642106c58a855b0b6905260a48b14861f199c59080930ac62c5420d856b1621099e2ad826685d32a343e38a9484cb2f543e38ba2841b0f6c8ce416b811a02443cc816b0c62099451e82e90f5a2cb410680910f5a0c34187840307222a62187c0910f5a2bac3ab8739092200a458383cd061a100c18783a713f605841988a69069a197c07e8bbf0d762b02198c99706fa1c5c168833306722b040fe8331080a0f64518836510fa219440981a310fe04544de8b690a962e0a198c2d106260d3c4de80e925522184043833116a50ce6199837d05a20f5c5be80fd177e0d3c0ff89bd01d24aa4430887916a60d94198c11114622e0c2ea819a861f02443d68a98841b05ac046809105d21eb4596879904ca28f410683a3061a100a106c34501221eb44fd830d080a265c1ec805f04190c36162898a85eb0d141ea838f08010ba6048816b0f32099451e808d16620ba417a83a3061a100a17ac26702d6023459880910f32099451e82f5061b0b144c742f58f3202440b58265147a048c0468b3105d21cc4176834508090bb62498491064a0f540f342e982d6023459880910f32099451e82e9069a197c5e186bb05562b12174ca6d02d62bbc0468b3105d229b45d981d317b21c4419b925512422ea41768a9d131e0dcc95a42e985d22db40b58bd915de1c4419b82d101221e641328a3d0c6219545e181ff0e7215742a2874d13822e1c48f81110f3a2d4a174c16b15de023459880910f32099451e863105ea2f0c1868a6d061e19a41748659131e0d3c0a386bb15890c3e5368bd9066e1c443a6892117522ecc33f81d30ace0bc44e0430d812205ac3cc8265147a024c33586751766106c5ca42f582d602443cc8265147a024c32a82f4860f0c8418a82c508090bd65d9841b0cba2d32174c16b17b21c440ee8921175207fc19b808d166246041488a9d05d225743d542e9811a2cc4077907313fd09963da87af17b105ae3cc809102d60994174855b05ea0a3c1838aef0126153c2b28569170e2d344e0841b066a2ecc337865714da0bfc5e1428f8ab60b64147430781221ebc13282e90ab60bd40498ae70a9e15942b48b7f168a26e410983350cde195c5328bbb05ff01cc218831e85eb2db43d78b6485d30ba43d787b1172d0ba65e787bb173d0996338866704ca2ecc3cc80930922005c00f848908262d3420d8b6d05d2196c33985630a922e7c5e18a6d012a19645c385e10b8210c47d142658cce048c0b5879901221ec41328b8f0ab60a3c2b4866715c2159459f855b16ba005c00f8029082626cc08480ed0cb619cc5d3809514be01cc5eb8f7e84cb19c404887b10f321ce42488017003e12242098265056e0ba45ac85630a9226c43398b750bc2196c52e809502222e4c039833f086207fc6768eb11f4623dc3cf887685d3048c0b587990ab60a3c2b4855b15ae0ba40e982f485d3156c2a78b550cce0ba417ac67314a90ba64d6802b002e007c209821700e607d404a8f8b0862196c5b042b7967a156c59b426581221ec4091816b06a21e64049850308362cf432d8673168229441478ad304ca153c59c426583a60ccc0ff809308361c4c3ab84f304ca1fac42382ed04460dcc149c29108050a3e39f84930922005c01485690e4a27c43bb83d5071e3de408283ec84cb180439c86ed0d760b441698aad15a62bdc157838f220505ae3cc808d01260244598816b0f5e156c5948b150407199c2b28b210293106c588408d812602441f4808d0f321ecc0b581490efa15942ad8667169a04065b6841b176502360468be1012204043c883e917b20cf41018bb304ca22442a68b870e1a1cdc95091c7146a2c241e282d3022a21b40488a97023a19d45bb426597b2024c20d8b6d24aa247c495913b254228d48e38b0904ca15145c342658e6e045467781fb8122105c20981fb0ca62b1c100843116f614dc2dd8a80840702441f48101011a2a5c3c88a9d0d422cbc37184e5131d04760ff81fd158e2df45bd4101811a2f840488417082a040433787210cae199c53688451786080c5e78339053207fc584873b0a9e) (ReplayFast.packedGroup 6 0x2bcc3348a5703a62eda08ed28f0299046e07c80c902d6046c51c83d9043a265c1c9411b81f2032408e811b07b6265c8398be51415047606480f9041a046c8ac8403068a0ef42388bc91322255a08dc2c52542255a07cc05f029203240b5809101f20f6c08d87c1023a2b9c7bc8a3f0ace26e40d192a11459047608d805f01221f0408e85671371047608d805f012205ac0a480f90f8203241ed811d08020dcc3528196823b046c04881490f82047406483fb07964ad44c34197939e13c208dc0910292017c5e5819716c6066c08d807104a21384065419b8292066a0cbc1490192065c156898a832f0524064809102d603e41ed8405068a2bac1a789bd08060dcc4cb8bcb00520f2c839839113f62c1c074875b0c9e218443c836514620944055819680bf0524064816b011a024420b841300be03e41ed81e9169207ec202834d069e2fd44de8073023608cc560411b82920324048816b01f20f6c202834515d60d3c4de808d069a2fd4197840306e62f2c14a81fd04520f2c41f90731752046c4fd41fb8292017c0f4819b812203240cd8149131507a606480910292017c3e0811d0122261c0cdc2b9072d047604887c1019205ac0a480f907b6100c2028373069e0d144dc8ae724b20f2c49083a7175228fc08dc0e90c9d03e65ee87c117a9017e0a480c902d6024c091805f069a0b044dd865f055610145ee8bc715920f641ea82ed0e6e1c2c1008a39161a19ac167873115e60cdc207820e80bf052406481e900be195407c8a6914c207ec385873707b645644cb840304060cbc1a7834506e629044cc8a4504020b443a6891f1242021c5d48a070c9e175c074819b02e6273207cc0f912de11c454140f98caa0f6c3a08123012600ac00f8205069e154407e9159042a0a44162832d0236262c385855d023a099489d80f884cb4604225897712ae24144b942058caa08144de833f00e60c3432a8bbf03fe4564201834506e62bac38b83fd1532073c3508260840b005c00f80950e160d0410281fd04ca4564201834504ce1d344908ba9189a0dcc4b3895f0c9e0e9c074895084cf2674238894c84cb0a44162926112990816385820505220abc4cf8ab903fe4982102c3410e164564201834506e6080c552899f0e9a248453a8ba9074e193c07489d28407456418a83db050d017e0f48149019205ac0488bdd172a29c4385834100be2bcc1018ac9055e03f4201834f06e627143a6892115422ea41d3864f01d2280a101c16b012205245ca8a7117ba1c2c06481fd04060d3c1028405043b0aec550420586821cdc1ec83d514722c342a88b8b03ba0454677892a840729c40fe8017003e271404a9261052231344c9405f82d605245ee870b024603242498491068a0bd439780fd0eee0bb456489f1080a07f4195829100be49844e241e982460524064816b012602440f48bdd059e2edc5ca8a710e16080c07e8ac903fa081457987310aba0bb44e2840505224982102c1d3040a083e2ae89c4840b2fe4039894e84072edc5ee8a71069e0d144e28af317f201cc0e989270cfe46ac5be892d159107a61018017003e03240a481e9069e0254626840306e607a41a2898b12b625fca248966840708ac06441e9845645620a4c0c902d6024c1a881490ab607a43338565059e4564162815a83d305242ad80c906a21cfc0b5809303d20be4200831b07b627c43908565059d07a60a485650292156c064816b012607a41478825059e2dc4579866f0cae153c2b48a71178e2e2c4e2833305fd07a60648481102a03240a4835122b21cfc049829100de18140f482030ab6081410782a502b6052406483db0e4227247bc8266841f1cfc148806f0c0a0b2c12a8a4902b5081606483510292007c24481470e96030a101c017003e1d8a0f4c55b012619bc15f815b92fe25bc20d8972829303241a8809102d6052413283db02b6190417441e7843a2d620a4c0c902d61244240814903ce07a441241e786a24564162867112dd05260648351088e0524101866702461cfc064816b0126124c24882cf15e61c8c17a81e684070324248848107b6456420082c5151e259a0a4c44701920d44333816b01260524281841b040a0b3a0a4c44701920d44333816b012605242b182cf22b20aec543414981920d440b58203029227148ac82bb1339080e223866702461cfc04984170de21c8c167890117110526064835101fa199c091873f02d619cc4f8865b05f20dcc1018149176e08168ac82bb1521080e538915903f70b144ad4149866a01cc49f811d83fa07fc55c40c982d602340498091082e105459a80c9159e04740a48b1d0f8e2ca4333865b061e2c8459289a7066a07ec20d8b150e4621143398af5149a0df40ff882a83f7023408e81490922120458881e98abe16ba0a4c11d011a0324567875f011a05242a78b190ab62c54049841b164219bc60d8a4d0ad20ccc4d38073063d05262ad8b150406024a08ec08d02d62cd420a8413023a052458c85430646453a0a4c08d053607a40468b2d012205ac59a80c9159e1c5c54b83370f862c7408e87a915ea0df40a48891012628642ae8b1508362c8432a8ac708622414478874c83d30244046816b166a03245678717165a0cdc3e18b1d023a1ea457a837d0292224404989a7224a2c5456784130bfa168c29089dd077203a483484492015)) (q (ReplayFast.packedGroup 6 0x35c57680ef150e0af406e40ef81d20aac19e8709083603bc3a68921175208dc14a42ab8e560b0420d82ab15ad0b0607782ab87020a562d489e5083627ba11ec123047a09ac046423d852a03a40918b21083608f458a4295824603a4048879117ce0abc393845108362d643e88b6884d71c9c5f3423d855e02320e9c123055503a611e812303a603a4135829505570bb4046429581d2074c5888b3d05822d22135cb11167a2d443df8090847b074c58880e9167a0b445a241d381d22cf414a823d04d60f6c88282ab168a074c165c31108090aae0918be70e521c7c2bb426b847a0a540748b3d16a209ac04887b716920d4432d82ab07522a0a155cb4116a2440c155426b96a203a459e82d7168908f613580c883a72f9c048871f0f9a2d22074c0e9168a08f45a481d316a20ade3da809083a703a45a281d3047a2d2406480910f9e2c4415f834d22b108f607485ed05962d4402f855b056e2d342b4823c8597074c3318b4101d22d1404887bd162213a4155c6bb1559074e0e9829580be2d320e9c1d3169203a45a285ed019215a4048855b056e08f45a887bd16220d440a386b9155909ae15c8a82847b02444d5871f168a120400b8be705b20c6c03793a315a6491c36c80ed0d6a3c920e9c0e90e8e1a0c0748b450122017c3e787b5169a2c445a8815b8e4e0f6c5f38153862201bc148840481d3032427280e9057a2a0a074c05f01d22d320a5c0c909ca03ae16280ca81d32a0c06ec6a30dc5035e0758b68819303a40e9814b01ae25cc074812301921ca45f3829501ba02420a5c55b059503ae5a4841b175d035e281809301d6074c0a5856901ae056a0a5c0eb03a6054c2a7814b01ae140c14a8093012225fc167841b0f722d220a5c1d30192105420987651085035e14a809101ae03a406487270295054e075850301d2074c165857281d70a540e985650a9a159c075833b067a26f2075c0c901d6054c393897e82a70a54074809102a61ee43348bae82a703a409180c917ce19a45db40ef8e4e1cac57040eb83a6032411e80eb01de03b42d4899481d708f40e980c902a626f407585a913f5054e14a80910f7209ac07481230192268c0a989c484d7074c06480eb0b52254211ec0e90246032411e898b04d60aac5f3426b81220a543dc8992847b262c38c829503a603243a689211752266c96d8381047a16a44f440e98122074c07480c912d6261c17487cf21ea262c4ab8569035225320f2c1e504d50ba604880e912d6261c3de899285c70b64395870685a31f4c04842c18fa202420e9c1d301210aee1e383c11619077620b84110d3e190a0e9c0e903ba25ac0e9897a83df13ac58e8b2d0f9a2ca20eec0c90e3e07744bd410b821607bc58e42ab8e56259a14ac0e912d50776074896b01921f4c3df89870297052c4c941d38fa2262a074c1dd0192074c4b980e90902005c24984170056009400f8489005216844bc8295064a0c6c843826312bd0a560ee80c903a625cc39480e901220ffc188835117ce262c3db899283bb077406440e985220324049806f05a21ca45f3899305ea122417182c105760a44049806f01920b443948be705d2024400b82ab082e00ac20a80290f6e262c39f86670ac61524359870707f248bc09e8103129a0a544b3895101d2417217ac2e912f50bc617887bb0f6a2e6a178c837172d0b8e17882e901220b8c4bd42f18522024c03780c905a21ca45f3899285db1c7c5f342e983a625cc2d080c88463124c2408417004a122411842e38f76261a16bc7bb01210b460e98972855f1ca45f342ab8192074c2d58972853744ec45e42278f6a1f345d141d38192299c0e941dd8752257a0e9c0930122140c4c9829b12f6074c4c387b5131615940ad86571525074e281829b12f60aac064841708220b2c4c5834103a61c9c34f86430cd219540e7896f130607740ff89272356089c039894d0d760d3c07e896283a7140c14d897b0126056c0e989630d7619744c141d38a060b2c4c582ab0e1e085c06482af07ae25b4882896703a62534178916b27490b2e04986670aca056a14dc09301221edc3dd898b130e199c338815a852b0a5414d42ab8a0603244ad8a6713260aac4c3809101261ed44c586770cde056a155c66b012619d40ad42958b76170414a8976854b05347fd41d392b6259c0e9897e853717144ab40cd882e105416c80cc8413105c2098208852b105420981250a850236046805f166105ae02f816b17c10a3e2e18b8a840716241014267892a48f2085c5ed0215099639089c884a300cc171423d8e1e31c211bc71d10fd08ce20a858e84570cd44d042298e622caa0cdc7bd0335065e2c3819683bb1c3c0ee421d8bee08da10ac49f15bd083e037836080bf1de402f41d5805e0752106c2d70b0908162c4935a84071bfc1ad41fb890a25620f4d4131625066e3628758832f127c26c4149895e0d7a08dc4b9273503e60b3823c8193263c02fc0c90122052402f8a990f862a32064c0c90122052402f89e10922120415d90730b69017e02f856701f203240b5811b032e271410e8aa120e6068c5014197823603e4064822b032e41cc238894d034625420cbc0c901f208ac02f80f909be19a44f186e2823703e4064811b032e08ac0e181730805065e02f80f9029203240b58bdd147208741ec8403080a0dcc1a6834514e2) (q (ReplayFast.packedGroup 6 0x1f407483570ac603f40668569022a1a9c35181e103ce2bb43e98212822b03240b5808d0572286a066c11501fa01f41ab80d50926120406681e184160eac1188400822b01f42b1809101aa023438f856902022f9c0778667021504068ed806e81fb01f42b180d5022a0784080821101f9040603e856300be1cfc0748417082a082c1a4870704ca1c7c0804211812201f439f80e9011a074c38f815b17ce099403789f50daa084a0f0c73f0192105c20a82eb05220ae4037808d0e3e1c1a08ac07d0ac6017c06a80e901921c0437880fd17ce02340808a1b06920ae413240fd80fa15a42b1809101aa03240b5924d01de199c13280fd256a042a077c16b012203a406482cf03ce1eec3df821315da0eac52340d58122045406a812300de082c4fa86d507ee2ca206ac07d01de1c7c39f8417082a1c1c3c680d481fb292413282550115035603e811501aa032420b841301fa0d4420182c5057e4ad4200826506424c6a07ec029092203bc03e873f0e3e105c20a87070ed605845f3809101aa03a400b801f03c2042c07e85690ab6040c07d81e9042219bc04a421188262aa4224844f1efd07a60748aed04261ef416741e181de0454014849100fa1cfc38f8417082a1c1c3b5816101aa03a4064802b002e19cc33381f503c20da415e825e83c300ac00b81f50052104c8058449089e426c7cc908b229617640b39068822b038403e8bf701dd03f64fb89dd0f7a280a077c07d0e7e0324077816b011a0f6c1a88a1b04160b14302840081df035403e80e90192105c20a805f02d602341ed83511436100415c8265077a0404391884481ab01f4064805f01aa05ac0468a1b01af0ae454e40d580fa0b6439f8417002e105401480d51f560fb4114810481ab01f424884810ac608b2066c6b10cce1aba045c2eb019101f604580cd0192105c208801f091202440b5872701aa1e9c105807d057e13a41a6840508060c941ec8749016e0304120864280fb033404880d50f4e082c04580910f4e05ac209941301ae01f40f440d78e4e105c208802b002e0ea41d2874916bd035604580cd02d61c9c06b81dd042203340b580ef01161a7c39381dd0cd6035c06a80e90192104c15e884103c2045400280fc83c3005c00f8095177a468a0a5ca0313f61ee44ee40fd8186032206ac16b0b52168409180c9082e102420a802908263eac1958319064a0ca417582bd01aa21040f085f7243e22ec7818ec927764dca077c0d7011603340b5872703ba02440648139058a084206bc08b019a05ac393866b03ba048c04880c909ca1b8409c80ef06320c941ff83a9074a4d82045c4890116120406680d70296139c09180c901fa02fc04880ef0272054e18c808081fb022c06b80cd0902122407e84e7029716840b540fd81160334064802b002e048c272809102d604e416280ef0e860c6419283290cfe0ffc12583a9074a07da077c0cd012204e40b58417082a054a045c0cd0116092407e408b8116089c0a580ee844f022c06680eb81920244075820985e22f741138bd483cb048c16281539f56100a045c0d702a6022c2d081e50191022e0668249011603f609c8090811709240a980d70e52105c20a82090e0e1dac06680c90922122401482850a9616ac045834f0bc2058434188fb058a03f429842858492054c20b8415041203340648491002e007c2448413012a15d47d589c306460f642f385428493035c2d081528413048c07741e58e860e3424b40dd81ba2e8c1478a3881bb037451385c1144503762e285cb16e9035e066816b0122037409180cd059e035c07480c9082e104c3dc87b715da079c16284e5060e052c3718653080619fc12480810e91054e066816a81df1a0c104867881bb035c07480cd059e0adc10940cd819a03740778683019202340a983db057e10120a9c08d069a1a0a08ac115089611247d441159f4a113c86740ef822a168404880ef019a037407482130f9e035a08ac0ef07d203740f7809081df1d043b2815b019a0374074811501de2b8420d8ad70b42054c048415b882e1054171415395ce1f3456e4115819a035c59682af07b6054a077c765019a037407480ef055e084c57683db01221f340f3925f01920b842b992cb220a0dcc1d482bf027a295a077c33700de0a4418d831101ba02442028114819b03743a080ef0eca09ac0668311063601bc14881e502b62b9c19b828516520ffc88283ab06e626e446289f6850b03bc135834700dd056e0f2815b0f9e02420adc15b01ba0794077826b0e821d940668acf066e024408ac31b0eca07bc23790f50ba616ec50c8b19022a279c2d08b1482b7056c077420b80de0a4418d82ca83cb03bc135806f05220c6c18880dd179607942028b2c83cb1c9c20b8411053229a40f28a9881df03740778295011a032402f8bd904164ad454e420b80be0f6c170849309020dcc0d186af05522e24142820b14690aa620886fd26c208fc11d840484170cdc24984170b76174c5c3811514ae279c0e78b6d0e5a082a0d1c05f01920f6c15c9073220a265c4ff81c31382068c5f28a34852b037411ec9e1012103be02f8aef011a0d141ed80dd012210041d083ca81bb0374077812304d60324238823780be2a72077c0dd00be03242388a9d01920374238812301d20abc15440dd824603a4064823d09ca02345f382af04d6) (ReplayFast.packedGroup 6 0x69463740c98e5a13ea049c6cb0dc9024629684731291023690689368117129c8958795277d02161d4826280fb39e45858e4680bf0304487405388b63912026c0530d2100ae226828a803f1d144ed40178126005c00f808c805312ac92e9205086d00960198084803f005c00f8025034608da012c029002e009411e4029802e007c02f8a1b01ae0322012c01f019211c402f80171539007e0b58017803e005c239807c802f032420b84150e7e005c0f284ed003d005e00f8489002e074c98340178052009400f80c90122005c08584e10ad2156c2a780e903d2195c3378a49039e01340158bdb165100ae39c87bd05762c0c4dc8b7f17762994169802a809b2cd45868b8b138a29c45e382bb05a61cf4015c073067604440ff8a1d24c5005e00b873f03c1005e0128091009a2744014801f0bfa042c3398667002e007c239849100560fb423580fd10f5005e015801703ea098c09e82131fd5013600f84892801009600f80c9004a138403e873f0f06007c064802509c201f42ad809109ca0c4418d831d00de0a44a158405248e07a433786a70ed1009600f848914dd007e066804d004a007c076809080530b6c3b5808a803f03ac06483ab0052291c00f402981d60eac84e80c8803f03ac1d5829301d60eac201806f01d60eac0648025009a03342238491090200ac00b801f091200a415682b9072a0244104873f0e3e0d442a9855f0ad611e433690bd0bc248fc0f9846b02c602dc06e80ef1f1a40f4084907d236a4172077c1cf03ce48bc09e40eb81d6009402680cd092212040489229041103ae066867101d6009402680c9012204e416282ea81d703bc0668025009a024409c847901d503be0708bf681db042c338813881ab003480e4025804a033406a83af0ab2159c00b802901da1c142d4810481db024401280cd0aca03544c0804d01920d143d38669057a1a8c32e892281ab009401485a9019a159c00b8559020a46fc026802b012215943d380d50cd219d40f940d58e560b6420b841506160c2418c8faa804b16a40668567009a009406a80ed0ed615644f289d713ba265438e80ef04562ea4490856513f6052c8e840ed812204740668029002e040c2ac80fb01aa1dac3aa86f1004a17b40268413034203b42b281ef022a070c8308bd320661e240a641c381920af416183b526c207740e141a18192418c0d082bd01d9068610983b520150476066855901aa1dac012804d0aca02440f783f7165a2b3c57a89a70e1e0cdc1bd886b0455045608a8b2d159e2bd44d3870f06f60d94964822a822b04545c0811d0f7206a44e2411d95d62c1c38e87ab25920d92076c5650f4d035606680170052035403785670206156407680fb007e3c92076c029002e040c09189e513ae27dc4ca86d101da3c9206ac11d004a013406680c9011602440a587a701aa159c2ac81a10cea19a407d81f70d460af429141f7876a070a0f7cb7116d21ee458a41c38056005c0fa8213027a416208ec2db023a105c20a837106de0c947d5411d892200a40b0811d073e477a08ec49126ea00a40b0876b011603240ae8179004a17b402680cd01221e9c0e181ef018e04748ef41ef8dde032420982c326c2077409e8f311e662f4c0068f12838712449ba8417082a3eac24889f881171cfc38f89f0804b12440148025072a0582012c0c90202082c066808b0f2a032400f848908060ab401280b702b711e406140258926120420b8025091242f418c908682030ea495a408b819217b40668417003e122420982eb058a0afc156936103ce04f404580b707b2159433d8653064e0e4a045c41303dd0136064802b002e007c24484130e821d940ad8101009a08442f690f5011616a410581c304d60bac0fb82bf055a04f405b81ef9fe23fbc7d88fd702fa2f4a045c21121ea01343a0876502b600a4045837304262b942d48b84811708443b2804d0e82056c0458227038607ba113c5a90421022e04881010eca022c3a0815b0f2e403c805872713a21b4c5d58bcb15ce186452b42118202033406482110e3e2f9c037829108f2148a108c091009a022c5088a9483cf105c20892ae811701343a0876502b60324048808b03ce24bc523821304222a32109cabb14f508462fa900a81171d040918417082a3eac04541ef87c20ed2045c04d0e821d940ad80cd0cea19a409e93610202032449785a901160b146668fea809b04043a0876502b60334064802b002e013433a8669057a07d412f81e78e82078609182f6822b03bc4eb8377159503be1c0837513b1013608080cd009a27441d9855f0aca1792026c0cd08f2013406481010a450136066829100de11e401487410eca056c15780170122032415c81ef0ace04244f88417082a104c7d5804d0b5217dc07781c30f523b8c08a86d31545045640c8b28820303843a0878281df27dc4fd87cf13b9035623c80cd80fa017c06681151539033606680d500fa032400b801f091203bc1a88147075642f420180b7057e025406140ef81aa03f403e849309020404077876503a61ab42d5821081df040406a80ef0b560352080c0d501fa024403e866703c21c7c0808be683c3078404840fd812201f406483b3256a16ac07e86a70cce27440f0c5a9021503f606483b3256a01f438f809101d22bb407e8be701df16a407740fd87ee01ba066c09101aa))))) (q (q (q (ReplayFast.packedGroup 6 0x73c26582291f823b147df8fb70bea129c31a820b0892084c15e86031eb2092423c8042845317dc2c3809b03ee132411441e9979a3dbc7ea803303d10b060eb8f5908f239d42fa8fc0857f1e847ac42bd84b6507a15dc57d10e50a961528fb2827304e47ac402b899610bc01542b78c7600e2157c0390c6a486c01f901b04f61b34718879b0416405a084c039039e3edc7e080330d9a0422155cf65022a3d82154c90b0296229480d429b91423eda14cc8a11ff50a5622687ef033a50245d042938f4a311c2c581a2851f0d640af428b8da212ac2178fb70b022454138880321e638c442e88ad053e49f43df901a850b16242d74281a5e63db213bcf77270109ce369843284d73364401424b8492100c6c4423f82fa0d740b493e681eb132c0fb9019200604547df4081807212ac01f8635010203d47b28f611ec629dc08ec6d1023902063ca825b07be507c0ba824b05f60efc295823f010103d601c86350996032c0e780f4843f100c1248c3881eb00fc2908403049230ec4b48c3f0e3203d412785f7187a17d47e09005022a406a07ac21f029603d4800421f889a30e43688c430ce2197433a8c4518823034323821f258e187a12fc5a91b8d093e26482728497096c9a9409788f2025c62585690cfd08b6364810b03ae3f2a0ffcfdd02163d720fbc25f203107960199344823b079445a40f58be2084a001c00301e903f68bc87d48087031c1274039807203f43648043238604720e8c8b50291047607e86c9008600fc08e81d10bda17d425186c90a3a22842368bad003e183c3148637164616bc3bc868f0bd222d44848f6e83a32e745d6411d9f6e04742fa901a823b132c0028ffb102233a2021cfed094622840218f5f03ae3f1207ec4490272112434584cb04be22a47d8403981fa00e408e8ff52032128c45080431eda3f4c226803103fd047607e8039023a09da07ec0fd007104167ec89651f8d03f602b8449156e04147fa902b01fa04542fb8f6d200611e481785f50d9a312c73a815b857a374a082c05708922adc08285611fe5041608e8449013e132c08a85f71fd23fdc36e85f50d9a316c0ad8e74807300e40fb826b099607447df90192056003445085f120063db4226810483a30a04265800d02964bcc823826f224221545d2901a82974bcc7fd410580a208b201cc1f704d6112401c81051f7a28dc9a288af116a22b445888b70c361854447890b11c620c420e85f11d863afc0e88fc0820b09ac01c844903ee052c082806520023b6c76b85f1146e4d1445788b5115a22c445b861b0c2a223c48588e31062107480281d18d9a1e6c206921d2686046c5ab857b0c9223a44888279117224cc2868059100e04cc1fa81bf0fae05b43c3410580721124255840d099600348008edb1dae3d8451b934500a222bc45688b10c361854802888f113206749ac8bc124d60744082414b829609aa0fbc26b03ee092c7df8281a5e63eda125c03f0136132412588a104e64062125c5f70b0e13244a5809b007e132c1398f6d203200342268051094614742368bad2006109c314824b0026320480741f7889200fc26585f703ee0a047df84791f8217d43668c4b22ee39d2140c4cb01361324139804e83ef00fc26581f70136132412f82738bee161c114c94b094e08a20fbc5bb1eb207dc0a48fc084d700fc2658ff51f6200347f4826b1fe63fd41398277a5e63fb2139c6d1095629dc45a890b114a3fda135c09b094e3b542c384c90453068c105c4a7045608a2077c03301dd042e08a84ab0d92112497b88b512164f1445480330fc6042a07ec0fd0c36112402b8ab703ee497494494090fde2234913932f178204bc0d5820a83e700dc08a844900ae489c0f98108849f100c61c40fd8072112407e824e8497189c3f9824a84cb132c12fc00d0299093e255844900724d1a125c6d10436330a124c1ef200a0fcc7fc423d8b0e13240d14237a44a16ba118cd5b16ad08b631386d11ca108ae3c78b468453080c880422784de2e92109c051089a12ac019925d005220ec45788ad0262223c44c8bc1083e4eac21a4035868a0c0a005c00b006908460988c8681cf245413880e6810725d40d580828417479c8bc87ff04132274938410b80ae4bdc36488ad249243cc08591e683ff04c43fd41f78066014422484ab115e22b4458888f113206745e0841f24d64cbc913861b27fd07cea0487ee83df0fbc41341e9826220ea0f3c52f0ff9079642e83d0802f005c29341e1802e250a0eec0170df5074e00b85548233005c08c4127802e049a0e4c017193101b600b806c838f005c3b941c3802e43720d2c0170ecd068e00b849a805b005c01641a184b61fd20b5c24102c6031c6f5416380ba4ed20a5c6d110224a2209ec6d1050104562588114827340d490692f6823b015c2b04115922a483453b410f806222bc45688b1111e067420f841d00f20744127410b860a08042268d1303920cfc4044109895611349a3926925120c1468986010e3222c40ff819d245a0cfc1284105849e046c39a41038ade19c42b840fd883e03eea04888c81df12ac2269289268e49a418288ad11621c643008899033a187c9c0825111ce044414d40ed8da20372075c04b096222b445890f3033a028c0509287224e03a613b8273021e288206ec26f1c71035e137905316ad03360e381ad0352) (ReplayFast.packedGroup 6 0x60c15c8fb507e6398a0a1c5ef028509e6253879b0bde07ac25684d7116a238c0c18fb507e61f5c3bc934d0515060e3cd8189030609e41f98ede852f129c0f5879b1bf90a56253879504b24d340f5828b895a006c26b8c5f116a030c48586c30d7a191413d83551f7107260e4928521f109d67fd86cd04ea003425685ef04d2404a13ac6cd0f3612b47db818904e909fe9508d5884f335ac04a8e6284eb09ec6d78a0082873a44109914f0f522c2c3d289d507e60fac1f38e3f0eaa050c6b181810352283400d8ca510fa155c2b188c91d062414740426989ae08b626380690f3612b42f788ad045a26dc46882690c8a281493d844484d7033c263806d00f509962538795025205cc102806c830712b42f784d7115a2344879801b0f362a7c0c4818300aa35ac94885cf0ba2067c85e827f0af61cf429a8e63119e0fd443b424b8312222a107c27b041d08ae33e86830c9a1d440e187070f1207920e8c7bf053d066e4ea831303a2478435440d78d9e12e43cd826f01ae066c115857f04b641ea118c26f0335035e36784b901ad08b63669354845707ac6fe419b8336411a114c289185d089e4d48912844b4c5442a421f84f608c45da42139d222c2c72a420fa6aa135a0ffc90b16ad066e6ad86c282c72754748415f9ee2271c0c5411587c604540af87d10f7e3a6a0afc11507c6398c3db8e5e82671184099819a82bb05740af839b02c5079623f880c83af20cc9d34127889e0792083c10703ad004e009812681931d1406440fd898e03f20fbc4a7045507ce1d4829683d314849de41db82462f120ebc17503b5007622c801c83a30fc40ad412789fe049c2a141a1806600dc7ad419b86c6479419641638026221a0adce351c4e0df473041439126050c74987cf1cb1050e3e487c70f82395a09cc8890b063a4c3d98e5682671d149c2411587c644bc74687b91ca9042e37382df0b4e066c3e08e66821311042a3844481fb01a4179854d088903ee1f8805881eb012422240ef8d4227f2058c3870161025e031891c812b067c85e408382fa3f7a040c26d0312415a033c60f084101762f9938c80b707b4107405984d6444a021c795034100e62f78fa080570dfc8fc401b807218ec00d402982f2041200dc01b013e00a4015804325ee22b487991e708aa05e40ff8965045a04e2021c043005200ac00d8057007208ec02c9019094e180c36e82ae80b3006c02b803f0072073c55b8059042600cc0f9829501de020c03b80fb025e06ac5e091e70e3203f202ccea91eda3dac253820b0c05010e014802b0036015c15580590216010a02cc0290056006c15580570072073c07a8081008604540f98fc680873fec80d85f5071500a601c84ab00e200a4021823908f20164224805b21e622b4139901a80b740d400d40598522006c02b86c9153e00e40e784ab081a4bdc4169249115a43cc44c845503064aac2dc84f70d7614cc46588c7235621d411287611b26471c6c34043803600a401c8071013e132c0638c37048211e4021844905160a62021c4cb0036027c06380570d922a7c01c81cf09564bdc09e8c0f115a3fec7e3822521e62264946883d23ce0db49554029807200a499890192886006c71192888053006c04f803f0072132c21780c701ea050c23c82890806092410f8c27089224e200dc2b70052006c02c8f58803700a4206801b1f7a3edc2248a37115a010c7678faf0d9222c40ce88af111e00e499781d7178204ac7d685032315016601c802900363ef4021805b047610347db8449146e22b47678faf0d9222d448588b1115e17c475f8ec3095611e48a68fad006e4a340ad8059268e141c282860f0c223f043cd8b570d7a09d413c82bb0c8a23a433e80970cfe201c162856902660fd4649405b8052103400d8fbd1f6e112451b88ad00863b3c7d788b1033a22bc447803900ce3eb4020914d01b605c415f404380860a440148fbf007204249988f58808700a47db8fbf00363ef422485f1007e00e40e784cb085e084c7ac8fb31f820fdc23c8143008500a600d84cb00521a2c1329017001a0a943648cf7116a2174113901a8053006c26581f70052405c0068ffb0da2406c15481d08053132c00d800d099607dc01c81cf179a497410988b510ba00a404081e9044e3d82014c03f007218d422481cf085e00f4120847900ba02540a182490806092c72385690aba19fc7248e430c8a0d04387874d0052249c02d86f8828711e431a82410876129c3ca825b05920af406f936721220bf434386850172290c32985010b5e153c33f410d8f2a229a059c4a7266d006e11485bb007212ac2fb801b1f6e112436492f7115e22b4458888f113206740a1815b1f5a14840598479276a04fc024810c82b7112436481d705823d6423c8fc10bea056c625414388924bdc458819d115a2264457888f0d9200e425584cb018e019c7d68c3701673d640198bc124d64cbc9a387192475019e26580c708921b2434581d71eb211e4769401b8bee08a43458587007e00e425584cb0992252c13286c9001a0a940a1852102c600ac7b280cb25ee22d4456890b113249ac29692030bc21e6436182690166006c03389bf2329050e265800d0d9217dc34580391f96075c7b2803d048211e402e80952772050c26586e3203617d41fb8e55220a051c5a142658d160992114c03f0072)) (q (ReplayFast.packedGroup 6 0xa7e0b4817d0bd6482a0f5c6dd0069028628e84a30852305c212404380861ebc3da8dfe803b132c02d801d03d60282122c4a7098e0aa20f5c01b0136132c0f5800521821b7412782aa83d7131c034801b03d6026c157807b8dba1184722853b0a8201b403d822b048a0a7a157d1cb02aa431c11690ca855700d486142a98136218a050c01d01410a562fb894b041509963cc81378bee38a2050cfb7095e006c809804b0996028480c86dd08c2099409b85611fd9099623085210116406c28980348143006c809804b0d922a7c80b84610bee14f410e8bdf18da05e43228799014246dc35e401d852a007497984cb0036001481040958036408200ec2950996016c154801c801f46cc22b89fd0a3a003c31e862c803b4be422c82f30c9a131c04d8833003a496c722809516e6128c81582651fa604c434481a50eda27f428e94430caa40bc340879b0aa232ba154d2f9052d0a7e15a8b66852b0a540de829f0036012c8108b5b0ac23fba14fc01b00961b2413d856124920e247f7429582de0a5414f81bd054b012c00d901f0d922a7a14fc01b25e6408214ac295052f27f43078bcd013101ee82684bf00f50a569798fbf009615840228ff485174014116c1490d9a08b213fc79b200909d611690008063132c369803084d709ec5ab4269800a3db2132cfe51fa62074815415b84ca056a0b0c27b0b261bac0b0817906b214645004265898e01a42a0853d0161039e36580e68497411c7f942318f3608c211bc4b1095a3ef2114c939045108168ec9022822f090408b4031806240120e4c01b1ff900c60e48031203507ae4198f44837705cc2c681ba83bf00cc0ef41c983920534828902911fe40b20e4d029029a40b41808fc0837b006c7dc41bb92ca292c99d93b281ff03fc47c8007262d066e9cf847c811b023423e40db8816036c48941578816036c49b40f98036404a004c0f9001100c6018902e81f324942e4880a8063228481480f91ede3fdc10d80310036408c36b89fd0c1e203a07cd029003601148114027826203e2009c0270025054e232888081e3405c0a68fbc8017002c078404d8dae1864026414384e22352094c4592359047e36580dc81b7201424340c98e861cfc33c4095803a4bc426384f88087300c6fd403ba5e600d601a9025006a00ec3668043201a052445a885d07a24002021c03500760524457884b2002411c0218ff2807700d48128035023e027404a900d202e03240b2816d1fa2036ca14896502f2183c36684af201a0fcc2fa801b0292407c45b8831037a04ac06b8f6b00ca00ec031819f0391035e01980d6819300d408f8095201a17d41f9801b0292407c45788b7109620c40df81bb025605e44b28fd102623dac231806500c63ef48ae8bb51fe50256148805b0f2a09649a48129016602549a686870d0a03243a1928f087a006c7a840958522016c12c8094823f0a4402d8035023e403480b862b0d9a12bc80683f30bea3f8c0a181571f7a01947b592bf02a622bc12b884b284e3fca0abc5f502fa0ac40a441539e0600cc227801b24d24d1c80f85030c1e33c4858807a82873f8c366900d07e605dc67f81431036019465d817d1f79050e366900d07e633fc3328c731fa204c47b5411f806a096480b81290c1e050c032800d023e041c4198f50828705244568fe31f7a43cc0be8a00823f1b3425781a11ed6035e227934681ab129c3ca82592692120c11b4035806a129c0a1879b0972035406b900b0806092408f8fff0d9e398c8a787a9188e066a08fc4a703d6373206bc11f04b6035a08fc2430166156c08f8795094e07ac04a8153021503560a1803504961e6c2f980d5080609247ff8fe10d9e0604109827f1cc5035625380d481af3ffc7f886cf0461035625c879b081617cc13a80d7210102562538795016605cc85486ab040a1cb488040358286092c132900b07e60a4402d84a70be61e6c01a809b00ca02542c6826904ae3bf406a8f69098e0a4c0d181c70d0e1a1434e869b1f9e04c40ab80fd019e290c2309101045633f416342698286092c01a809501360a4402d8efd04d603520abce5b0cca32aa04ac2652016025412b8fe118023fc204ac00d09721e6c205829100b617cc13a809b1e52424c263806908c210fc134853b00f500d60a1803504ae0a2a01ac15704ca402c3cd83f3094e07ac7dd8189006a030c6248095181100d625381eb20164cc48a68ff11f9e0b9c01a819f261e42f471540359aba00d46a9415784ca402c5548fbb1fc215fc1ae86f702ae237a145cfbb25c63fc213cc52d0c8a110a13ac57f030226ba134cf29212601b423085fe84cb17cc3cd84b92692126412c8795269a0a4402d8efd020e09947e78cd11fc1092e0a1901483070624985916500b9056e2308e44828f051c1eb8acc8287050c36c84ad19ee22d4485879b0fbd050e366815b0f36050c0c184ad0bde006c26b822d1ff9060e7d980c70495056e0c1806504ea1b3425382790f36003413483f30516095c14a914f0f52311c58589d5062614e40ad42959cc64ad462f428b8d9a0a5a134c4ad0bde09a48044279895a17bc01f8259269204a434386850c1e049c754879b020e3d6c6688a4301663d720c1c6cd094e17bc3cd829504f2095c0c1914f0f52311c58589d506261aa49ae815b1f6a4b8c7f5415b87e6056a0c1c79b18be) (q (ReplayFast.packedGroup 6 0x3a206bc029008a009400786d701ae05bc0878f5901ea27f207fc8b5115a242c004d0f3001103a60228025001e1b5c82380e881eb183c062c26d01fe1a42014c0f5003601140628029054a3ee2014c029008a03d414b40c5811a031206cc0d9034503d607780c5804a003c00d80450dae031431d802881d31a44349871322164e740e280e881df05bc01440b18a9219fa014c0250036404c012800f008a02c47db8029202e0acc80d4029909a111c01440e9831e33aa022c0e90036011481040e9a5e6009400d80452025031606e8fee80f7164c0d1404580f601147b6407b808a03a403d84cb004a003c14880c50da23d641388289185e03bc60840ed804a11f400740e9808a035c03dc0251ec9011607680e900f60094007829109960314022829104c20a241378c1081db4bcc03d40e980f6035e012800f0522132c0658291025101ee0129019004a003c14880b112721b4403d8fb7202e012c718879b203501ee012800f0162132c14880c50da208a449c828900f610bc2628fb700964a643728e31100621747768961039e18d4616901b0c42239c55f84a70b0e33b40ed82a10f6630c2058c0b1004a003c8e584af191e19149ce890b116a405c437901a81630094368800e80f7023401280b12076003c36886e50c8a01ec2308bde81630094076800e811b00940078291099620e2043d3670b5d01ee36884af2076428c85385ef044d00a62858bdf009219148e991b702850096012807b0996006c01482910da205347b38f6d1eb2021c405880321e6242c456892519ee1e6409b8f6a810f05e40c4821d1ed5000613886d1003612bc20592b7027a20b49f088b500020154485934724d2249430b861119d613d45dc4029803600940148f66804b01ec265844f004a044c14886d10036032c0a689851f7101ee043807b055d021e01482910996032c03d84af094e021c45680d711a23d8c3ca80e91ed617c40468f59098e01a448d9183088a05e429681250b9a02c42bc817301a503a60148087116a242c36884af04ca1f7a043c07b00521b4401f92b719ee111c0438f6a81af0474014408781d2144a03dc44f004a4adc45a890b0da212bc06b803324d222bc205868b1096411c16a402980520094007808700f60542043c0870052009400784cb00b6055409b87990bee14f420584cb1eda0aa425786c901ea09cc7b740f5898a22d4456890b191203d435e4155826e1d042fb858701d2129c3ca80d501d6144c2d786c50342111c28184af24d1043e258810e824f436c0c5410f895a3dea043c01b004a3d9c265805b004a00a4043810f024e05460a88f591eda0ac47b54151899609a2093c1271eb23dac0c48a0121e622b40a48f6e824f129c26381c70b1a02740d186870d0a20cc0678a4303861e3c50486dd08c201b43a8822b19fa1cca087c087004a132c02d91cb01d23d642588137043a1e640bc8f6d04f628043648dae81d3129c28d8685098a027409b80cf03ee1d040e14087804a03a47b18f5d1eb205a41ae817d010d03a604d801b0052009400784cb00b6049c264810f02ee054475991a701d105468e58127813e132c154807b8832132c03d410f803600a401284cb00b6472c04780e881eb191407a40e9899600147d2408784f628043fe881f109621240a8407b8dba00d47b740299ec20096007807b004a132c0a6900301d23eca012c07b010e003c09384cb095e1a2c2278419081600a480280350d8a135445690f31f8e3ecc02581df16664a6408781fd004900a626584af089e10640729005006a1b1426a88ad21e640047d98f7100522cca093c07b00363ff403d8087001e113c80286cd04ea49ca043c07b001e00cc22780871f6640142fa8ad911fa24c4098802881d7129c09b821d0a420a52043c07b003609147fe407b810e003c265805b01d6046c03d801b099610640f5902280f7131c0348833013601ea08dc09b049d03ae043801b0236021c0758155205608b481740eb8036021c075811b82aa4082075d1cb010f021c00780eb02363efc20c82ba82373ef4093844f006628dc457888f083a1c6445a890b115a006c7618ebf046e102c3088fc10da620b408d879b16ae15ec47486bd040223cc32542bb8996052a15bc57f24d903ae043800f0096113c07480eb0dba132c20c80350096113c55b902c81d72adc8154087856e132c02d808701d63efa14acc0b264d03ae00d82231f71021e265801b056e003c019844f00b6021c0758223894e13142c38461052a146c28940eb9e160aea043cef31dde0b740759273204500962588033089e077c01287e301ae49a419f8719044648b441e86e9010d0aee09b85f7043a41ac29e846107ce05e41b187e50ea631aa15bc00f0066113c25786c9003622a497b80d7115e22c430782ef033a03a47dc8fb1056e0954866906a856f3ed415ad3d71f8103a636484af089e4bdc45a890b278a22b487988a90096077c01287e3249203a4599414b8dba00d47e0400f801e3fec15a800f056e003c0a59002856f006c14b8ffc856b003c00d816f1ff90ac60c48a52803b006c7ce400f801e00747b2400f803a003c157c01b1ecd0aae0be90ee850305d47b1400f8996016c00e82811d523d6404d84c702aa003c7b64281803a0a0400e816f1ed609ec36480451ebe2ed4425890716ae3dba154c2691eb1) (ReplayFast.packedGroup 6 0xc5c191806b0265092e36285fb098217843cc8c68838b11cc0e24245a0363d943cd822a847311cc36d863503ca491211bc27b237640d2117c01b12262454116c0e923b2018a115c04b08550566239815884531304a004227a81a11d42fe8c8d24c9088e2fe81e98f2a07a2107c6e1017e05f422f855128bd08269fe805e840b09541f64201893e16ba0fec58d03bf05cc0edc5fd1349072e37086b4802317e426085871296119c00841c983ee44020e3c6c716ad071625092450db618d48214011a642048c24f84c10a3a2bc49938011034a0282069c00d01a506f600280ec8377003403141b9928e04ec34b41af8a42065a097c7fd0ffe185c097888f083a45e410441a1889612dc0198b3312ea4a7c3ff860f042e22740d0867c81cf06ec0739190812f44d43f38096834319140bf419ba5f63f320c7d2fb203d062e23a866081a303440b392b2814f03440b380a6830f02742c681a282fb02fc542417b8a0611ea0b0c0cd18c2058465a416f8b2a4c8436f80c082c304ac0da815282b303042ca4155852228ca0a9cc7d1aae06bc65c40e786b2485c01f40558d9609c425e83ef01ce2b0c82b885710aa06240c382ef21e6234c34993d721fe474c99a89250c2201543d188f50c950546144822e80f7130403d414b809604b20a4c06f1d59051e5f58ca709ca32b20a1c12d1fe5046e08d91e8827b1b3c13541138982044a09ac2ad028d00862dd803a80270084009412993aa1e943b785ae824f1e6c6cb40ff80ae03fc5c8411d831205f47f1411982f205f408c411b82b2225208cc96501bd044e2fc821503ba2552087c6cb04e2015c48a80ff9c621ffc3cc889d255a1782000c001156503e60008aa881eb000480540f180023bda077c0011df503b6000902681d300047b440df80023f8206bc0012051034e00090ce815b000486b40998002409204ac0011f9d020e0008f8680c7000480e405980023d32022c00121a100fe0008ff08053000480a401b80023ffa00cc0011df900560008fba801f12f414f40078f322622000c0150da2003c23c8019000e0bcc32284af000200fc1118bcd0335001e000803f0996003c00a82910032088c36880071f7a031c67b8153115e14bc7d84019802a1b4400d8001000e3ee401f809b049e407c67b88b5121609bc0224015801e005400c80652002006c1458ffc8033000400384cb01d2052c7d94015802a000401f800f23b217dc08d800f08f2001c0008fb31f723f0436e84490d9a17d473a4015801e00540328298802b001c0748fb6800f003c003803d039e027c2658001005218d41208289018e11e40b593b910e227cc00a80192576046412d824923460fb46068c270e123114138827d12e100c61fb80588053003c00380010472095c31a86dd283a47fc0e580010c6a2abc00780df007a11e49a04007800e1b3436890050052000400386cd0d8a006c01f800f00623fdc811902d1e1e11e412391351faa2dac7f3809d019e08ac036860f091a4d2406b4031800e1b34074901a8053001c366801b040a003a004c84b0495001e003801b0962475c01884d6800f001c258800f0392018c8ec8463200217c40c48cf704fe0022003c00f000212c407484cb0106135c45788ad109643cc01491d90dba00d4003902c8107006c018c00f0bea08145e64009916a22b448588d10105000600784cb0012013c0008fbf001e000404a91d9205617c4000800f23b240ac2589443041e40ba004c00101d24062003c1891401000600080e9001e132c004804f000e00c4175801b015a3ecc0788fb919ee054c45793951f61001e00784cb0012013c00080070132003c15880ed0d9211e412a85f1048e08dc20581bd00c644d47d68ce9277622d4456817b1f5e242c468857902e63f043cd9343010619140bc8d230886057423f80d281db0ac42f88fb519d222bc17782b48133001c00784cb0012013c0568fb10c3217c404c40ad8562001a041c6bd04f2174202ec16d00ba3fda003c00f0002132c004804f046e102c7de808304f61b245e684d702f622bc4568579109643cc500929902f205f40038fe304a605cc1474083a01a09ec07788f927ae40b2026c57f024d002600080e9001e405c256804d00623fec67b801b116a22b4809890b08ca00244428fb6809b03a42f8800f00ca3edc0c48a3a8073161c2fb894b0c190076804816d1f99000600791d9001e00e400e80e90996006c7fe90131dde3bcc0a682eb1f720004138844721ee012494c90f3115a05248114039803a003c8ec80e90996006c7fe8fef20263bbc0a6804d1f71007600e8039001e12bc8ec86c904aa003c11c806501da006c7dc92770bee3f3401b902304e617d445788ad116e0bbc44790f3106202b407a860f23fe42440e08a0102c2020a07ac68f216e108a056c16502e63f7c0be920b037201244414039801e476400d800f00ca12bc7dc9023007209ca00ec01d0036402400780651f7209ec07788f9015903be8799121122e4a62076c0f901d3228400740d7a02202347ea4039807222ba046cbb5261a04d2022cb57204500e6425802980362ed47f740259ac636a4748401da3b2003e012802901ae0074012802901ae011400784af01de3e7c0468f7501fe00e407640d781ae03a4014801b104103a600d84af004a003c022927d115e22d4177884b1216)))) (q (q (ReplayFast.packedGroup 6 0xa48a680d101bd00be0c484bb03de0172005c6c701ad002600480d700021b1c0c484bb04f60434052400980020024005802f00ce1b2c2fe804d0b1a027413d809f0512127c2dd868b031247540438803121624940538157017203045ff8151033e4f945748be302623d9205cc8a12035029e2dd80010d16171c2df8e131a8e3854615812509b603642a1406784f600048ea88031216071c802404d84f6027c14485bb033206246a3809f0b7606640c48a0f097600040528803100a242c243857f0b7e24947ec402f801612ec04f890f25f61b140608d510c8a062413d91bc804b09147fd400b80124c7c0128f6f005e4c2c10887fd088e207c8e48fe70b1a1ff441a807f026217f49fe86e101722ba44d28bad1fee05cc307800b202100960c485fd0b760004363879b0be61b8401240098976000403380950bfa127c05380eb1f96102c7ea83f30be601347e48fc327861de400487751f89029e0538fc681d7025457488a11f8a052c7ad40d18afe055a057c0bf00c1029e0438fd481031de43ba4067a5c63f1400480671f8d002604a8ae91f96062400480bf1eb611cc37081a103350026004809480cf062425d805d800209c4268401d892a1a143438699279100262fe806080030004004849f0bfa11cc00e86e127fa05f433086b520423db494b848b20564544033901925d2076c7e981650262459c2f9902e803b002400084730bfa127c00e902111c20174940902a80bb0024817808720050076004900304e202bc02e40098002029c9b588e500121b7c97d942f28560204811901f1ece402400e81828103002400086df0bfa50ac9798473285e02047b58097202d02ce1958319028a125a053c00108e6000400480a70dbe50bc2fe84a1013e05bc92181990952122c246934901a214840bb80b30b69034600080090dbe17f4921848b0952027ca17816f0332029c10080b393aa02cc97d85fd023a2ccc05c81cd202e019c0c740b9a036019c81140b3813e06647b58f6f023a0732053c5fd0dbe053c97484670a3a490c00f8b6f01aa05da051c6db260d025e033903480130004a15800880431b3c11840098042000400490010bfa06242018249200a17cc3cd8d571b52396a004c02100ba0024972900c810f071449b400980ba073c1f78087205a1b3c4f5800910ad021e1f7805d0042073c0c4809f051209741368d3315aa3662010c0010042088c9b58fc71fb2166c7fe80a728564002010c271097a000402e936b004204740f380a4804350ac000c05d01da000400d802103ce08ba041c04b00ae08b2010c09901ae0084362821e800300048e1806280030064070800101064b8c04c4083819e129c0e4851a8003020c07a80df01f2021c8ec80eb00020252043c0d7013212f404f8183079203a404a88a1012e00d2041c4a70032027c3ca825901ae020c06f8087012a07a408380eb0bda025c04c815f01d1021e25e83c901324764993817b01d1020e06b8243016617dc28e81ea8003438c25e827b176a284c42780830002208c0684081831243bc02ec05d014603b4253801901c2074400d808101ea1e5412d80b901f617dc04386350d0e507a07dc099018724dc401890b027a035a040c1d10186026406b801b097a0fc436780808187074400d8373018607dc31a80d703ca03a402580fa83cb11e4120816b21ee21c48d192ba83a3006407080d716b6129c30186dd041600d2061c09f018e4cc406140a3814601720c5c2030465021e5218285148618fc04340678ffe227402b84b7089610dc93886450a5a00cc3fe87ff111e067489380790256019a051c0a3093e2ba42fe90190316400c9fe902108e61b840be8b8d1eda40ac019844b261609a464387ff1fa604ac44e82531291062e051902f01460a4424f809f08e6062c7b681d12056030464a41d192260716401890b0279040e095852d0a06040a0c5c0a30d9e09c40c5902123b240ac08691d483170fdc3678b00821b07fc40140a38942027c2fe81c5014611d40c586db171a09ec14490010c6a04342018249200a17cc704418b8db6074413880a308ea07142fe84a1013e062c5c68289122a1ff4401881f1096217411c8e15047e18d40f289d513d61efc70d423f922a200c42e83d10c6a04348084239807a1b3c31a810d202208fc88582411fce070467d81f5229a0fb20e8c1d10d8a1b3c97d902283a309c40518475038a128404f86db25f62e340c78289031247546a58803033221749b583d12011028e36d80a281731c0c379862f0171028e051809f038a0a247b082710bfa3dbc367942b04723dac4ea8254814717f4051823882ff290c10040a3813e12f402585fd0bba071413d828908e650ac36d845d13aa028c40187ff10ba22740e8901b2046112c0bf93e31c1d074612b86cf1c36074470a42579ff640047fe879b0896384207dc4bd0d9e03ea0e2c5fd04ae071202ec05d007e50ac7fa405d807e3fd47f9805d0dbe50bc97d8f5f1fde4c2c3ff819d113a4bcc2398fed04d209449388fc50256254a02ec1891fd224dc3fe8801103e20bc1398fc523923f5c9b5805d1fd509ce7f48937100223644728fd70dee3fda033c56f042e140c033867c84d71e6c2f98e5a84d300dc225821080f7130403d859304cf099c2f082658b221db40d140dd8d9e037212ac79b1c35094e296927080d7) (q (ReplayFast.packedGroup 6 0x8c02b80150042017424e81cb0dc2015400a802100ba127403085f30f361b1c2fe851d02523a42011c02125e60172000c0010043008c00a849f039600542fe8023004202bc0324021809a015c02a80150042019c0278051089644744468897030a1fe403f922711ca021a026c055002a17f4011802100ce013402f86df01aa50bc03d8065089611cc030879b0be60fcc03e40238042019c00a8473013a1b6c01185fd0025008e00a847300160194060844b0046313a04ec00b009e4ea402b40218042082400a4021809e00548ec820f00aa002c0108060812f1474908405990660162049c09b047900f601e80e8811b01b414386dd099d0006000829a810f00047d6408380023c6a040c0011e2d01fe0008fae80f700047da406780023ee2032c0011eb101860008fc080bf0004762405d80023eda02bc0011f7d01560008fbc809f00047d8404d80023b02025c0011e3d010604a817101bd00f600a80650036035c367801500ca00dc13788a10052013c070809b049e02641128a2e804312e4010403780360fdc06b401580020052018c79b097217cc668401389de02fc0188001264200940098fc107ee1e6c2f985fd042500c600093211f790096009802380021b3c7e040138a7e002e0008fb2801334840b984030492396a001c0bd00c1000600580130002000c148809f02b10006001801300020094011800b001203bc078808301d21b2c1388e3123a600cc06d80930f321d743fe87ff026e223c0ce889d00c6112c12892710c8e107420f811109e6185c539400380260004012802300160a4404f8031018e08bc25e86cb04e21ff4177807f109646bc23c803f02d6090401e8871012a04ac14480c5049a30a4307841b000500c6005801323b211d426086610d8a0004136911f10aa0a7410b80312672408a018c0130002002c26086610d8a447c47c86930ef2145c25e80c50c1e161c02b8237049619140584013801200040128023001600dc009900d0d96026424f85fd1e063c040188d510c8a19348e0860d02e63f8a018c0090002002c36584bd203e015c018902c806f002404c85fd001600940118f6b0066244c23987fd0ffe223c0ce889d006e407c225825124e22cec20e40378012002c1488099013e017a012c00b00120004450802501323dac57485971fe50096450800b0002004407485970c7600fa011c00b05220024000809f202e09c401180c123b2404c48a880310ba4ce480d40238016002480b80290982161c2fb80010b2a243c223810f2025004e00580550001003e13381a280170024005801b2002003c7fe845b2502243a007c00b0036002480080111ff613042c3849f0bfa1ad4362800f1ec2112c13d80fe801f002400590010036015c24f86b50b0e003c00986730cce092c2a4812d0a2e08547f483b301ed004e005801b0012400424f805708e6401435a86c5097a04b481a82371fd21ff4322824105de19fc3078080801f002c00d802300124004260849f200a1ad4239800f000200447fd85fd0d163fe4089878102ee010403d8fe9007a090400980250a2e15dc0d2924d149e2bea012c00b200a00047fc87810036127c004900109821a2c04f81dd04f60a241318da280270fb43338557022d003e005801b001240042608587093e17f4000868b013e06bc5688023034a11cc0ac8b0524c9002e00480130132020c0128063001600a401b80e50232012c8a6824720da037c0ba800f01e9012e25e8009000203a4019844b12ea2ccc0979438806f004c06b804b0476004c0058029012a00dc000802500c610340048099010603bc25e86c7009a23e43f7805d0ffa200c3ff88731216019c0748479007a09ec36086c30c8a191c3ae80810c1e185c33f820d0fba07048ff820503e902069ed800080cf112ca20405d8026009481a8062809b004c012903700c5012e009800b0052000401f804b0a06046a025c013007e004c04a8001001600a430c804b011a03d2025c013001202642fb804b0b6605cc15580de8097004c005802901020002020c775000100be36383dc8017004c00480990032016c00091b10a3a128c005863b175a028404a9327007e183c3c680f507ba035a005c00b000100960098009013200048ec80e9043a05e409b8799097a2ccc401890b08c22f7c322800b0d79004e004822900264ff480f401380ae00241148013202e2ba40a14013845217f400484730dc250bc04b8f6a801300bc0618009005e239400080250816004c02586cb248203cc1154025802600bc148807100120004365804125d20092020c04d001100be004802f008201368d8802880830024017801325d223947ee930b1002236437b901a805f102c009804b248200bc0338013001223940c486e127fa11cc0d08fde805f004c00485bb0002027c06f852103120dac34b817112ca06e43fe813b024a0104425888f275a00fc07384fd0a524472009c009005e4ba400984bb11ca01347b28f5d081615fc43988d70dee3dba026c00911ca4ba407285bb013e089c0cc80bf020a3fec2bf840b090e201413d9122805f002425d80e9229a228406f80290afe102c43988d70dee035a009c00900264ba445080e88027002402688e500263d940688f5c8027002409f8475129206242dd800104e2202c401890b116619146a88013265200ba026c00901d2) (ReplayFast.packedGroup 6 0xc201409f8006101204ec00304c5026e05d8000805b00ac016409383220002046c1950001020e05480008103000c800407f80063f1a039c0031ff9006e001801a80db1324000406b898e0002034c4c30001015e03480008063000c8028001000601943198469098622ac02b9065002242cc01880172109015e00180650c1e2ba47f4846911563f1c0178ff90022400401880571fb1016602d806b07d20162035cd771afa1f0c6bd406588ce147437a405b8272016c3e187b70fa239a202dc05b0f7e1f2c74f405b9cca1ec4733405980b204846ec8073191501660018dd300e6020a022c00304c1003e000802b098617e42c3800e8087056c000403b8096016a006c02b049e0002001c00127f6000a002c02b0002130c0d2859f0f2e024c03e4003800206f406b80050006037c01d8099001a17cc25c879b00621b14672809511ae236c40f890b142e4d0c07a8645000203f40f4403b8002472c0024035a3960002006c099006a00c42528525012900160dd80008007000c36e80428007001400680030522016c01d804380060014040403b80560004127803a801b0004001800c800b0004015800300b20a4402d84c7019e323c2308651013601ac02180050dba01b403240438002023492980450522000c02d8c8f0ca201a4263809b02661d4c8e5914f00d61184722864d019e016404f8065013a0d3c15c843900fe010c7008e030f8237f204fc00100061b740de407f805601fa04ec02b0216045403fc5a500fd0236015800100061184148805b019e323c3288069098e026c099875300b201ac04681bc800b00040018004808b00ac00082910006016c64784c700b21934067851f038606f2006c00d0089026e00082910006016c189828303ad001600280ac81030004002808080b3000400680588103034c00040658192463a001c5fd00060002030c0010a7e001a02ec8a30001008e0b080cd02a606c40d98c7880271b2c45240079ede017401e8013093e001c0b292ff00c1001e011805d1eb601947b080071ed602047ae91c9030243c4414904e810300f424f80130b1a05cc8ab402380ba3d6c0118f6d00ca3d840038f6b04c63d8c7b7878107e2100c2f9816d02aa097c6e5405d80463db401e92e91eca102c0328f61000e3dac009849f11ca17f47ae86cb097209bc15b82811455005e2c681df0fb5004e0098007004600ac0008f6d1d523a940748f6b09861b2c24f84b90a3a17f4290851f0a2a3d947ad840b00ba3d9c0f18645059a3d740c38609002e4e740b9890d1ec6217c1e8405d8a423d6c28a80e90bfa127c00084c3000e3dac7528ea90056004c032842f28064c1c7b782930f360fdc2f980311cb601747ae8403132e061c0b9860d0a86182474384311d15004e0328f60800f00f40328f6101021b2c13780070a2e1de4349890310be4ce47b74007807a127c2c385f9005613040078001007a01947b0826f01021b2c2fc84c10a92228c2a38f670b2a12d47b7933910aa004c46980ab000e1f7a049c6f1288d021e0c985e28107325c63781471956100c1d587ad195102060118f6c80cb00f4370803d27f2000202ec4e309ca39e2011c03d0046017414892f302921b6c250934900ca026c2618c83079e024c0d1829303a616742cc86a907a619b418c83251d7a100408540238db6008a03fc1a510a1017636d84730bfa017203ec09b0986068a03dc5fd02fd01e625a87de80df242c3ef406782da3f52030cf5d02ce3d6a02fc141238e133202ec4a1161e030427740559f26065402a404b8246012c24f86b4809717f402581ed1db201bc00180808097048c984804b05220c6c18e828d01061c0423781230f361b3c0ec8e1a80af07f400d405587ca02d2026cc931c8e06ac6aa402b81360002011c48d260d0086296844b04ee094200ac3d110ae0bbc425802b0d25002e1f78a8b00f100060108217002a127c2fe800109821ad40e5942b0b0e1b14005805700c2114c00780230ef21a4c481885f0fb100963c98940804714f403384b5001600542fe849f264e1524144826f2672004e137885710aa0bbc469869304421f7a000c01508e617f40008ae900ba127c00980650066008c9fe86e100ce1984028844b0916009456885af010e140c7ca9226804b005424f8001004611cc3708661091a180c02b85fd00aa018436385f30f36058a011c01300ca005423980c10045004e02a801508e617f40108217093e02bc005801300c20fdc22985f30f36009472d829309b630f2012c05500c21e6c2f98015093e00042018997164e2c2c6b2818100fe16349e1817303e60572010c001002a013403282410bfa02bc005806107ee008402a85f30f36362c5858d968043013403280150bfa02bc0058477002601841fb86db00ae009402f802100f5017e00a849f00020134032824108ee17f40098061281602bc00583f700be002c144826f1b01017e00a849f00c2114c2fe84c10b0e003c005804f0a961524144826f1b0631fc6b78d85036241cc0808471034d013e24f85b107560802026c01508e600540008ae900ba00cc038849f0bfa008c060823b27fa072c033805500a2112c03c8d910fe21fbc44c921d0b7a45ea011c0150bfa0004574805d093e243c64a806700aa018422585f3189500869db93d680030004032804f0042002c06e80608043))) (q (ReplayFast.packedGroup 6 0x1b1400280770b5e152c2a480170f320364015808901820f6c03d80490c12181c33f821707ee0134151885510b2234c0ce80210066112c00f8074804301e48094017800217dc03f8587093e00142da81650016003c2d785490a961b1400684731f06016c04680bd013e0d3402c40058bee0004068807f002e11cc2c3849f00fa003c04a804b0022017c043800d000e00140488039042a013c045860b0c0e152c2a4867f01c600847c18083011a00b40fc80468043302c5338022802f024c06e4005802e00040038005001601b4000849f01763e4c1898c0b0042003401a803f07ee161c2fb80870766023c6e38d3500e2063200bc00b0042003401a803f07ee000403f80d10b0e127c03e8095009600442fb805f010e3e0c041801707660ec40478fab1b9a371c071860b0c0e1edc0168dc9008e19cc0f840178002001c00240018bee161c036800b001a001c00b80730152028c056800118b6128c28e89a502ee010499383ab18be1efc621402187560282005c00b01ae004480d401d800e0072005c007019211cc005401f82623f32005c00b02ca001c06480210a42085481680650bfa007c24f80cd009600347f38169202202bc01790228043001c064849f0bfa002c0b2804b00d2003404d80672022183438180211fce16340c385b1009e009c7ea9023026200a2010c00b02ce3f52005c00b000e40ba005c0070192127c034800d00660084290806501a600c48118fe700fe014422591ed0d8a3fdc057902d011e4c9c80880bb00161e5c10b8024806300840328521000e03242fe849f0096031c22d80f125f60174017902d01be404400380c90bfa102c7f3865b0aee04ac7678829043100860698007019217f40068473013601fc3628069093e00840c3804b1faa04c4014902301e2033c0428645009e40b40b984b901be2c5c42a885b11a620bc35e81bf0b8a06da014c007019211cc034849f030e16342fe800d0066014422582510fe21fbc447889917a245ec281852d186608042b6817301762c12010c00d000e03242058fd502623f9c166902d00ba003c0109022803b004480c40198c9a032a006c0610079001e253800d007a17f4003400d80621b6c00c8063096a014406b80550036048c362800d25e60264014879b0896489c03787f6803300c436d8019014617b401880d50a5a1b6c06b801b0d8a02e40bc85d501321e6c25c85d100de236a00cc031024601ac36d8019094e02ac00e8187008502ae01886db0145029e06d8135040e02d2018c0310036005c06b8055007a02ac367826f026230bc5f480a7018601c2057c44b0066102c2bf8ecf243a1fbc446889b04a210742fe81032701024e2c9809300d2137406c91c7270e030204dc32b063201c424b40078136001c05f404d815e013463d81ad193d02be095804d036a06a46af40ad819200a2055c0a30079029e18a8313014d01c60388144808f01c402340a380e202da003c477000d026e04d8006805f00bc06540058b5a001203dc04b00f500963c78024803b121400e403980da00e204ac49f01dd024624f80ea80830104074400f893e003a043c06d010d023e0d78016811721ec00b408581262ec203fc069260d01de568801680e71b3c00d402b80da00aa032c8e5002d017e036894a80ab005c04a404f8c1207ea020c02b00a900fe039801b007e00dc01980690076112c02880410fe2226c03b812b00fe17f4290804f0102161c0cb808f0a2e32142f089d10ae1013e00d8051006e112c25980910869010601f807f008200fc052804f010202bc058888f006e112c019803b011e02b4172921c809f0104052857f24390106472801a807f00fc0398051006e112c91380810fde226401b801b093e014422593ef001d00fe03980d3003611cc01b844b0b7601a424f85fd01d250ca01bc0ab0022006a018c069014500be0ba864d0c19005e017801700c500be01e8071016e039c062402780ae01ac08440178036005c90c803d007e005c90a811f01d9005e0148017007a296c8864017807e00a4064803d00e202dc31a80170a42022c1ef8037014203e45f94017819203840728175008203d458d800d01310046018805f07ee005c89e8007004e086c24e806925d2012c03286330c6e18a4234860f0bfa14743308011025202cc333866b20563f440178b231b1a013c806405f802e00448164017806244f40038027043601a497480650c1e017c7ea801703aa3f9a02fc5f30b7600c489e8007004e086c24e806908d201942fe851d0cc204a43358126804f4ba40188ae9227a001c034805f010a0fdc7e28027002e3f5a042cae91fed017e57480111fe5000602f800080ab0154000400380060212078c1e3000101f603e8000810f021c000402580060092015c02b04c900de001803681df00ac0c5400980060022075c02b022503a6015829281cf000c8c1800081bf000c124405380a6000206ec4cd0001036e001899681b300ac0f040d5846a0002069c00320090346a018000819b2c3c00040cb85e60002047c08f0001032600080030299031e4198000818b323c00040c380063902060d34f000102fe93a8000817b000c83940bb8056069205cc91b000102de00180ca816b02dc00040b180063b6a057c0031dad02b600190028157000c7fd40a980061b8a053c003050d02960018fd88143) (q (ReplayFast.packedGroup 4 0x102c034849f0bfa031c02980f10a7603a4296864d010212e42f9879b151237c405282a70139000e001800909460012004c007015900160068003000e002c0548073012e01140518c1e8007002400880010016000c00e901709721e6c13787df121a217c99c4003801601a4000849f01d217f400383f701a2000c007902a800700240018165001600341fb80330bfa127c025800101a211cc0098f03162e005442b900d05de223c306869300321de4002926f0b65004e00583f700d2000424f80e90bfa003e2f9826b0f3604d41378e1880131b1403f40038016001c00683f70bfa127c02580010006015c063890f01e219143268009205609bc08f8b171fe6215c42a82ef11a64f5c34986bf201a1ec4007860c8013002c0348001093e03a42fe85f304d61e6c00480a6801f001c00592fb01e2195432d865f00d2000424f80e90bfa003c04e83b3017a016a007cdc703e20e8c0504003801600341fb8005089611cc00580690002127c07485fd000e003c0018013014202746e24013802637146e983ab0f623762009c3b3017a392c3d88e468007001c0058d0319ea334c3d880031a0900160039021000a4e6458b400f93963932002c0070002002c8108013203d0006005800d00da161c2fb805f006a00fc0008011093e003c03e807f08e6) (ReplayFast.packedGroup 0 0x2002c0068007000600ec01b801b007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38352 : (runProg 6 (evenMask 217) (s38352,get4 s38352 0) p38352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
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
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h22 h38 h46 h52 h55 h70 h80 h85 h108 h110 h116 h119 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3386,(R (R Z6977 u6 6) u70 70),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),Z4186,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z4772 u8 8),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2490 57),(R Z5507 u22 22),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z172,Z3598,Z7335,Z172⟩,⟨Z1180,(R Z4330 u22 22),Z1180,Z1180⟩,⟨(R u101 Z1890 101),Z4939,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2698 116),Z5798,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z504,Z3816,Z504,Z504⟩,⟨Z1353,Z4498,Z1353,Z1353⟩,⟨Z2112,Z5145,Z2112,Z2112⟩,⟨(R u121 Z2941 121),(R (R Z6082 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z728 16),(R Z4030 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1512,Z4638,Z1512,Z1512⟩,⟨(R u37 Z2294 37),Z5329,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3173,Z6759,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3445,(R (R Z7006 u6 6) u70 70),(R u65 Z28 65)⟩,⟨Z1010,Z4222,Z1010,Z1010⟩,⟨Z1736,(R (R Z4810 u8 8) u22 22),Z1736,Z1736⟩,⟨(R Z2564 u52 52),Z5599,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3658,Z7523,(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1226 u8 8),(R Z4368 u22 22),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1934 101),Z5020,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2792,(R (R Z5878 u6 6) u70 70),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z550 91),Z3859,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),Z4532,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z5177,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 Z2974 121),Z6194,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z776,Z4070,Z776,Z776⟩,⟨Z1537,Z4670,Z1537,Z1537⟩,⟨(R u110 Z2367 110),(R Z5428 u22 22),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R u55 Z3226 55),(R Z6847 u128 128),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3510,Z7113,(R u65 Z69 65)⟩,⟨(R u116 Z1031 116),Z4260,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1814,(R Z4854 u8 8),Z1814,Z1814⟩,⟨Z2586,Z5704,Z2586,Z2586⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3713,Z7738,(R (R Z400 u70 70) u80 80)⟩,⟨Z1245,Z4412,Z1245,Z1245⟩,⟨(R u101 Z1986 101),(R Z5073 u22 22),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u55 (R Z2829 u53 53) 55),(R (R Z6030 u6 6) u70 70),(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨(R u108 Z607 108),Z3881,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1403 27),Z4572,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2205 108),(R Z5219 u22 22),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6495,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z830,Z4116,Z830,Z830⟩,⟨(R u27 Z1554 27),Z4702,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2388,(R Z5452 u22 22),Z2388,Z2388⟩,⟨Z3275,(R (R (R Z6900 u6 6) u70 70) u128 128),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,Z7229,(R u65 Z117 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4296,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z4904,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2681 116),Z5748,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3763,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,Z4448,Z1307,Z1307⟩,⟨Z2055,(R Z5101 u22 22),Z2055,Z2055⟩,⟨(R u116 Z2904 116),(R (R Z6058 u6 6) u70 70),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z669,(R Z3994 u8 8),Z669,Z669⟩,⟨(R u21 Z1461 21),Z4604,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2264 108),Z5276,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3124 57),(R (R Z6719 u6 6) u70 70),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z920,Z4152,Z920,Z920⟩,⟨(R u91 Z1592 91),Z4732,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2429,(R Z5479 u22 22),Z2429,Z2429⟩,⟨Z3326,(R (R Z6924 u6 6) u70 70),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,(R (R Z6983 u6 6) u70 70),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),(R Z4195 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1659,(R Z4783 u8 8),Z1659,Z1659⟩,⟨(R u121 Z2525 121),Z5535,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z181,Z3613,Z7343,Z181⟩,⟨(R (R Z1197 u85 85) u119 119),(R Z4338 u22 22),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1894 101),(R Z4959 u22 22),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2748 u85 85) u119 119),Z5833,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨Z509,Z3823,Z509,Z509⟩,⟨Z1357,Z4508,Z1357,Z1357⟩,⟨(R (R Z2138 u44 44) u46 46),Z5158,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨Z2946,(R (R Z6091 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z733 16),(R Z4038 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1523,Z4646,Z1523,Z1523⟩,⟨(R u110 (R u101 Z2307 101) 110),Z5363,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u110 Z3192 110),Z6774,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3469,(R (R (R Z7015 u6 6) u70 70) u128 128),(R u65 Z32 65)⟩,⟨(R Z1014 u52 52),Z4232,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1761,(R Z4816 u8 8),Z1761,Z1761⟩,⟨(R u116 Z2570 116),Z5605,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z331,Z3668,Z7543,Z331⟩,⟨Z1231,Z4378,Z1231,Z1231⟩,⟨Z1958,Z5040,Z1958,Z1958⟩,⟨Z2800,(R (R Z5956 u6 6) u70 70),Z2800,Z2800⟩⟩,⟨⟨Z560,Z3863,Z560,Z560⟩,⟨(R u91 Z1391 91),Z4540,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 Z2161 110),Z5188,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z2978 121),Z6264,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4082,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1541,Z4678,Z1541,Z1541⟩,⟨(R u110 Z2371 110),(R Z5432 u22 22),(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R Z3260 u128 128),Z6860,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3517,Z7128,Z88⟩,⟨(R u116 Z1035 116),Z4268,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1819,(R Z4858 u8 8),Z1819,Z1819⟩,⟨(R u55 Z2613 55),Z5714,(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨(R Z404 u80 80),Z3719,(R Z7762 u128 128),(R Z404 u80 80)⟩,⟨Z1249,Z4420,Z1249,Z1249⟩,⟨(R u101 Z1999 101),Z5081,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u55 Z2862 55),(R (R Z6036 u6 6) u70 70),(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨Z621,Z3891,Z621,Z621⟩,⟨(R u91 Z1423 91),Z4580,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2252 108),Z5230,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6540,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z859 65),Z4124,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z4710,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2398,(R Z5461 u22 22),Z2398,Z2398⟩,⟨Z3279,(R (R Z6906 u6 6) u70 70),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,Z7239,(R u65 Z127 65)⟩,⟨Z1148,Z4304,Z1148,Z1148⟩,⟨(R u116 Z1856 116),Z4908,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2685 116),Z5752,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z471,Z3776,Z471,Z471⟩,⟨Z1327,Z4458,Z1327,Z1327⟩,⟨Z2059,Z5116,Z2059,Z2059⟩,⟨(R u57 Z2920 57),(R (R Z6062 u6 6) u70 70),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u16 Z674 16),(R Z4006 u8 8),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R Z1494 u85 85),Z4612,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2268 108),Z5308,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3137 121),(R (R Z6723 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z927,Z4160,Z927,Z927⟩,⟨Z1606,(R Z4747 u8 8),Z1606,Z1606⟩,⟨Z2433,(R Z5487 u22 22),Z2433,Z2433⟩,⟨Z3337,(R (R Z6947 u6 6) u70 70),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R (R (R Z6991 u6 6) u70 70) u128 128),(R u65 Z20 65)⟩,⟨(R u91 Z980 91),Z4200,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4799 u8 8) u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2547,Z5550,Z2547,Z2547⟩⟩,⟨⟨Z189,Z3635,Z7357,Z189⟩,⟨Z1201,(R Z4348 u22 22),Z1201,Z1201⟩,⟨(R u101 Z1898 101),Z4988,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u53 53),Z5849,(R (R (R Z2776 u22 22) u38 38) u53 53),(R (R (R Z2776 u22 22) u38 38) u53 53)⟩⟩,⟨⟨(R u27 Z522 27),Z3833,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),Z4516,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2142 u46 46),Z5165,(R Z2142 u46 46),(R Z2142 u46 46)⟩,⟨(R u57 Z2950 57),Z6114,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z765,(R Z4046 u8 8),Z765,Z765⟩,⟨Z1528,Z4654,Z1528,Z1528⟩,⟨(R u101 Z2316 101),Z5375,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3202,Z6820,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3475,Z7037,(R u1 Z38 1)⟩,⟨(R u116 Z1019 116),Z4244,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1773,(R Z4824 u8 8),Z1773,Z1773⟩,⟨(R u116 Z2578 116),Z5649,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z348,Z3691,(R Z7659 u128 128),Z348⟩,⟨Z1237,Z4392,Z1237,Z1237⟩,⟨(R u37 Z1962 37),(R Z5058 u22 22),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2804,Z5993,Z2804,Z2804⟩⟩,⟨⟨(R u16 Z576 16),Z3870,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1395 27),Z4548,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2191 u44 44),(R Z5193 u22 22),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2982 121),Z6368,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z790 16),Z4096,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1545,Z4686,Z1545,Z1545⟩,⟨(R u110 Z2377 110),(R Z5439 u22 22),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3267,(R (R Z6887 u6 6) u70 70),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R Z7171 u128 128),(R u1 Z92 1)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z4276,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z4867 u8 8),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2630 116),Z5725,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3735,(R Z7775 u128 128),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4430,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2032 u38 38),(R Z5091 u22 22),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u55 Z2869 55),(R (R Z6046 u6 6) u70 70),(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨(R Z639 u5 5),(R Z3980 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1427 91),Z4588,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2256 108),Z5236,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6584,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z887,Z4134,Z887,Z887⟩,⟨(R u27 Z1571 27),Z4718,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2407,(R Z5465 u22 22),Z2407,Z2407⟩,⟨Z3283,(R (R Z6912 u6 6) u70 70),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z7252,Z141⟩,⟨(R u55 Z1158 55),Z4312,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u116 Z1860 116),Z4915,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2690 116),Z5767,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z480,Z3784,Z480,Z480⟩,⟨Z1331,Z4466,Z1331,Z1331⟩,⟨Z2063,Z5126,Z2063,Z2063⟩,⟨(R u121 Z2931 121),(R (R Z6066 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4014 u8 8),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1499 u85 85),Z4620,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2272 108),(R Z5315 u22 22),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3144 121),Z6731,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z931,Z4170,Z931,Z931⟩,⟨Z1621,(R Z4754 u8 8),Z1621,Z1621⟩,⟨(R u16 Z2444 16),(R Z5493 u22 22),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3352,(R (R Z6951 u6 6) u70 70),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,(R (R Z6998 u6 6) u70 70),(R u65 Z24 65)⟩,⟨Z995,Z4212,Z995,Z995⟩,⟨Z1712,(R (R Z4804 u8 8) u22 22),Z1712,Z1712⟩,⟨Z2560,Z5571,Z2560,Z2560⟩⟩,⟨⟨Z193,Z3642,Z7512,Z193⟩,⟨Z1219,(R Z4360 u22 22),Z1219,Z1219⟩,⟨(R u101 Z1903 101),Z5006,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2781,Z5869,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z541 91),Z3840,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),Z4524,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2147 108),Z5172,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2954 57),Z6134,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4060,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1532,Z4662,Z1532,Z1532⟩,⟨(R u110 Z2356 110),(R Z5420 u22 22),(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨Z3211,Z6830,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,Z7083,(R u1 Z45 1)⟩,⟨Z1027,Z4252,Z1027,Z1027⟩,⟨Z1799,(R Z4849 u8 8),Z1799,Z1799⟩,⟨(R u116 Z2582 116),Z5662,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z385,Z3707,Z7702,Z385⟩,⟨Z1241,Z4404,Z1241,Z1241⟩,⟨(R u55 (R u37 Z1972 37) 55),Z5066,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u55 Z2815 55),Z6010,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R Z589 u44 44),Z3876,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1399 27),Z4560,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2197 108),(R Z5213 u22 22),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6454,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4108,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1549,Z4694,Z1549,Z1549⟩,⟨(R u110 Z2381 110),(R Z5446 u22 22),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3271,(R (R Z6892 u6 6) u70 70),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3547,Z7204,(R u1 Z103 1)⟩,⟨Z1136,Z4284,Z1136,Z1136⟩,⟨(R u116 Z1847 116),(R Z4884 u8 8),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2677 116),Z5736,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3754,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4438,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z5096 u22 22),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2879,(R (R Z6054 u6 6) u70 70),Z2879,Z2879⟩⟩,⟨⟨Z645,(R Z3986 u8 8),Z645,Z645⟩,⟨Z1447,Z4596,Z1447,Z1447⟩,⟨(R u108 Z2260 108),Z5264,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3111 57),(R (R Z6713 u6 6) u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z910,Z4144,Z910,Z910⟩,⟨(R u91 Z1585 91),Z4724,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2420,(R Z5471 u22 22),Z2420,Z2420⟩,⟨Z3317,(R (R Z6920 u6 6) u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3589,Z7310,(R Z164 u8 8)⟩,⟨(R u55 (R u21 Z1163 21) 55),(R Z4320 u22 22),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z4926,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2694 116),Z5773,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z488,Z3810,Z488,Z488⟩,⟨Z1349,Z4480,Z1349,Z1349⟩,⟨(R u57 Z2083 57),Z5140,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2935 121),(R (R Z6070 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z724,(R Z4022 u8 8),Z724,Z724⟩,⟨Z1504,Z4628,Z1504,Z1504⟩,⟨Z2276,(R Z5323 u22 22),Z2276,Z2276⟩,⟨Z3158,Z6740,Z3158,Z3158⟩⟩,⟨⟨Z935,Z4178,Z935,Z935⟩,⟨Z1634,(R Z4765 u8 8),Z1634,Z1634⟩,⟨(R u110 Z2463 110),(R Z5503 u22 22),(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3359,(R (R Z6971 u6 6) u70 70),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,(R (R Z6979 u6 6) u70 70),(R u1 Z6 1)⟩,⟨(R u91 Z964 91),Z4188,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z4774 u8 8),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2511 u53 53),(R Z5508 u22 22),(R Z2511 u53 53),(R Z2511 u53 53)⟩⟩,⟨⟨Z175,Z3599,Z7338,Z175⟩,⟨Z1182,(R Z4332 u22 22),Z1182,Z1182⟩,⟨(R u101 Z1891 101),Z4948,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2699 116),Z5819,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,⟨Z1354,Z4500,Z1354,Z1354⟩,⟨Z2117,Z5150,Z2117,Z2117⟩,⟨(R u121 Z2942 121),(R (R Z6084 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4032 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1513,Z4640,Z1513,Z1513⟩,⟨(R u37 Z2296 37),Z5333,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3180,Z6761,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3446,(R (R (R Z7008 u6 6) u70 70) u128 128),(R u65 Z29 65)⟩,⟨(R Z1011 u52 52),Z4224,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1737 u38 38),(R (R Z4811 u8 8) u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2565 u52 52),Z5601,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3661,Z7526,(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4370,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z5025,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2794,(R (R Z5953 u6 6) u70 70),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z554 91),Z3860,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),Z4534,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2157 108),Z5179,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2975 121),Z6196,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4072,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1538,Z4672,Z1538,Z1538⟩,⟨(R u110 Z2368 110),(R Z5429 u22 22),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3234,Z6851,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,(R Z7117 u128 128),(R u65 Z70 65)⟩,⟨Z1032,Z4262,Z1032,Z1032⟩,⟨Z1815,(R Z4855 u8 8),Z1815,Z1815⟩,⟨Z2592,Z5708,Z2592,Z2592⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3715,(R Z7740 u128 128),(R (R Z401 u70 70) u80 80)⟩,⟨Z1246,Z4414,Z1246,Z1246⟩,⟨(R u101 Z1988 101),Z5075,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u55 (R Z2830 u53 53) 55),(R (R Z6031 u6 6) u70 70),(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨(R u108 Z611 108),Z3883,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1404 27),Z4574,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2222,(R Z5220 u22 22),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6534,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4118,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1558 27),Z4704,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2389,(R Z5453 u22 22),Z2389,Z2389⟩,⟨Z3276,(R (R Z6901 u6 6) u70 70),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,Z7230,(R u65 Z118 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4298,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u108 Z1853 108),Z4905,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2682 116),Z5749,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z455,Z3769,Z455,Z455⟩,⟨Z1318,Z4450,Z1318,Z1318⟩,⟨Z2056,Z5102,Z2056,Z2056⟩,⟨(R (R Z2909 u119 119) u128 128),(R (R Z6059 u6 6) u70 70),(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨Z670,(R Z3996 u8 8),Z670,Z670⟩,⟨(R u21 Z1467 21),Z4606,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2265 108),Z5294,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3129 u53 53),(R (R Z6720 u6 6) u70 70),(R Z3129 u53 53),(R Z3129 u53 53)⟩⟩,⟨⟨Z921,Z4154,Z921,Z921⟩,⟨(R u91 Z1596 91),(R Z4737 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2430,(R Z5480 u22 22),Z2430,Z2430⟩,⟨Z3327,(R (R Z6927 u6 6) u70 70),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,(R (R Z6984 u6 6) u70 70),(R u1 Z15 1)⟩,⟨(R u91 Z973 91),(R Z4196 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4784 u8 8) u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2532 121),Z5541,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z184,Z3620,Z7344,Z184⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z4342 u22 22),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u101 Z1895 101),(R Z4964 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,Z5846,Z2753,Z2753⟩⟩,⟨⟨Z510,Z3824,Z510,Z510⟩,⟨Z1358,Z4510,Z1358,Z1358⟩,⟨(R (R Z2139 u44 44) u46 46),Z5162,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u57 Z2947 57),(R (R Z6092 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z739,(R Z4040 u8 8),Z739,Z739⟩,⟨(R Z1524 u22 22),Z4648,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z5366,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3193,Z6797,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3470,(R (R Z7028 u6 6) u70 70),(R u65 Z33 65)⟩,⟨(R Z1015 u52 52),Z4238,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1762,(R Z4819 u8 8),Z1762,Z1762⟩,⟨(R u116 Z2571 116),Z5607,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z334,Z3670,Z7633,Z334⟩,⟨Z1232,Z4380,Z1232,Z1232⟩,⟨(R u37 Z1959 37),Z5041,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2801,Z5958,Z2801,Z2801⟩⟩,⟨⟨Z565,Z3864,Z565,Z565⟩,⟨(R u91 Z1392 91),Z4542,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2162 110),Z5190,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 Z2979 121),Z6362,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4084,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1542,Z4680,Z1542,Z1542⟩,⟨(R u110 Z2374 110),(R Z5433 u22 22),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R (R Z3262 u119 119) u128 128),Z6875,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,Z7142,(R u1 Z89 1)⟩,⟨Z1036,Z4270,Z1036,Z1036⟩,⟨Z1822,(R Z4861 u8 8),Z1822,Z1822⟩,⟨(R Z2618 u52 52),Z5715,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3721,(R Z7767 u128 128),(R (R Z405 u70 70) u80 80)⟩,⟨Z1250,Z4424,Z1250,Z1250⟩,⟨Z2011,(R Z5088 u22 22),Z2011,Z2011⟩,⟨(R u55 Z2863 55),(R (R Z6038 u6 6) u70 70),(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z628,(R Z3974 u8 8),Z628,Z628⟩,⟨(R u91 Z1424 91),Z4582,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2253 108),Z5231,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3074 u52 52),Z6552,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u65 Z866 65),Z4126,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z4712,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2401,(R Z5462 u22 22),Z2401,Z2401⟩,⟨Z3280,(R (R Z6907 u6 6) u70 70),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,Z7243,(R u65 Z129 65)⟩,⟨(R u21 Z1150 21),Z4306,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z1857,Z4910,Z1857,Z1857⟩,⟨(R u116 Z2686 116),Z5754,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z472,Z3780,Z472,Z472⟩,⟨Z1328,Z4460,Z1328,Z1328⟩,⟨Z2060,Z5120,Z2060,Z2060⟩,⟨(R u57 Z2926 57),(R (R Z6063 u6 6) u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z677,(R Z4008 u8 8),Z677,Z677⟩,⟨(R Z1495 u85 85),Z4614,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2269 108),Z5309,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3138 121),(R (R Z6726 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z928,Z4162,Z928,Z928⟩,⟨(R u16 Z1616 16),(R Z4748 u8 8),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2434,(R Z5488 u22 22),Z2434,Z2434⟩,⟨Z3339,(R (R Z6948 u6 6) u70 70),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R (R Z6992 u6 6) u70 70),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z4202,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4801 u8 8) u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2548,Z5559,Z2548,Z2548⟩⟩,⟨⟨Z190,Z3637,Z7362,Z190⟩,⟨Z1206,(R Z4354 u22 22),Z1206,Z1206⟩,⟨(R u101 Z1899 101),Z5002,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u53 53),Z5850,(R (R (R Z2777 u22 22) u38 38) u53 53),(R (R (R Z2777 u22 22) u38 38) u53 53)⟩⟩,⟨⟨(R u27 Z528 27),Z3835,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1379 91),Z4518,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2143 u44 44) u46 46),Z5168,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z2951 57),Z6116,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z768,(R Z4048 u8 8),Z768,Z768⟩,⟨Z1529,Z4656,Z1529,Z1529⟩,⟨(R u101 Z2317 101),Z5381,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u110 Z3203 110),Z6821,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z7041,(R u1 Z39 1)⟩,⟨Z1021,Z4246,Z1021,Z1021⟩,⟨Z1786,(R Z4827 u8 8),Z1786,Z1786⟩,⟨(R u116 Z2579 116),Z5656,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z349,Z3692,Z7679,Z349⟩,⟨Z1238,Z4394,Z1238,Z1238⟩,⟨(R u37 Z1969 37),Z5061,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2805,Z5996,Z2805,Z2805⟩⟩,⟨⟨(R u16 Z577 16),Z3873,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1396 27),Z4550,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2193 u44 44),(R Z5208 u22 22),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,Z6372,Z2998,Z2998⟩⟩,⟨⟨(R u16 Z793 16),Z4100,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1546,Z4688,Z1546,Z1546⟩,⟨(R u110 Z2378 110),(R Z5440 u22 22),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3268,(R (R Z6889 u6 6) u70 70),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3525,Z7178,(R u1 Z99 1)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z4278,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z4869 u8 8),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2646 u119 119),Z5732,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u1 Z415 1),Z3739,Z7788,(R u1 Z415 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4432,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5092 u22 22),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2873,(R (R Z6047 u6 6) u70 70),Z2873,Z2873⟩⟩,⟨⟨(R Z640 u5 5),(R Z3982 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1428 91),Z4590,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2257 108),Z5246,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6590,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z898,Z4136,Z898,Z898⟩,⟨(R u27 Z1572 27),Z4719,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2414,(R Z5466 u22 22),Z2414,Z2414⟩,⟨Z3284,(R (R Z6914 u6 6) u70 70),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z161,Z3577,Z7254,Z161⟩,⟨(R u21 Z1160 21),(R Z4314 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z4917,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2691 116),Z5768,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z481,Z3786,Z481,Z481⟩,⟨Z1344,Z4468,Z1344,Z1344⟩,⟨(R u57 Z2067 57),Z5136,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),(R (R Z6067 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4016 u8 8),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1500,Z4622,Z1500,Z1500⟩,⟨(R u108 Z2273 108),(R Z5318 u22 22),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3149 121),Z6736,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z932,Z4172,Z932,Z932⟩,⟨(R u16 Z1622 16),(R Z4757 u8 8),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u16 Z2445 16),(R Z5496 u22 22),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3353,(R (R Z6954 u6 6) u70 70),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R (R (R Z7000 u6 6) u70 70) u128 128),(R u65 Z25 65)⟩,⟨Z1001,Z4214,Z1001,Z1001⟩,⟨Z1726,(R (R Z4805 u8 8) u22 22),Z1726,Z1726⟩,⟨Z2561,Z5583,Z2561,Z2561⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3644,Z7513,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1223 u22 22),(R Z4362 u22 22),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u101 Z1904 101),Z5008,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2786,Z5870,Z2786,Z2786⟩⟩,⟨⟨(R u91 Z544 91),Z3841,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),Z4526,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2150 110),Z5174,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 Z2955 57),Z6150,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4062 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1533,Z4664,Z1533,Z1533⟩,⟨(R u110 Z2358 110),(R Z5421 u22 22),(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u55 Z3219 55),Z6836,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,Z7085,(R u65 Z63 65)⟩,⟨(R u116 Z1028 116),(R Z4254 u22 22),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1811,(R Z4850 u8 8),Z1811,Z1811⟩,⟨(R u116 Z2583 116),Z5668,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z386,Z3708,Z7709,Z386⟩,⟨Z1242,Z4406,Z1242,Z1242⟩,⟨(R u37 Z1973 37),Z5069,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u55 Z2824 55),Z6018,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R u108 Z595 108),Z3877,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1400 27),Z4562,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2198 108),(R Z5214 u22 22),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6456,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4110,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1550,Z4696,Z1550,Z1550⟩,⟨Z2382,(R Z5447 u22 22),Z2382,Z2382⟩,⟨Z3272,(R (R Z6893 u6 6) u70 70),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3548,Z7205,(R u1 Z104 1)⟩,⟨Z1139,Z4286,Z1139,Z1139⟩,⟨(R u108 Z1849 108),(R Z4885 u8 8),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2678 116),Z5737,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3755,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4442,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2047,(R Z5098 u22 22),Z2047,Z2047⟩,⟨(R u116 Z2897 116),(R (R Z6055 u6 6) u70 70),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z665,(R Z3988 u8 8),Z665,Z665⟩,⟨(R u21 Z1449 21),Z4598,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2261 108),Z5265,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3112 57),(R (R Z6714 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z911,Z4146,Z911,Z911⟩,⟨(R u91 Z1586 91),Z4726,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2424,(R Z5472 u22 22),Z2424,Z2424⟩,⟨Z3319,(R (R Z6921 u6 6) u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z165,Z3591,Z7312,Z165⟩,⟨(R u55 (R u21 Z1164 21) 55),(R Z4324 u22 22),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u37 Z1879 37),Z4927,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2695 116),Z5782,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z497,Z3811,Z497,Z497⟩,⟨Z1350,Z4486,Z1350,Z1350⟩,⟨(R u121 Z2093 121),Z5141,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2936 121),(R (R Z6071 u6 6) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z725 16),(R Z4024 u8 8),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1506,Z4630,Z1506,Z1506⟩,⟨(R u37 Z2287 37),(R Z5324 u22 22),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3160,Z6743,Z3160,Z3160⟩⟩,⟨⟨Z936,Z4180,Z936,Z936⟩,⟨Z1643,(R Z4767 u8 8),Z1643,Z1643⟩,⟨(R u108 Z2466 108),(R Z5504 u22 22),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3382,(R (R Z6972 u6 6) u70 70),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3390,(R (R (R Z6981 u6 6) u70 70) u128 128),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z4190,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z4777 u8 8),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2516 121),Z5510,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z176,Z3602,Z7340,Z176⟩,⟨(R Z1195 u85 85),(R Z4334 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1892 101),(R Z4955 u22 22),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2732 101),Z5820,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z507,Z3818,Z507,Z507⟩,⟨Z1355,Z4502,Z1355,Z1355⟩,⟨Z2126,Z5155,Z2126,Z2126⟩,⟨(R u121 Z2943 121),(R (R Z6089 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z731 16),(R Z4034 u8 8),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1519,Z4642,Z1519,Z1519⟩,⟨(R Z2299 u46 46),Z5337,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R Z3181 u46 46),(R Z6763 u128 128),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3447,(R (R Z7011 u6 6) u70 70),(R u65 Z30 65)⟩,⟨(R Z1012 u52 52),Z4226,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1759,(R (R Z4812 u8 8) u22 22),Z1759,Z1759⟩,⟨(R Z2567 u52 52),Z5602,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3663,Z7528,(R (R Z324 u5 5) u8 8)⟩,⟨Z1229,Z4372,Z1229,Z1229⟩,⟨(R u101 Z1937 101),Z5038,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2795,(R (R Z5954 u6 6) u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u91 Z557 91),Z3861,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1389 91),Z4536,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2158 108),Z5180,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2976 121),Z6202,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4078,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1539,Z4674,Z1539,Z1539⟩,⟨(R u110 Z2369 110),(R Z5430 u22 22),(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨(R (R Z3258 u119 119) u128 128),Z6853,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3514,Z7118,(R u65 Z71 65)⟩,⟨(R u116 Z1033 116),Z4264,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1817,(R Z4856 u8 8),Z1817,Z1817⟩,⟨Z2594,Z5709,Z2594,Z2594⟩⟩,⟨⟨(R Z402 u70 70),Z3716,Z7745,(R Z402 u70 70)⟩,⟨Z1247,Z4416,Z1247,Z1247⟩,⟨(R u101 Z1995 101),Z5077,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2859,(R (R Z6032 u6 6) u70 70),Z2859,Z2859⟩⟩,⟨⟨(R Z612 u80 80),Z3886,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1421 91),Z4576,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2250 108),(R Z5221 u22 22),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6536,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4120,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1559 27),Z4706,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2392,(R Z5454 u22 22),Z2392,Z2392⟩,⟨Z3277,(R (R Z6903 u6 6) u70 70),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,Z7235,(R u65 Z125 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4300,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u116 Z1854 116),(R Z4906 u22 22),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2683 116),Z5750,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z459,Z3773,Z459,Z459⟩,⟨Z1319,Z4454,Z1319,Z1319⟩,⟨Z2057,Z5105,Z2057,Z2057⟩,⟨(R u57 Z2916 57),(R (R Z6060 u6 6) u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z671,(R Z3998 u8 8),Z671,Z671⟩,⟨Z1470,Z4608,Z1470,Z1470⟩,⟨(R u108 Z2266 108),Z5297,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3132 121),(R (R Z6721 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z922,Z4156,Z922,Z922⟩,⟨(R u91 Z1597 91),(R Z4738 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2431,(R Z5481 u22 22),Z2431,Z2431⟩,⟨Z3331,(R (R Z6929 u6 6) u70 70),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3415,(R (R Z6987 u6 6) u70 70),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z977 91),Z4198,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4788 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2537,Z5546,Z2537,Z2537⟩⟩,⟨⟨Z185,Z3632,Z7348,Z185⟩,⟨(R Z1199 u119 119),(R Z4344 u22 22),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1896 101),(R Z4965 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2764,Z5847,Z2764,Z2764⟩⟩,⟨⟨Z511,Z3825,Z511,Z511⟩,⟨(R u27 Z1364 27),Z4512,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2140 u44 44) u46 46),Z5163,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2948 57),(R (R (R Z6098 u6 6) u70 70) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z761,(R Z4042 u8 8),Z761,Z761⟩,⟨(R Z1526 u22 22),Z4650,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z5370,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u110 Z3194 110),Z6801,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3471,(R (R (R Z7030 u6 6) u70 70) u128 128),(R u65 Z34 65)⟩,⟨Z1016,Z4240,Z1016,Z1016⟩,⟨Z1763,(R Z4820 u8 8),Z1763,Z1763⟩,⟨Z2573,Z5616,Z2573,Z2573⟩⟩,⟨⟨Z346,Z3689,Z7640,Z346⟩,⟨Z1235,Z4384,Z1235,Z1235⟩,⟨(R u37 Z1960 37),Z5051,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2802,Z5990,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z566 16),Z3866,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1393 91),Z4544,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2170,Z5191,Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z6364,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4088,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1543,Z4682,Z1543,Z1543⟩,⟨(R u110 Z2375 110),(R Z5434 u22 22),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3265,(R (R Z6884 u6 6) u70 70),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,(R Z7144 u128 128),(R u1 Z90 1)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z4272,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨Z1825,(R Z4862 u8 8),Z1825,Z1825⟩,⟨(R u116 Z2623 116),Z5716,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z406,Z3722,Z7771,Z406⟩,⟨Z1252,Z4426,Z1252,Z1252⟩,⟨Z2016,(R Z5089 u22 22),Z2016,Z2016⟩,⟨(R u55 Z2867 55),(R (R Z6040 u6 6) u70 70),(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨Z634,(R Z3976 u8 8),Z634,Z634⟩,⟨(R u91 Z1425 91),Z4584,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2254 108),Z5233,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6572,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z878 u85 85),Z4128,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1566 27),Z4714,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2404,(R Z5463 u22 22),Z2404,Z2404⟩,⟨Z3281,(R (R Z6908 u6 6) u70 70),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,Z7245,(R u65 Z130 65)⟩,⟨(R u21 Z1151 21),Z4308,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z4912,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2687 116),Z5760,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z475,Z3782,Z475,Z475⟩,⟨Z1329,Z4462,Z1329,Z1329⟩,⟨Z2061,Z5123,Z2061,Z2061⟩,⟨(R u57 Z2929 57),(R (R Z6064 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4010 u8 8),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1496,Z4616,Z1496,Z1496⟩,⟨(R u108 Z2270 108),Z5312,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3142 121),(R (R Z6728 u6 6) u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z929,Z4164,Z929,Z929⟩,⟨(R u16 Z1618 16),(R Z4752 u8 8),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2435,(R Z5490 u22 22),Z2435,Z2435⟩,⟨Z3341,(R (R Z6949 u6 6) u70 70),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R (R Z6993 u6 6) u70 70),(R u65 Z22 65)⟩,⟨Z985,Z4204,Z985,Z985⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4802 u8 8) u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2551,Z5568,Z2551,Z2551⟩⟩,⟨⟨Z191,Z3639,Z7365,Z191⟩,⟨Z1208,(R Z4356 u22 22),Z1208,Z1208⟩,⟨(R u101 Z1901 101),Z5003,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),Z5851,(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩⟩,⟨⟨(R u27 Z531 27),Z3837,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),Z4520,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z5169,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u57 Z2952 57),Z6122,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z770,Z4052,Z770,Z770⟩,⟨Z1530,Z4658,Z1530,Z1530⟩,⟨(R u101 Z2320 101),Z5399,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u110 Z3204 110),Z6826,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,Z7043,(R u1 Z43 1)⟩,⟨(R u116 Z1022 116),Z4248,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1787,(R Z4834 u8 8),Z1787,Z1787⟩,⟨(R u116 Z2580 116),Z5659,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z350,Z3694,Z7688,Z350⟩,⟨Z1239,Z4396,Z1239,Z1239⟩,⟨(R u55 (R u37 Z1970 37) 55),Z5062,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u55 Z2811 55),Z5998,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨Z579,Z3874,Z579,Z579⟩,⟨(R u27 Z1397 27),Z4552,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2194 u44 44),(R Z5211 u22 22),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2999,Z6390,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z796 16),Z4106,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1547,Z4690,Z1547,Z1547⟩,⟨(R u110 Z2379 110),(R Z5443 u22 22),(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3269,(R (R Z6890 u6 6) u70 70),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3545,Z7180,(R u1 Z100 1)⟩,⟨Z1132,Z4280,Z1132,Z1132⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z4876 u8 8),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2674 116),Z5734,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3750,Z7809,(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4434,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z5093 u22 22),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2874,(R (R Z6048 u6 6) u70 70),Z2874,Z2874⟩⟩,⟨⟨(R Z642 u5 5),(R Z3983 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1429 91),Z4592,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2258 108),Z5258,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3105,(R Z6598 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z906 u22 22),Z4138,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u91 Z1580 91),Z4720,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2415,(R Z5469 u22 22),Z2415,Z2415⟩,⟨Z3287,(R (R (R Z6916 u6 6) u70 70) u128 128),Z3287,Z3287⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3578,Z7269,(R Z162 u8 8)⟩,⟨(R u55 (R u21 Z1161 21) 55),(R Z4316 u22 22),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u108 Z1862 108),Z4918,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2692 116),Z5770,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z483,Z3787,Z483,Z483⟩,⟨Z1345,Z4472,Z1345,Z1345⟩,⟨(R u57 Z2070 57),Z5138,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2933 121),(R (R Z6068 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4018 u8 8),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1501,Z4624,Z1501,Z1501⟩,⟨(R u108 Z2274 108),(R Z5319 u22 22),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3150 121),Z6738,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z933,Z4174,Z933,Z933⟩,⟨(R u16 Z1625 16),(R Z4759 u8 8),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u16 Z2455 16),(R Z5500 u22 22),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3355,(R (R Z6956 u6 6) u70 70),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3441,(R (R Z7001 u6 6) u70 70),(R u65 Z26 65)⟩,⟨Z1003,Z4218,Z1003,Z1003⟩,⟨(R Z1734 u38 38),(R (R Z4806 u8 8) u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2562 u52 52),Z5594,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3645,Z7519,(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z4364 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z1932 101),Z5010,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2788,Z5871,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z546 91),Z3854,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),Z4528,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z5175,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 Z2956 57),Z6158,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4064 u22 22),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1534,Z4666,Z1534,Z1534⟩,⟨(R u110 Z2359 110),(R Z5424 u22 22),(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R u55 Z3220 55),Z6839,(R u55 Z3220 55),(R u55 Z3220 55)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3508,Z7090,(R u65 Z64 65)⟩,⟨Z1029,(R Z4256 u22 22),Z1029,Z1029⟩,⟨Z1812,(R Z4852 u8 8),Z1812,Z1812⟩,⟨Z2584,Z5671,Z2584,Z2584⟩⟩,⟨⟨Z389,Z3710,Z7724,Z389⟩,⟨Z1243,Z4408,Z1243,Z1243⟩,⟨(R u55 (R u37 Z1974 37) 55),Z5070,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u55 (R Z2827 u53 53) 55),(R Z6028 u128 128),(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨(R u108 Z600 108),Z3879,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1401 27),Z4564,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2201 108),(R Z5215 u22 22),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6493,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4112,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1551,Z4698,Z1551,Z1551⟩,⟨Z2383,(R Z5450 u22 22),Z2383,Z2383⟩,⟨Z3273,(R (R Z6896 u6 6) u70 70),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,Z7210,(R u65 Z115 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4288,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u116 Z1850 116),(R Z4888 u8 8),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2679 116),Z5741,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4444,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2053,(R Z5099 u22 22),Z2053,Z2053⟩,⟨(R u116 Z2898 116),(R (R Z6056 u6 6) u70 70),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z666,(R (R Z3990 u8 8) u22 22),Z666,Z666⟩,⟨(R u21 Z1455 21),Z4600,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2262 108),Z5267,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3117 57),(R (R Z6715 u6 6) u70 70),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z914,Z4148,Z914,Z914⟩,⟨(R u91 Z1590 91),Z4728,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2427,(R Z5473 u22 22),Z2427,Z2427⟩,⟨Z3321,(R (R Z6922 u6 6) u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3593,Z7315,(R Z166 u8 8)⟩,⟨(R u55 Z1167 55),(R Z4326 u22 22),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z4930,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u116 Z2696 116),Z5785,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z499,Z3813,Z499,Z499⟩,⟨Z1351,Z4488,Z1351,Z1351⟩,⟨(R u121 Z2100 121),Z5142,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),(R (R Z6072 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4026 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1507,Z4634,Z1507,Z1507⟩,⟨(R u37 Z2290 37),(R Z5325 u22 22),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3167,Z6748,Z3167,Z3167⟩⟩,⟨⟨(R u27 Z941 27),Z4182,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1653 u80 80),(R (R Z4769 u8 8) u22 22),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u110 (R u108 Z2472 108) 110),(R Z5505 u22 22),(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3384,(R (R Z6973 u6 6) u70 70),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3403,(R (R Z6982 u6 6) u70 70),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z4192,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z4780 u8 8),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2519 121),Z5533,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z178,Z3604,(R Z7342 u128 128),Z178⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z4336 u22 22),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1893 101),(R Z4956 u22 22),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2734 101),Z5822,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z508,Z3820,Z508,Z508⟩,⟨Z1356,Z4504,Z1356,Z1356⟩,⟨Z2137,Z5156,Z2137,Z2137⟩,⟨(R u121 Z2945 121),(R (R Z6090 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4036 u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1521 u22 22),Z4644,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z5353,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R Z3183 u46 46),Z6771,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3449,(R (R Z7013 u6 6) u70 70),(R u65 Z31 65)⟩,⟨(R Z1013 u52 52),Z4228,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1760,(R Z4815 u8 8),Z1760,Z1760⟩,⟨(R u116 Z2568 116),Z5604,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3666,(R Z7530 u128 128),(R Z326 u5 5)⟩,⟨Z1230,Z4376,Z1230,Z1230⟩,⟨(R u110 (R u101 Z1939 101) 110),Z5039,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2797,(R (R Z5955 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z558 91),Z3862,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1390 91),Z4538,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2160 110),Z5187,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z2977 121),Z6254,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4080,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1540,Z4676,Z1540,Z1540⟩,⟨(R u110 Z2370 110),(R Z5431 u22 22),(R u110 Z2370 110),(R u110 Z2370 110)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z6855 u128 128),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3515,Z7125,(R Z87 u70 70)⟩,⟨(R u116 Z1034 116),Z4266,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1818,(R Z4857 u8 8),Z1818,Z1818⟩,⟨(R u55 Z2606 55),Z5710,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3718,Z7760,(R (R Z403 u70 70) u80 80)⟩,⟨Z1248,Z4418,Z1248,Z1248⟩,⟨(R u101 Z1997 101),Z5080,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u55 Z2861 55),(R (R Z6034 u6 6) u70 70),(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨Z618,Z3890,Z618,Z618⟩,⟨(R u91 Z1422 91),Z4578,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2251 108),Z5228,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3052,Z6538,Z3052,Z3052⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4122,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1560 27),Z4708,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2394,(R Z5457 u22 22),Z2394,Z2394⟩,⟨Z3278,(R (R Z6905 u6 6) u70 70),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3568,Z7238,(R u65 Z126 65)⟩,⟨(R Z1147 u70 70),Z4302,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u108 Z1855 108),Z4907,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2684 116),Z5751,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z463,Z3775,Z463,Z463⟩,⟨Z1324,Z4456,Z1324,Z1324⟩,⟨Z2058,Z5108,Z2058,Z2058⟩,⟨(R u57 Z2917 57),(R (R Z6061 u6 6) u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 Z672 16),(R Z4000 u8 8),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1483,Z4610,Z1483,Z1483⟩,⟨(R u108 Z2267 108),Z5305,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3136 121),(R (R Z6722 u6 6) u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z924,Z4158,Z924,Z924⟩,⟨(R u91 Z1598 91),(R Z4739 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2432,(R Z5485 u22 22),Z2432,Z2432⟩,⟨Z3335,(R (R (R Z6931 u6 6) u70 70) u128 128),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R (R Z6989 u6 6) u70 70),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),Z4199,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z4789 u8 8),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2541,Z5547,Z2541,Z2541⟩⟩,⟨⟨Z188,Z3633,Z7354,Z188⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z4346 u22 22),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u101 Z1897 101),Z4980,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2774 u38 38) u53 53),Z5848,(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩⟩,⟨⟨(R u27 Z518 27),Z3830,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),Z4514,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2141 u44 44),Z5164,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2949 57),(R (R (R Z6100 u6 6) u70 70) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z764,(R Z4044 u8 8),Z764,Z764⟩,⟨Z1527,Z4652,Z1527,Z1527⟩,⟨(R u101 Z2313 101),Z5372,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u110 Z3201 110),Z6819,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3472,(R (R (R Z7035 u6 6) u70 70) u128 128),(R u1 Z37 1)⟩,⟨Z1018,Z4242,Z1018,Z1018⟩,⟨Z1765,(R Z4822 u8 8),Z1765,Z1765⟩,⟨Z2574,Z5634,Z2574,Z2574⟩⟩,⟨⟨Z347,Z3690,Z7643,Z347⟩,⟨Z1236,Z4390,Z1236,Z1236⟩,⟨(R u55 (R u37 Z1961 37) 55),Z5053,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨Z2803,Z5992,Z2803,Z2803⟩⟩,⟨⟨(R u16 Z570 16),Z3868,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1394,Z4546,Z1394,Z1394⟩,⟨Z2188,Z5192,Z2188,Z2188⟩,⟨(R u121 Z2981 121),Z6366,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4094,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1544,Z4684,Z1544,Z1544⟩,⟨(R u110 Z2376 110),(R Z5436 u22 22),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3266,(R (R Z6885 u6 6) u70 70),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3522,Z7164,(R u1 Z91 1)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z4274,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨Z1831,(R Z4864 u8 8),Z1831,Z1831⟩,⟨(R u116 Z2624 116),Z5718,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3724,Z7773,(R u1 Z408 1)⟩,⟨Z1253,Z4428,Z1253,Z1253⟩,⟨Z2028,(R Z5090 u22 22),Z2028,Z2028⟩,⟨(R u55 Z2868 55),(R (R Z6045 u6 6) u70 70),(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨Z637,(R Z3978 u8 8),Z637,Z637⟩,⟨(R u91 Z1426 91),Z4586,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2255 108),Z5234,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z6582,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z883,(R Z4130 u22 22),Z883,Z883⟩,⟨(R u27 Z1570 27),Z4716,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2406,(R Z5464 u22 22),Z2406,Z2406⟩,⟨Z3282,(R (R Z6909 u6 6) u70 70),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z139,Z3574,Z7248,Z139⟩,⟨(R u55 (R u21 Z1152 21) 55),Z4310,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u108 Z1859 108),Z4914,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2688 116),Z5761,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z478,Z3783,Z478,Z478⟩,⟨Z1330,Z4464,Z1330,Z1330⟩,⟨Z2062,Z5124,Z2062,Z2062⟩,⟨(R u121 Z2930 121),(R (R Z6065 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z703,(R Z4012 u8 8),Z703,Z703⟩,⟨(R Z1498 u85 85),Z4618,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2271 108),(R Z5313 u22 22),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3143 121),(R (R (R Z6730 u6 6) u70 70) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z930,Z4168,Z930,Z930⟩,⟨(R u16 Z1620 16),(R (R Z4753 u8 8) u22 22),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2443,(R Z5491 u22 22),Z2443,Z2443⟩,⟨Z3351,(R (R Z6950 u6 6) u70 70),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R (R Z6996 u6 6) u70 70),(R u65 Z23 65)⟩,⟨Z989,Z4210,Z989,Z989⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4803 u8 8) u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2558,Z5569,Z2558,Z2558⟩⟩,⟨⟨Z192,Z3641,Z7502,Z192⟩,⟨Z1210,(R Z4358 u22 22),Z1210,Z1210⟩,⟨(R u101 Z1902 101),Z5005,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2779 u22 22) u38 38),Z5852,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z534,Z3839,Z534,Z534⟩,⟨(R u91 Z1381 91),Z4522,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2145 108),Z5171,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2953 57),Z6130,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4054,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1531,Z4660,Z1531,Z1531⟩,⟨(R u101 Z2322 101),Z5402,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3206 u128 128),Z6829,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,Z7056,(R u1 Z44 1)⟩,⟨Z1026,Z4250,Z1026,Z1026⟩,⟨Z1788,(R Z4838 u8 8),Z1788,Z1788⟩,⟨(R u116 Z2581 116),Z5660,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z352,Z3696,Z7694,Z352⟩,⟨Z1240,Z4402,Z1240,Z1240⟩,⟨(R u37 Z1971 37),Z5065,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u55 Z2813 55),Z6000,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R u16 Z582 16),Z3875,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1398 27),Z4556,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2195 u44 44),(R Z5212 u22 22),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6398 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4107,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1548,Z4692,Z1548,Z1548⟩,⟨(R u110 Z2380 110),(R Z5445 u22 22),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3270,(R (R Z6891 u6 6) u70 70),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,Z7185,(R u1 Z101 1)⟩,⟨Z1134,Z4282,Z1134,Z1134⟩,⟨(R u108 Z1846 108),(R Z4883 u8 8),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2675 116),Z5735,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z429,Z3752,(R Z7816 u128 128),Z429⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4436,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5094 u22 22),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2875,(R (R Z6053 u6 6) u70 70),Z2875,Z2875⟩⟩,⟨⟨(R Z643 u5 5),(R Z3984 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1430 91),Z4594,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2259 108),Z5261,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3106 57),Z6618,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z908 u22 22),Z4140,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u91 Z1584 91),Z4722,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2418,(R Z5470 u22 22),Z2418,Z2418⟩,⟨Z3288,(R (R Z6918 u6 6) u70 70),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3579,Z7284,(R Z163 u8 8)⟩,⟨(R u21 Z1162 21),(R Z4318 u22 22),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u116 Z1863 116),Z4920,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2693 116),Z5771,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z485,Z3792,Z485,Z485⟩,⟨Z1347,Z4476,Z1347,Z1347⟩,⟨(R u57 Z2076 57),Z5139,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2934 121),(R (R Z6069 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z4020 u8 8),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1503,Z4626,Z1503,Z1503⟩,⟨(R u108 Z2275 108),(R Z5320 u22 22),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3155,Z6739,Z3155,Z3155⟩⟩,⟨⟨Z934,Z4176,Z934,Z934⟩,⟨(R u16 Z1626 16),(R Z4764 u8 8),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u110 (R u108 Z2462 108) 110),(R Z5501 u22 22),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3357,(R (R (R Z6958 u6 6) u70 70) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3443,(R (R Z7004 u6 6) u70 70),(R u65 Z27 65)⟩,⟨Z1006,Z4220,Z1006,Z1006⟩,⟨(R Z1735 u38 38),(R (R Z4809 u8 8) u22 22),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2563 u52 52),Z5598,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z300,Z3656,Z7522,Z300⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z4366 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z5014,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨Z2790,Z5872,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z548 91),Z3858,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),Z4530,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z5176,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u121 Z2973 121),(R Z6166 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4068,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1535,Z4668,Z1535,Z1535⟩,⟨(R u110 Z2365 110),(R Z5425 u22 22),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3221,Z6843,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3509,Z7108,(R u65 Z65 65)⟩,⟨(R u116 Z1030 116),Z4258,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1813,(R Z4853 u8 8),Z1813,Z1813⟩,⟨Z2585,Z5689,Z2585,Z2585⟩⟩,⟨⟨Z398,Z3712,Z7736,Z398⟩,⟨Z1244,Z4410,Z1244,Z1244⟩,⟨(R u101 Z1985 101),Z5072,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u55 (R Z2828 u53 53) 55),(R (R Z6029 u6 6) u70 70),(R u55 (R Z2828 u53 53) 55),(R u55 (R Z2828 u53 53) 55)⟩⟩,⟨⟨(R u108 Z606 108),Z3880,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1402 27),Z4568,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2203 108),(R Z5218 u22 22),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6494,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4114,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1552,Z4700,Z1552,Z1552⟩,⟨Z2385,(R Z5451 u22 22),Z2385,Z2385⟩,⟨Z3274,(R (R Z6898 u6 6) u70 70),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,Z7228,(R u65 Z116 65)⟩,⟨(R Z1143 u85 85),Z4292,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1851,(R Z4900 u8 8),Z1851,Z1851⟩,⟨(R u116 Z2680 116),Z5747,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3757,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4446,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2054,(R Z5100 u22 22),Z2054,Z2054⟩,⟨Z2901,(R (R Z6057 u6 6) u70 70),Z2901,Z2901⟩⟩,⟨⟨Z668,(R (R Z3992 u8 8) u22 22),Z668,Z668⟩,⟨(R u21 Z1456 21),Z4602,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2263 108),Z5270,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3118 57),(R (R Z6717 u6 6) u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z918,Z4150,Z918,Z918⟩,⟨(R u91 Z1591 91),Z4730,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2428,(R Z5478 u22 22),Z2428,Z2428⟩,⟨Z3323,(R (R Z6923 u6 6) u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3596,Z7333,(R Z167 u8 8)⟩,⟨(R u55 Z1168 55),(R Z4328 u22 22),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1889 101),Z4938,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u116 Z2697 116),Z5788,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z501,Z3814,Z501,Z501⟩,⟨Z1352,Z4492,Z1352,Z1352⟩,⟨(R u121 Z2106 121),Z5144,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),(R (R Z6081 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z727 16),(R Z4028 u8 8),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1510,Z4636,Z1510,Z1510⟩,⟨(R u37 Z2291 37),(R Z5326 u22 22),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3169,Z6755,Z3169,Z3169⟩⟩,⟨⟨(R u27 Z945 27),Z4184,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1654 u128 128),(R Z4770 u8 8),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2488,(R Z5506 u22 22),Z2488,Z2488⟩,⟨Z3385,(R (R Z6974 u6 6) u70 70),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38352 ok38352)
