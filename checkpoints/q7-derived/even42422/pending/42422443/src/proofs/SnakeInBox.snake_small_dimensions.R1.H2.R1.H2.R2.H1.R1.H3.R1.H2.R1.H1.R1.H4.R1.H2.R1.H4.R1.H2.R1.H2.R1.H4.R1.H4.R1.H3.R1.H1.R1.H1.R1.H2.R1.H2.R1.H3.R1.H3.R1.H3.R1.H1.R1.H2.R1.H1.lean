import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s43008 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3547567) (lf 7305793462074738245692) (lf 155655)) (node (lf 1342130966965370924) (lf 131954818703472) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 745539) (lf 891811141905858572) (lf 745539) (lf 745539)) (node (lf 68727060930605) (lf 7231970428395444469768) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 17985404941) (lf 3441009) (lf 17985404941) (lf 17985404941)) (node (lf 1080969475564880040) (lf 139648580960286) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16443416773) (lf 96768029515812) (lf 16443416773) (lf 16443416773)) (node (lf 2056437) (lf 1071953477733564428) (lf 2056437) (lf 2056437))) (node (node (lf 10404368998033204142098) (lf 16913031292) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 138001528610971) (lf 774706000279355416) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690034775) (lf 936852088599216188) (lf 53332690034775) (lf 53332690034775)) (node (lf 8658067565) (lf 7305793436785970806798) (lf 8658067565) (lf 8658067565))) (node (node (lf 15235063971) (lf 1144008872681259052) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 1144046260170244208) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 114357800198224) (lf 134706081079461) (lf 134706081079461)) (node (lf 3195149) (lf 846773497975242788) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3342667) (lf 8781650081564498575420) (lf 1204363)) (node (lf 130304007577765) (lf 1080987068958376032) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794187) (lf 1071955127001006092) (lf 1794187) (lf 1794187)) (node (lf 9298226494919463764140) (lf 8781541966586139164680) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206178758790) (lf 3506553) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12685090997) (lf 13423198254) (lf 12685090997) (lf 12685090997)) (node (lf 122609976533143) (lf 936838890433151012) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 8191246158425383026700) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093878285) (lf 878304192388087836) (lf 4093878285) (lf 4093878285)) (node (lf 35738221977629) (lf 8412724189696705167388) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612375) (lf 135802303545404) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023595583) (lf 999877191192526862) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 99517413531813) (lf 1144009972192886830) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 1112466082901360648) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 6051162634893771505672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408153) (lf 7674728330355460833316) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3277149) (lf 999906878006476868) (lf 13221798021)) (node (lf 7449468967) (lf 1144040762276560998) (lf 7449468967) (lf 7449468967)) (node (lf 13893165199) (lf 846775145766289422) (lf 13893165199) (lf 13893165199)) (node (lf 140203907735727) (lf 7231763265011608305676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 98966516678788) (lf 11275427880) (lf 98966516678788) (lf 98966516678788)) (node (lf 2023609) (lf 138550948364346) (lf 2023609) (lf 2023609)) (node (lf 136354475983048) (lf 135802303938620) (lf 136354475983048) (lf 136354475983048)) (node (lf 974951) (lf 6936669404126758780942) (lf 974951) (lf 974951))) (node (node (lf 52231030431759) (lf 878300894658461736) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557138605) (lf 9150368781461153497132) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843423) (lf 107764153057348) (lf 1843423) (lf 1843423)) (node (lf 70927023808609) (lf 999895884635029530) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15503532199) (lf 1008908580441292858) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 936823497270362120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081577) (lf 7674485120582419595272) (lf 16712081577) (lf 16712081577)) (node (lf 3375401) (lf 999889285820432420) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7305658333200028598407) (lf 3457383) (lf 999913475076243536) (lf 7305658333200028598407)) (node (lf 1071961176731410574) (lf 95667980976156) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1080987069898653896) (lf 96767358427162) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107217) (lf 693631317019148300) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546503) (lf 1638595) (lf 10671546503) (lf 10671546503)) (node (lf 8120639529) (lf 123159664394326) (lf 8120639529) (lf 8120639529)) (node (lf 6510305365) (lf 129754386006124) (lf 6510305365) (lf 6510305365)) (node (lf 8523833451) (lf 738668412804562958) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191210140077751713934) (lf 864785695783780396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 9298023799943902789678) (lf 4362592315) (lf 4362592315)) (node (lf 64328208785445) (lf 108863664685126) (lf 64328208785445) (lf 64328208785445)) (node (lf 116061638510497148122693696) (lf 882790197950447642) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 97318121808009) (lf 1026926277485690944) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399367) (lf 806234502648332300) (lf 14027399367) (lf 14027399367)) (node (lf 909419) (lf 6936714436824497684488) (lf 909419) (lf 909419)) (node (lf 3408183) (lf 107763951730756) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 8781532987974186729532) (lf 548883)) (node (lf 4094009381) (lf 139651400097918) (lf 4094009381) (lf 4094009381)) (node (lf 1695949) (lf 936847138179645452) (lf 1695949) (lf 1695949)) (node (lf 13429788193594314407980) (lf 8707709954294892953608) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 112711552835717) (lf 3359091) (lf 112711552835717) (lf 112711552835717)) (node (lf 483379) (lf 95669054717996) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 846775147242684452) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 7674692288364302270476) (lf 2056439) (lf 2056439))) (node (node (lf 87421711769747) (lf 94562496643096) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126003273486450842) (lf 6862963500321660567580) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364451415) (lf 999902483382517820) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389500989) (lf 8781532962685419290638) (lf 8389500989) (lf 8389500989))) (node (node (lf 29140078370853) (lf 878304193596047406) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 9298185957018279116896) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1071986461069115443) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 999895885306118180) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3260753) (lf 1071960073998024764) (lf 1597587)) (node (lf 103915460010125) (lf 1135030259721961539) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906513101) (lf 98415686975500) (lf 15906513101) (lf 15906513101)) (node (lf 62129856929839) (lf 8781587002582412951560) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7600842271574514024582) (lf 3416479) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16443220149) (lf 139649654702126) (lf 16443220149) (lf 16443220149)) (node (lf 16711868629) (lf 1062947929356861476) (lf 16711868629) (lf 16711868629)) (node (lf 16980582645) (lf 8191291194421656813580) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361549) (lf 1135014318951071772) (lf 10537361549) (lf 10537361549)) (node (lf 68723570745373) (lf 9298185919634883772444) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161194702) (lf 1112503470323793988) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204578824383) (lf 792723704705744922) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 99517413499013) (lf 878307492533633076) (lf 99517413499013) (lf 99517413499013)) (node (lf 811075) (lf 98418102960136) (lf 811075) (lf 811075)) (node (lf 16712081639) (lf 7305541231908302716936) (lf 16712081639) (lf 16712081639)) (node (lf 3522841) (lf 882795695508586532) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764803079) (lf 3211615) (lf 8191291226307494019142) (lf 4764803079)) (node (lf 61027123585039) (lf 1135039060579942512) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125265038) (lf 891790799531458574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017710) (lf 8707502790911056789516) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954862087519223940) (lf 13087637548) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1564839) (lf 136352327729216) (lf 1564839) (lf 1564839)) (node (lf 745555) (lf 108863665078342) (lf 745555) (lf 745555)) (node (lf 2023655) (lf 8191048001141289992206) (lf 2023655) (lf 2023655))) (node (node (lf 10671579279) (lf 1008898684836642856) (lf 10671579279) (lf 10671579279)) (node (lf 139101174472877) (lf 900822191598682156) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913040483) (lf 936857586157355078) (lf 6913040483) (lf 6913040483)) (node (lf 70927023611969) (lf 7231970438291049119770) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15503581351) (lf 1116999922454822970) (lf 15503581351) (lf 15503581351)) (node (lf 1468220762288046086) (lf 1062924286836965384) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1117024664420122792) (lf 639585922467348488) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3162411) (lf 882808892869345340) (lf 3162411) (lf 3162411)))) (node (node (node (lf 145138219294726) (lf 3195245) (lf 8781713150650979549278) (lf 145138219294726)) (node (lf 106114751783085) (lf 13423050780) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 846761396367941658) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 7305649320498383061004) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 153933305790472) (lf 15033172035) (lf 153933305790472) (lf 153933305790472)) (node (lf 16711622837) (lf 138553498501216) (lf 16711622837) (lf 16711622837)) (node (lf 6107602973) (lf 130853897633902) (lf 6107602973) (lf 6107602973)) (node (lf 16980599019) (lf 936845489046421518) (lf 16980599019) (lf 16980599019))) (node (node (lf 15101075613) (lf 954857688331354156) (lf 15101075613) (lf 15101075613)) (node (lf 4228341791) (lf 8265006135112823734324) (lf 4228341791) (lf 4228341791)) (node (lf 15369789637) (lf 999913478498795600) (lf 15369789637) (lf 15369789637)) (node (lf 3252619) (lf 8781541976481743814682) (lf 3252619) (lf 3252619))) (node (node (lf 11342749833) (lf 1080969473014235200) (lf 11342749833) (lf 11342749833)) (node (lf 13490512009) (lf 98418102992908) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 8191093033839028895752) (lf 15906726115) (lf 15906726115)) (node (lf 3359035) (lf 1071965574777389126) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 8707755018878469062716) (lf 1138821)) (node (lf 7315365933) (lf 1144030862913814612) (lf 7315365933) (lf 7315365933)) (node (lf 1679499) (lf 999897532962947084) (lf 1679499) (lf 1679499)) (node (lf 132507057823917) (lf 7674728314962298044424) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828892453707914) (lf 3506547) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1532083) (lf 13423181868) (lf 1532083) (lf 1532083)) (node (lf 12618104419007622332438) (lf 882803944261713956) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 846753704350023692) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 131950724382744) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026797) (lf 9297996768450533867548) (lf 35738222026797) (lf 35738222026797)) (node (lf 12913153249393756520478) (lf 1062952878165819452) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 139105000128748) (lf 8707754993589701623822) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10773132750418941878306) (lf 1008901983371526190) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1441222253865304120) (lf 135800021213210) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 13208400238163494748198) (lf 129754385612908) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260687) (lf 7231970443788607258660) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122437) (lf 3408215) (lf 8781541999571487998020) (lf 1122437)) (node (lf 846773498580074636) (lf 1144037463741677664) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15906480269) (lf 806229005224329230) (lf 15906480269) (lf 15906480269)) (node (lf 61030076833839) (lf 999873892657643528) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1237139) (lf 3441023) (lf 1237139) (lf 1237139)) (node (lf 516147) (lf 123157382692916) (lf 516147) (lf 516147)) (node (lf 15101239497) (lf 1071946879254511652) (lf 15101239497) (lf 15101239497)) (node (lf 16980549861) (lf 8707863078881247084556) (lf 16980549861) (lf 16980549861))) (node (node (lf 1548445) (lf 864777999202385950) (lf 1548445) (lf 1548445)) (node (lf 95509714830349899516968988) (lf 6862963501421172195358) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918370892693662) (lf 1062957276212330564) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1148555360443547838) (lf 7674584209669826576410) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8412490009117514285188) (lf 1080971125033140276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1859779) (lf 846751504722788360) (lf 1859779) (lf 1859779)) (node (lf 16711999657) (lf 8781280757807751200776) (lf 16711999657) (lf 16711999657)) (node (lf 3277083) (lf 8781541981979301953572) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 8707863110767084290118) (lf 10134560903)) (node (lf 105015240155279) (lf 1135043458626453624) (lf 105015240155279) (lf 105015240155279)) (node (lf 22549495889) (lf 999877190588547086) (lf 22549495889) (lf 22549495889)) (node (lf 9372022478413690945710) (lf 792718206208000012) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080579607) (lf 12080734260) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 15034024032) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 114361223217232) (lf 6376087579) (lf 6376087579)) (node (lf 13872528070710259515448) (lf 792723703900438542) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14966579351) (lf 1116999921246863400) (lf 14966579351) (lf 14966579351)) (node (lf 139100905971869) (lf 1080973873275338796) (lf 139100905971869) (lf 139100905971869)) (node (lf 8634112179769926238370) (lf 999907976914124870) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889525345) (lf 8707709964190497603610) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 31338833158153) (lf 1144021520219095098) (lf 31338833158153) (lf 31338833158153)) (node (lf 7896134315035445444742) (lf 98415418540040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664285675688) (lf 7231817306008113594376) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3309867) (lf 1062952877964492860) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900812293645844612) (lf 3342701) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132504104607919) (lf 126454307012636) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 936833390257528858) (lf 14430134419) (lf 14430134419)) (node (lf 16174948529) (lf 8781388846397831544844) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 15436636262) (lf 1269787) (lf 1269787)) (node (lf 1116998273120764072) (lf 136355548954736) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8389402653) (lf 11812208759) (lf 8389402653) (lf 8389402653)) (node (lf 17114816731) (lf 96766553751566) (lf 17114816731) (lf 17114816731))) (node (node (lf 123158188507292) (lf 1008900880973979692) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523341855) (lf 1008916280579457088) (lf 8523341855) (lf 8523341855)) (node (lf 125909316706469) (lf 1062963873282097232) (lf 125909316706469) (lf 125909316706469)) (node (lf 3449251) (lf 8781587012478017601562) (lf 3449251) (lf 3449251))) (node (node (lf 12416524425) (lf 1135012668542779456) (lf 12416524425) (lf 12416524425)) (node (lf 114912455598217) (lf 846775145632071692) (lf 114912455598217) (lf 114912455598217)) (node (lf 1126030764565946594) (lf 846773496096194568) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3178813) (lf 1071971072335528016) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 8707800054874742849596) (lf 1138823)) (node (lf 59926403915789) (lf 1144031966183538774) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695883) (lf 1062947927746248716) (lf 1695883) (lf 1695883)) (node (lf 9298240007368016167116) (lf 882780302345797640) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 148436083138566) (lf 3408249) (lf 148436083138566) (lf 148436083138566)) (node (lf 93091568025198314593337380) (lf 136350985551916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038151) (lf 891802894159364132) (lf 14967038151) (lf 14967038151)) (node (lf 8389599349) (lf 8707745985290935238668) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 774704902311346204) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 954873082634993692) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025195679) (lf 1071960077420576828) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104597409980) (lf 8707800029585975410702) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 95119098552483) (lf 1116988374428614702) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953559225) (lf 135803645329459) (lf 12953559225) (lf 12953559225)) (node (lf 16040911015) (lf 130853897240686) (lf 16040911015) (lf 16040911015)) (node (lf 3391763) (lf 8707709969688055742500) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11074117765) (lf 3539287) (lf 8781587035567761784900) (lf 11074117765)) (node (lf 1062952877763625100) (lf 1117018065000661092) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040730831) (lf 96766553120782) (lf 16040730831) (lf 16040730831)) (node (lf 13503584177088541573166) (lf 5682236762817187397644) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 14161207443) (lf 10469531676) (lf 14161207443) (lf 14161207443)) (node (lf 1515699) (lf 13423296570) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227720) (lf 135800692932644) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443416757) (lf 1062926486464200716) (lf 16443416757) (lf 16443416757))) (node (node (lf 17044242358287) (lf 1116999920575774750) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472891) (lf 6641611587432091074604) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838175) (lf 1071964475467087940) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841393) (lf 846773497304154138) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 3154452519) (lf 1135014320561684532) (lf 3154452519) (lf 3154452519)) (node (lf 178127595151426) (lf 891787497708085256) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175112361) (lf 792711608869699592) (lf 16175112361) (lf 16175112361)) (node (lf 3490079) (lf 8781587017975575740452) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3539301) (lf 1062958372301406278) (lf 11208351879)) (node (lf 131404458745999) (lf 1144052856904466556) (lf 131404458745999) (lf 131404458745999)) (node (lf 1008921229322191048) (lf 1071934784022142990) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926084202577) (lf 7674539165976971395084) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 5838659603) (lf 12886040640) (lf 5838659603) (lf 5838659603)) (node (lf 4362543145) (lf 16913072252) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 122057804611678) (lf 14967070875) (lf 14967070875)) (node (lf 2039993) (lf 7674584203072756809742) (lf 2039993) (lf 2039993))) (node (node (lf 87421577519247) (lf 878297596391964716) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697948) (lf 9150620983040286703660) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 55531981545509) (lf 1071965570347876403) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926621089857) (lf 7674728324857902694426) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 97318121824393) (lf 954868683447631936) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 1112467182681440268) (lf 114912455614661) (lf 114912455614661)) (node (lf 8255283307) (lf 8707556831907562078216) (lf 8255283307) (lf 8255283307)) (node (lf 3375413) (lf 936856486444400708) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155211) (lf 3285391) (lf 1155211) (lf 1155211)) (node (lf 864788446912544936) (lf 139648446742556) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7852433477) (lf 1062947928685772826) (lf 7852433477) (lf 7852433477)) (node (lf 811059) (lf 891809492638416908) (lf 811059) (lf 811059))) (node (node (lf 50029859659795) (lf 16644137080) (lf 50029859659795) (lf 50029859659795)) (node (lf 8254873627) (lf 139654620758136) (lf 8254873627) (lf 8254873627)) (node (lf 1567320846489042972) (lf 882808889044140092) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 9372081034554964132026) (lf 8191201123528620867598) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 303139) (lf 1080958477897957420) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 1080987069293920352) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 1071971068510322768) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 999883788262293530) (lf 3211529) (lf 3211529))) (node (node (lf 7181017123) (lf 116561655914580) (lf 7181017123) (lf 7181017123)) (node (lf 1712329) (lf 882803942651101196) (lf 1712329) (lf 1712329)) (node (lf 68726792478821) (lf 999895883427069960) (lf 68726792478821) (lf 68726792478821)) (node (lf 3375425) (lf 122057602891870) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286727) (lf 3178821) (lf 7674728343549600366652) (lf 286727)) (node (lf 1342130966965354530) (lf 136352865214584) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 876611) (lf 891789700019830796) (lf 876611) (lf 876611)) (node (lf 68726792429613) (lf 7305757404690416893960) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 17985536013) (lf 3457393) (lf 17985536013) (lf 17985536013)) (node (lf 1080969475564863656) (lf 94569274638376) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1745093) (lf 98418103189540) (lf 1745093) (lf 1745093)) (node (lf 2007267) (lf 96766419533836) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426501156891) (lf 17046790270) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 855787295844221082) (lf 810742494416699416) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701911) (lf 936852084572684348) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492541) (lf 7674728318260832927758) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1017911383462019235) (lf 1144008871808360492) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325167) (lf 1144052857240010876) (lf 17114325167) (lf 17114325167)) (node (lf 130307497435301) (lf 1062971569863491678) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244301) (lf 882802294994272292) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3178833) (lf 999902479959965756) (lf 1335435)) (node (lf 103915728511117) (lf 1117015862219309152) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925259) (lf 1071933685114978316) (lf 1925259) (lf 1925259)) (node (lf 9298240007367613317292) (lf 891787501600555016) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 927828394254614662) (lf 3539321) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416622757) (lf 117659421818926) (lf 12416622757) (lf 12416622757)) (node (lf 9076798001593970114710) (lf 1112503468176310308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 8707754992490189996044) (lf 7852564565) (lf 7852564565))) (node (node (lf 1286299) (lf 963877533110681628) (lf 1286299) (lf 1286299)) (node (lf 68723839311925) (lf 8855446047466539712540) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612319) (lf 891820486345408580) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634747966) (lf 8781713106670514438158) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 95119098552453) (lf 1144021519413788718) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 693629112828510216) (lf 565315) (lf 565315)) (node (lf 16175128805) (lf 792710509358055432) (lf 16175128805) (lf 16175128805)) (node (lf 3424537) (lf 8191237164420267802660) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3293533) (lf 8781713136357328388164) (lf 1105927)) (node (lf 4228243471) (lf 1117024658312331376) (lf 4228243471) (lf 4228243471)) (node (lf 16040845519) (lf 846754803257671694) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 7305550241306580729868) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 116558702723204) (lf 13087604776) (lf 116558702723204) (lf 116558702723204)) (node (lf 1564851) (lf 13423345728) (lf 1564851) (lf 1564851)) (node (lf 136354475966664) (lf 107764153450564) (lf 136354475966664) (lf 136354475966664)) (node (lf 974935) (lf 7231817309306648477710) (lf 974935) (lf 974935))) (node (node (lf 10551960982613777399830) (lf 864783496760524840) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557138589) (lf 9371729710346070769708) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321425) (lf 107760730431556) (lf 15101321425) (lf 15101321425)) (node (lf 70927023808577) (lf 1062946279418331162) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11745419427) (lf 1080966174479351866) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 1112503466297262088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16174882985) (lf 8190993954647226564616) (lf 16174882985) (lf 16174882985)) (node (lf 3408169) (lf 8781713118765142343716) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1122313) (lf 3506535) (lf 8781713142954398154832) (lf 1122313)) (node (lf 8781505959783715618958) (lf 98966515908636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 98418103107610) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 792723703766220812) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429708439) (lf 14228676692) (lf 14429708439) (lf 14429708439)) (node (lf 8120639513) (lf 139652339056726) (lf 8120639513) (lf 8120639513)) (node (lf 8389402715) (lf 129754184212588) (lf 8389402715) (lf 8389402715)) (node (lf 8523833403) (lf 846773496498847758) (lf 8523833403) (lf 8523833403))) (node (node (lf 12953313437) (lf 864785690951942188) (lf 12953313437) (lf 12953313437)) (node (lf 4362592303) (lf 9371954891426951331886) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418382426180) (lf 108860242059334) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162371) (lf 7674737332057157451802) (lf 3162371) (lf 3162371))) (node (node (lf 11879653541) (lf 1026927930309902400) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 738667312688955404) (lf 14027399367) (lf 14027399367)) (node (lf 876643) (lf 7231862342004387381256) (lf 876643) (lf 876643)) (node (lf 3424567) (lf 936857585956028486) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3293509) (lf 882808889648119868) (lf 548899)) (node (lf 3020201997) (lf 1080980471888609364) (lf 3020201997) (lf 3020201997)) (node (lf 1679555) (lf 936825696293617676) (lf 1679555) (lf 1679555)) (node (lf 13429788191944845590572) (lf 8781496930589865377800) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 774704907278172292) (lf 3391859) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 417827) (lf 98967589650476) (lf 417827) (lf 417827)) (node (lf 52232641470535) (lf 846766897885577252) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056419) (lf 8191201122429109239820) (lf 2056419) (lf 2056419))) (node (node (lf 102815008792731) (lf 107213926793240) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 7084324429206577840156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909938719) (lf 999902479355985980) (lf 52232909938719) (lf 52232909938719)) (node (lf 114852675792889672658419772) (lf 882783600880680974) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 55528357437477) (lf 864786795295408174) (lf 55528357437477) (lf 55528357437477)) (node (lf 1441187619047702584) (lf 9298240000213807661152) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 61029808365639) (lf 1071986465699643500) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162383) (lf 1062946280089419812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3293521) (lf 7674737355146901635140) (lf 1597603)) (node (lf 130304812884133) (lf 1135030264486920288) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432077) (lf 76974404853772) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574823) (lf 936823497874341896) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 102266661453876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255881) (lf 1062939679999754276) (lf 15101255881) (lf 15101255881)) (node (lf 16712114405) (lf 8707800028486463782924) (lf 16712114405) (lf 16712114405))) (node (node (lf 12684861595) (lf 1144000076588236828) (lf 12684861595) (lf 12684861595)) (node (lf 95509714830349899919687724) (lf 9150666010240467468316) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8265145767599913156766) (lf 999906881429028932) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140203773386943) (lf 6936714446720102334490) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229502117) (lf 1008905281906409524) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 135801498304520) (lf 1614019) (lf 1614019)) (node (lf 16175128777) (lf 7674476113383164837896) (lf 16175128777) (lf 16175128777)) (node (lf 3162395) (lf 7674737337554715590692) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4764852231) (lf 3277151) (lf 8707800060372300988486) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 1144046256076603504) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1712209) (lf 936826793187762190) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 8781289767206029213708) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116560313417860) (lf 11678081070) (lf 116560313417860) (lf 116560313417860)) (node (lf 1564823) (lf 138551351017536) (lf 1564823) (lf 1564823)) (node (lf 1007707) (lf 108863463284806) (lf 1007707) (lf 1007707)) (node (lf 2023639) (lf 8707556835206096961550) (lf 2023639) (lf 2023639))) (node (node (lf 12819095707) (lf 1008913530189774888) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472861) (lf 8264979109117012951084) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181475939) (lf 936857582130823238) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590897) (lf 7305757414586021543962) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8486285992611741450374) (lf 1135009370007896122) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468229558381068294) (lf 1071931485487259656) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1080990369708572840) (lf 6051225685288554807304) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3195179) (lf 891816092124102716) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110512261111943) (lf 3244397) (lf 1062971566440939614) (lf 110512261111943)) (node (lf 132503030849709) (lf 116558702215196) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151123) (lf 882803943590625306) (lf 5839151123) (lf 5839151123)) (node (lf 16175177937) (lf 7674584201973245181964) (lf 16175177937) (lf 16175177937))) (node (node (lf 153935386189846) (lf 15033983072) (lf 153935386189846) (lf 153935386189846)) (node (lf 12953526441) (lf 139653010145376) (lf 12953526441) (lf 12953526441)) (node (lf 8389353501) (lf 130853695840366) (lf 8389353501) (lf 8389353501)) (node (lf 16980599003) (lf 999895883829723150) (lf 16980599003) (lf 16980599003))) (node (node (lf 12886196380) (lf 954870334929666092) (lf 12886196380) (lf 12886196380)) (node (lf 8523341883) (lf 9298167918430513791028) (lf 8523341883) (lf 8523341883)) (node (lf 15369789605) (lf 999913474472263760) (lf 15369789605) (lf 15369789605)) (node (lf 3318163) (lf 891797397205205018) (lf 3318163) (lf 3318163))) (node (node (lf 101716705222793) (lf 1080971125838446656) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512009) (lf 96766419460108) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 8707601867903835865096) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 108863463358534) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 8781541995173441486908) (lf 1204357)) (node (lf 7315234829) (lf 1080981571400237142) (lf 7315234829) (lf 7315234829)) (node (lf 1695939) (lf 999876091076919308) (lf 1695939) (lf 1695939)) (node (lf 139104396091565) (lf 8191237149027105013768) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046286980775231620) (lf 3539315) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466531) (lf 125355869110316) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 882795694904606756) (lf 14967038163) (lf 14967038163)) (node (lf 1728691) (lf 7305793435686459179020) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539944263818) (lf 136348770959384) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 8265006121918684200988) (lf 68723839311931) (lf 68723839311931)) (node (lf 12913288357932669026334) (lf 1062952874139287612) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 1139548161054703804) (lf 8781541969884674048014) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10773348923201055662114) (lf 1026927929101942830) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12953575613) (lf 16577331251) (lf 12953575613) (lf 12953575613)) (node (lf 16040911075) (lf 129750962987116) (lf 16040911075) (lf 16040911075)) (node (lf 3293455) (lf 7305757420083579682852) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 891820486949388356) (lf 11074084997)) (node (lf 1062952877965025444) (lf 1080989264223535204) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062963875027648652) (lf 738668407637180430) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826438291503) (lf 8781713103371979554824) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269907) (lf 3211649) (lf 1269907) (lf 1269907)) (node (lf 417831) (lf 131953475846196) (lf 417831) (lf 417831)) (node (lf 16711950549) (lf 90168543830052) (lf 16711950549) (lf 16711950549)) (node (lf 16980549845) (lf 8781650055176219508748) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684861581) (lf 1080950781316562974) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187765) (lf 8412490003615593103390) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371950412022486253726) (lf 1062957272185798724) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1148553160883421374) (lf 8191093043734633545754) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8412526037914533249156) (lf 1116991672963498036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 1112492471180820488) (lf 1613893) (lf 1613893)) (node (lf 15503794345) (lf 630578723212591112) (lf 15503794345) (lf 15503794345)) (node (lf 3293467) (lf 891802894763343908) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11208302727) (lf 3375461) (lf 8781650087062056714310) (lf 11208302727)) (node (lf 131404458762415) (lf 1144050654123114616) (lf 131404458762415) (lf 131404458762415)) (node (lf 184725470445649) (lf 1062927584633184270) (lf 184725470445649) (lf 184725470445649)) (node (lf 1974385) (lf 6936669403027247153164) (lf 1974385) (lf 1974385))) (node (node (lf 1677910023) (lf 13087703092) (lf 1677910023) (lf 1677910023)) (node (lf 4362543157) (lf 15302459492) (lf 4362543157) (lf 4362543157)) (node (lf 8255135771) (lf 114361021423696) (lf 8255135771) (lf 8255135771)) (node (lf 1693419988264583224) (lf 6936714440123032567822) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12819095695) (lf 1134999474403246120) (lf 12819095695) (lf 12819095695)) (node (lf 139100905906333) (lf 1144024268058640428) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876069) (lf 1112511167039520838) (lf 1876069) (lf 1876069)) (node (lf 70926889525313) (lf 8781496940485470027802) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1333096278779019300) (lf 109964048818240) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8486430125394151096454) (lf 639588116323221516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 7305604282303086018568) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 1071960077219250236) (lf 3326251) (lf 3326251)))) (node (node (node (lf 900812293645844612) (lf 3162479) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751766697) (lf 131951865233436) (lf 106114751766697) (lf 106114751766697)) (node (lf 8043744303020015894674) (lf 936847139119169562) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1085498367919390896) (lf 738667313292935180) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 32437673631771) (lf 16107266160) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 138554572243056) (lf 1531963) (lf 1531963)) (node (lf 8389304349) (lf 16577331328) (lf 8389304349) (lf 8389304349)) (node (lf 17114816699) (lf 7231970431693979353102) (lf 17114816699) (lf 17114816699))) (node (node (lf 15033958558) (lf 1008913530458210348) (lf 15033958558) (lf 15033958558)) (node (lf 12953575611) (lf 9298167925027583557696) (lf 12953575611) (lf 12953575611)) (node (lf 16443613413) (lf 1062963869255565392) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 936833393478991898) (lf 3514795) (lf 3514795))) (node (node (lf 6789194545579406164104) (lf 1135014321366990912) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646789) (lf 846753703746043916) (lf 1646789) (lf 1646789)) (node (lf 1941613) (lf 882802293115224072) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 114361021497424) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 8781587031169715273788) (lf 1204359)) (node (lf 59927477723149) (lf 1026943869671735392) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794243) (lf 1062926485860220940) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167084) (lf 7674737322161552801800) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 148437156880390) (lf 3424633) (lf 148437156880390) (lf 148437156880390)) (node (lf 11363716799950966136882) (lf 138550008840236) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967038103) (lf 1112497970618089508) (lf 14967038103) (lf 14967038103)) (node (lf 8121131109) (lf 8781532961585907662860) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025421) (lf 878296495806578716) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860077) (lf 1008916278163537948) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862871) (lf 103362683437107) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 8781587005880947834894) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063587) (lf 1116999921649516590) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953559217) (lf 135805658841139) (lf 12953559217) (lf 12953559217)) (node (lf 15503777959) (lf 135805658988654) (lf 15503777959) (lf 15503777959)) (node (lf 3424531) (lf 8781496945983028166692) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13221601413) (lf 3178845) (lf 936856483223175236) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 1135032463510175844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448463) (lf 98418103009294) (lf 14027448463) (lf 14027448463)) (node (lf 13503584177088541540398) (lf 6051171644292049518604) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14161240211) (lf 13087506460) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 123157785346106) (lf 1564857) (lf 1564857)) (node (lf 123159665344712) (lf 103365904662579) (lf 123159665344712) (lf 123159665344712)) (node (lf 9298276040562678857908) (lf 1071933685718958092) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 34636696870927) (lf 1144021518340046878) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399665325) (lf 900815594528817196) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329681) (lf 1071964471440556100) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841377) (lf 882802294323183642) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6912548903) (lf 1144021519816441908) (lf 6912548903) (lf 6912548903)) (node (lf 8412670172896167502018) (lf 1112497968739041288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711983305) (lf 6936615357632695353352) (lf 16711983305) (lf 16711983305)) (node (lf 3178789) (lf 936838891037130788) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3359079) (lf 1071965571556163654) (lf 13355835527)) (node (lf 855780697969049742) (lf 11543085080) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1080978823360118984) (lf 98415821193230) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084186193) (lf 8191048000041778364428) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5838725143) (lf 13087801408) (lf 5838725143) (lf 5838725143)) (node (lf 4362543129) (lf 17047289982) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 122057602818142) (lf 14698569883) (lf 14698569883)) (node (lf 2056315) (lf 8191093037137563779086) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 878300894926897196) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401632412) (lf 9372026947921477763116) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 64328745918533) (lf 1071965570952183878) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926620958785) (lf 8191237158922709663770) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11879653543) (lf 963875882702389312) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 806229005090111500) (lf 13490512069) (lf 13490512069)) (node (lf 893035) (lf 8781343808202534502408) (lf 893035) (lf 893035)) (node (lf 3391797) (lf 999906881227702340) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1171595) (lf 3309935) (lf 1171595) (lf 1171595)) (node (lf 8855301943827497320616) (lf 13423067166) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916741) (lf 1071941381091909658) (lf 14295916741) (lf 14295916741)) (node (lf 679987) (lf 936845488912203788) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 16644595832) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 139654889193596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846086340636) (lf 1112496872717058108) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 2072701) (lf 8707709957593427836942) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 1080971124496269356) (lf 319523) (lf 319523)) (node (lf 12819325103) (lf 1135030264822464608) (lf 12819325103) (lf 12819325103)) (node (lf 16443547813) (lf 1112519963803762768) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 8781713113267584204826) (lf 3227913) (lf 3227913))) (node (node (lf 7181131823) (lf 123158725222496) (lf 7181131823) (lf 7181131823)) (node (lf 14027399305) (lf 882782500765073420) (lf 14027399305) (lf 14027399305)) (node (lf 59930565189677) (lf 1062946278210371592) (lf 59930565189677) (lf 59930565189677)) (node (lf 3408193) (lf 1071986465498316908) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 8191237177614407335996) (lf 548871)) (node (lf 1342130966965370914) (lf 138551888470140) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 876635) (lf 1112497969007476748) (lf 876635) (lf 876635)) (node (lf 13429788193594314408036) (lf 7674692286165279014920) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 147337511141389) (lf 3482023) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466419) (lf 102265856147496) (lf 1466419) (lf 1466419)) (node (lf 2007253) (lf 96768030072868) (lf 2007253) (lf 2007253)) (node (lf 2007251) (lf 7231970430594467725324) (lf 2007251) (lf 2007251))) (node (node (lf 10404369013426366930962) (lf 17046683715) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126004373065261234) (lf 109962705862680) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690001951) (lf 1112503469786923068) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658067517) (lf 8191237152325639897102) (lf 8658067517) (lf 8658067517))) (node (node (lf 1351717) (lf 1144021519279570988) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 8412724220483030745172) (lf 17114325151) (lf 17114325151)) (node (lf 134705543946405) (lf 1071978764487606323) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260685) (lf 891809494249029668) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3211601) (lf 8781713131959281877052) (lf 1597579)) (node (lf 130304812916909) (lf 1117015865977405536) (lf 130304812916909) (lf 130304812916909)) (node (lf 8634058124478226382986) (lf 1112519959240359948) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1957999) (lf 8191291192222633558024) (lf 1957999) (lf 1957999))) (node (node (lf 927837190347636870) (lf 3187075) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134702591025317) (lf 125356003328046) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101255893) (lf 1112511164757819428) (lf 15101255893) (lf 15101255893)) (node (lf 7852564533) (lf 8781541968785162420236) (lf 7852564533) (lf 7852564533))) (node (node (lf 10537361549) (lf 1008913529384468508) (lf 10537361549) (lf 10537361549)) (node (lf 35738221912093) (lf 9150593952646429409308) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699579551) (lf 1112497972765573188) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634616894) (lf 1062927585975828494) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125906229469349) (lf 878304193998700596) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 738665109102297096) (lf 581699) (lf 581699)) (node (lf 16711999717) (lf 6936606350433440595976) (lf 16711999717) (lf 16711999717)) (node (lf 3473689) (lf 8707745998485074772004) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006706695) (lf 3342685) (lf 1062957272789778500) (lf 1006706695)) (node (lf 7449468943) (lf 1117024662070427760) (lf 7449468943) (lf 7449468943)) (node (lf 14966972559) (lf 1112496869630050318) (lf 14966972559) (lf 14966972559)) (node (lf 131407143362735) (lf 7674485122781442850828) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 116560313417874) (lf 11543863340) (lf 116560313417874) (lf 116560313417874)) (node (lf 1466535) (lf 123158187999296) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 135802840809540) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 7305604285601620901902) (lf 2040055) (lf 2040055))) (node (node (lf 10551960982613777367054) (lf 878307491728326696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139101174472885) (lf 6862999537914772619308) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843409) (lf 135802840416324) (lf 1843409) (lf 1843409)) (node (lf 70927023743073) (lf 1071953478673088538) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15503515811) (lf 1080971125435793466) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 999873890375589896) (lf 1630279) (lf 1630279)) (node (lf 16711753897) (lf 8707502788712033533960) (lf 16711753897) (lf 16711753897)) (node (lf 3457321) (lf 1062939680603734052) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188972293469052934) (lf 3539303) (lf 1062963869859545168) (lf 1188972293469052934)) (node (lf 1071961176664227982) (lf 102265050841116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6107603027) (lf 96767358984218) (lf 6107603027) (lf 6107603027)) (node (lf 16175194321) (lf 6936714439023520940044) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429642887) (lf 14362894422) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 131956428636256) (lf 12953526453) (lf 12953526453)) (node (lf 6510305309) (lf 135805525164140) (lf 6510305309) (lf 6510305309)) (node (lf 8255135803) (lf 882802293517877262) (lf 8255135803) (lf 8255135803))) (node (node (lf 15100797085) (lf 878307491996762156) (lf 15100797085) (lf 15100797085)) (node (lf 4362592287) (lf 8264979113515059462196) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418382426148) (lf 135802974634054) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195139) (lf 8191246166121964421146) (lf 3195139) (lf 3195139))) (node (node (lf 101716168319113) (lf 1035933476740448320) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614601) (lf 1112479277309526028) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007723) (lf 7305649318299359805448) (lf 1007723) (lf 1007723)) (node (lf 3473719) (lf 999907980739330118) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1161964990027153414) (lf 3342661) (lf 7674737350748855124028) (lf 1161964990027153414)) (node (lf 7315234853) (lf 1117009265149542484) (lf 7315234853) (lf 7315234853)) (node (lf 1794253) (lf 1112503466565697548) (lf 1794253) (lf 1794253)) (node (lf 13429788193594314358828) (lf 846751505326768136) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 918820095354028164) (lf 3424627) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 417811) (lf 102266124582956) (lf 417811) (lf 417811)) (node (lf 52232641372183) (lf 1112492473059868708) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 8707709956493916209164) (lf 2056403) (lf 2056403))) (node (node (lf 120407194837147) (lf 105562444922904) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548349) (lf 900814493943431196) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 1112511166368432188) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180221) (lf 7674737325460087685134) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 55528894308389) (lf 878307492130979886) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806492703664705601592) (lf 9372026976508780085344) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 61029808136231) (lf 1071986461673111660) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211535) (lf 1071953479344177188) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 8191246189211708604484) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 1144037459983581280) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480325) (lf 135799082319884) (lf 15906480325) (lf 15906480325)) (node (lf 62129856897071) (lf 8707863076682223829000) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 466995) (lf 105565196386356) (lf 466995) (lf 466995)) (node (lf 16711950551) (lf 1071946878650048548) (lf 16711950551) (lf 16711950551)) (node (lf 16712114389) (lf 8781587004781436207116) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914386186381) (lf 774706001822973982) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899919622172) (lf 6420241643651337650206) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161194654) (lf 1112511166905303108) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1148555360443678942) (lf 7231862351899992031258) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6641602578041397330052) (lf 1008913530995081268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 846751500763291656) (lf 1630403) (lf 1630403)) (node (lf 16175128745) (lf 8190984947447971807240) (lf 16175128745) (lf 16175128745)) (node (lf 3195163) (lf 8191246171619522560036) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 8781587036667273412678) (lf 4765048839)) (node (lf 97318524477583) (lf 1144046259834699888) (lf 97318524477583) (lf 97318524477583)) (node (lf 184725470445649) (lf 936847138313863182) (lf 184725470445649) (lf 184725470445649)) (node (lf 9372026984762365821102) (lf 639588121490604044) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1237015) (lf 11677491246) (lf 1237015) (lf 1237015)) (node (lf 2023615) (lf 139650862661696) (lf 2023615) (lf 2023615)) (node (lf 745499) (lf 135802975027270) (lf 745499) (lf 745499)) (node (lf 2039929) (lf 8781343811501069385742) (lf 2039929) (lf 2039929))) (node (node (lf 14966579355) (lf 1080956278874701864) (lf 14966579355) (lf 14966579355)) (node (lf 103915996946589) (lf 900825490133614636) (lf 103915996946589) (lf 103915996946589)) (node (lf 7181492323) (lf 1112503470458011718) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590881) (lf 7674692296060883664922) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1384489) (lf 1135014320964337722) (lf 1384489) (lf 1384489)) (node (lf 12027736550504384708614) (lf 1112519958971924488) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117019166727536808) (lf 792718205939564552) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3244331) (lf 936852088397889596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92368171745412) (lf 3260781) (lf 1071978765695696990) (lf 92368171745412)) (node (lf 106114751783081) (lf 123155772080156) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107586579) (lf 882790197346467866) (lf 6107586579) (lf 6107586579)) (node (lf 16175177905) (lf 8191093036038052151308) (lf 16175177905) (lf 16175177905))) (node (node (lf 1261038683667218440) (lf 15301959780) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711688377) (lf 126459138850916) (lf 16711688377) (lf 16711688377)) (node (lf 8389402709) (lf 11812208691) (lf 8389402709) (lf 8389402709)) (node (lf 16980598971) (lf 1062946278613024782) (lf 16980598971) (lf 16980598971))) (node (node (lf 15033680028) (lf 963877534184423468) (lf 15033680028) (lf 15033680028)) (node (lf 4228243487) (lf 8265006138411358617658) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681093) (lf 1112511167710609488) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326211) (lf 8191291202118238208026) (lf 3326211) (lf 3326211))) (node (node (lf 12416589993) (lf 1116998270033264704) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 135801498337292) (lf 14027399365) (lf 14027399365)) (node (lf 16040943843) (lf 8781388844198808289288) (lf 16040943843) (lf 16040943843)) (node (lf 3506491) (lf 999913478297469008) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 891816088902877244) (lf 1335429)) (node (lf 33538124849165) (lf 1117010364661170262) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794255) (lf 1112511163147206668) (lf 1794255) (lf 1794255)) (node (lf 139104127590573) (lf 8707745983091911983112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 1466515) (lf 126455380754476) (lf 1466515) (lf 1466515)) (node (lf 14430134471) (lf 1112496871106445348) (lf 14430134471) (lf 14430134471)) (node (lf 9224480056518695862450) (lf 7674728317161321299980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618171440365453450) (lf 136352529055768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 8855301932278463594524) (lf 33539064504365) (lf 33539064504365)) (node (lf 12913288357932668993566) (lf 1112518862949941308) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 139105000128700) (lf 891790800135438350) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10773348927599370608674) (lf 1080959577409585198) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575601) (lf 12013928567) (lf 12953575601) (lf 12953575601)) (node (lf 15504007367) (lf 135805524770924) (lf 15504007367) (lf 15504007367)) (node (lf 3326223) (lf 7674692301558441803812) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 8191291225207982391364) (lf 13221568645)) (node (lf 1062946280693858444) (lf 1080989267981631588) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 806234502782550030) (lf 14027448519) (lf 14027448519)) (node (lf 13503584177088541573222) (lf 1062924287440945160) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1728659) (lf 3309953) (lf 1728659) (lf 1728659)) (node (lf 974871) (lf 138550545711156) (lf 974871) (lf 974871)) (node (lf 16711852233) (lf 98417297588260) (lf 16711852233) (lf 16711852233)) (node (lf 16980549813) (lf 999876091680899084) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861581) (lf 1080971123556745246) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187757) (lf 8486276979910565527582) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 1112518863486812228) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 8707601877799440515098) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113556504708) (lf 1116999922052169780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459221260487139394) (lf 882803942382665736) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712081637) (lf 5682236760618164142088) (lf 16712081637) (lf 16712081637)) (node (lf 3326235) (lf 8191291207615796346916) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13355786375) (lf 3391845) (lf 999907977518104646) (lf 13355786375)) (node (lf 131403519221903) (lf 1144050657881211000) (lf 131403519221903) (lf 131403519221903)) (node (lf 184725470445649) (lf 1062927585371848718) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084202605) (lf 7231817308207136849932) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5838675991) (lf 12483387450) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 16107765872) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 135803646115920) (lf 14967070931) (lf 14967070931)) (node (lf 2040053) (lf 7231862345302922264590) (lf 2040053) (lf 2040053))) (node (node (lf 14966579343) (lf 1135014319756378152) (lf 14966579343) (lf 14966579343)) (node (lf 7084401006900703232156) (lf 9298167914032467279916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 59930162520133) (lf 1062958370958917683) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889394241) (lf 846761400931418138) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 97318121824421) (lf 109964048228416) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 806222408020246540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 7674539163777948139528) (lf 7449976939) (lf 7449976939)) (node (lf 3440943) (lf 103365905219644) (lf 3440943) (lf 3440943)))) (node (node (node (lf 109962438189190) (lf 3211631) (lf 109962438189190) (lf 109962438189190)) (node (lf 132504104607917) (lf 136349911810076) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 936833392875012122) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 846773496364630028) (lf 958515) (lf 958515))) (node (node (lf 32437539397651) (lf 16107044931) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124059) (lf 139654083887216) (lf 4094124059) (lf 4094124059)) (node (lf 1567320846489043028) (lf 882808885621522483) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 16846250171) (lf 7305757407988951777294) (lf 16846250171) (lf 16846250171))) (node (node (lf 15033958556) (lf 1026927928967725100) (lf 15033958556) (lf 15033958556)) (node (lf 12953575599) (lf 1008922878186094676) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 1071971067906097203) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 8707863086577828479002) (lf 3383707) (lf 3383707))) (node (node (lf 3959808045) (lf 1144019867797536832) (lf 3959808045) (lf 3959808045)) (node (lf 13490495625) (lf 1112492471449255948) (lf 13490495625) (lf 13490495625)) (node (lf 62129722712165) (lf 891809492369981448) (lf 62129722712165) (lf 62129722712165)) (node (lf 3309885) (lf 1062971569662165086) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 936852085176664124) (lf 1335431)) (node (lf 103915728511141) (lf 1080987065200279648) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925315) (lf 1112518859728715788) (lf 1925315) (lf 1925315)) (node (lf 8855504637150434525356) (lf 8191246156226359771144) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 148437157003279) (lf 3449251) (lf 148437157003279) (lf 148437157003279)) (node (lf 11363716797751741530148) (lf 139649520484396) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430036119) (lf 936838887815667748) (lf 14430036119) (lf 14430036119)) (node (lf 8121131093) (lf 882782501369053196) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946378253) (lf 878297595318222876) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860061) (lf 1135017067730141212) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862863) (lf 103366106546236) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023824959) (lf 936826796409225230) (lf 70927023824959) (lf 70927023824959))) (node (node (lf 125905424130211) (lf 1135002772938129454) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953526449) (lf 12013535351) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526599) (lf 5239505895649074839560) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490067) (lf 846766898489557028) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1351813) (lf 3195229) (lf 8707863109667572662340) (lf 1351813)) (node (lf 1433647) (lf 1144039662764933220) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 135801498353678) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735783) (lf 792711609138135052) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147990675) (lf 10603749406) (lf 12147990675) (lf 12147990675)) (node (lf 1515687) (lf 125356808634426) (lf 1515687) (lf 1515687)) (node (lf 136354475983060) (lf 103366106939452) (lf 136354475983060) (lf 136354475983060)) (node (lf 991351) (lf 6051225688587089690638) (lf 991351) (lf 991351))) (node (node (lf 52228882915343) (lf 878296496611885096) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021045) (lf 7895990184446622285868) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838161) (lf 1112519962998456388) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841345) (lf 891809493577941018) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6912598055) (lf 864793392365174842) (lf 6912598055) (lf 6912598055)) (node (lf 7822338331541218279556) (lf 936823494652878856) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983273) (lf 7231763262812585050120) (lf 16711983273) (lf 16711983273)) (node (lf 3227941) (lf 8707863092075386617892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3408231) (lf 8707863116264642429008) (lf 13355901063)) (node (lf 1071961176731410598) (lf 92369446043676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1080987069898670284) (lf 78073916481550) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1657395039200723052) (lf 8707556834106585333772) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10671546515) (lf 1638539) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 123159530176596) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 135804585640030) (lf 16846119067) (lf 16846119067)) (node (lf 8389615707) (lf 8707601871202370748430) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606218076303) (lf 837764093187670060) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808193998979228) (lf 9297969756748374245422) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 64328745918501) (lf 1112519963132674118) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926084087873) (lf 8707745992987516633114) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 11342766217) (lf 1008911878976176192) (lf 11342766217) (lf 11342766217)) (node (lf 13490512069) (lf 1112473779751305228) (lf 13490512069) (lf 13490512069)) (node (lf 7449960547) (lf 693629117995892744) (lf 7449960547) (lf 7449960547)) (node (lf 3473717) (lf 1062957276011003972) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1269899) (lf 3342703) (lf 1269899) (lf 1269899)) (node (lf 1080961229026328744) (lf 117658348077086) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1745107) (lf 1071955127940530202) (lf 1745107) (lf 1745107)) (node (lf 111830139851395718072385586) (lf 999895883695505420) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738707987) (lf 16912572540) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 774704900767711256) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567320846488993820) (lf 891816085010481203) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 8658067579) (lf 8781496933888400261134) (lf 8658067579) (lf 8658067579))) (node (node (lf 811043) (lf 1116987274916986924) (lf 811043) (lf 811043)) (node (lf 12819325087) (lf 1144037464077221984) (lf 12819325087) (lf 12819325087)) (node (lf 15369543845) (lf 114357799878707) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 1062934183045595162) (lf 3326217) (lf 3326217))) (node (node (lf 1342104577880981538) (lf 123158725681248) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14027399305) (lf 1112496869495832588) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930661) (lf 1071953477465128968) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440961) (lf 129754184286316) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286739) (lf 3227973) (lf 8707746011679214305340) (lf 286739)) (node (lf 1417261) (lf 139651399639166) (lf 1417261) (lf 1417261)) (node (lf 181426532859970) (lf 936825693676134412) (lf 181426532859970) (lf 181426532859970)) (node (lf 13429734148749317144620) (lf 8191201120230085984264) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 147337511141389) (lf 3539313) (lf 147337511141389) (lf 147337511141389)) (node (lf 434227) (lf 138549740404776) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 846766893926080548) (lf 16443416773) (lf 16443416773)) (node (lf 2007219) (lf 7305757406889440149516) (lf 2007219) (lf 2007219))) (node (node (lf 10404369013426501148690) (lf 17047249022) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9224227824150620029082) (lf 9297870667660967264284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 999902477677985843) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389566573) (lf 8707745986390446866446) (lf 8389566573) (lf 8389566573))) (node (node (lf 55528088969251) (lf 878300895061114926) (lf 55528088969251) (lf 55528088969251)) (node (lf 9371810785588751483038) (lf 9298185950421209350228) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9003074083391570215076) (lf 122057804218462) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293453) (lf 936845490522816548) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3244369) (lf 1062952874743267388) (lf 1335443)) (node (lf 130304007577741) (lf 1135030260728823904) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432133) (lf 76974404296716) (lf 14027432133) (lf 14027432133)) (node (lf 62129856929895) (lf 8707800026287440527368) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 927837191354310794) (lf 3219847) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058213) (lf 131953073193006) (lf 12685058213) (lf 12685058213)) (node (lf 14430150857) (lf 1062939679261089828) (lf 14430150857) (lf 14430150857)) (node (lf 7852433461) (lf 891789700623810572) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684861595) (lf 1116978478823964700) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810909) (lf 9371954881531346681884) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699514015) (lf 936856486645727300) (lf 140202699514015) (lf 140202699514015)) (node (lf 140204578824415) (lf 1071934785230585870) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125905424130181) (lf 864790093830291508) (lf 125905424130181) (lf 125905424130181)) (node (lf 680003) (lf 1112479277041090568) (lf 680003) (lf 680003)) (node (lf 15504023721) (lf 7231754255613330292744) (lf 15504023721) (lf 15504023721)) (node (lf 3490073) (lf 8781532974780047196196) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3162463) (lf 1071964472044535876) (lf 1543577607)) (node (lf 61026049777679) (lf 1135039056821846128) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714383) (lf 891811142040076302) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017742) (lf 8190993956846249820172) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116560313335940) (lf 11543273516) (lf 116560313335940) (lf 116560313335940)) (node (lf 1466519) (lf 131954281152576) (lf 1466519) (lf 1466519)) (node (lf 778331) (lf 108863462883379) (lf 778331) (lf 778331)) (node (lf 2089207) (lf 7674539167076483022862) (lf 2089207) (lf 2089207))) (node (node (lf 10671579287) (lf 109964250382376) (lf 10671579287) (lf 10671579287)) (node (lf 106115557073053) (lf 9150395803058917769260) (lf 106115557073053) (lf 106115557073053)) (node (lf 1859683) (lf 936857579513495603) (lf 1859683) (lf 1859683)) (node (lf 70927023743041) (lf 96767359057946) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11745419399) (lf 1116994971498381370) (lf 11745419399) (lf 11745419399)) (node (lf 1468229559387742274) (lf 1062924286098300936) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1117024664420122824) (lf 8781289765007005958152) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3522857) (lf 1071946879858491428) (lf 3522857) (lf 3522857)))) (node (node (node (lf 145137145552902) (lf 3178861) (lf 1071971069114302544) (lf 145137145552902)) (node (lf 97318524526761) (lf 105563585773596) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704933395) (lf 135801498451994) (lf 5704933395) (lf 5704933395)) (node (lf 16175194289) (lf 7231862344203410636812) (lf 16175194289) (lf 16175194289))) (node (node (lf 963857191810515078) (lf 15033524320) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416622761) (lf 136354475212896) (lf 12416622761) (lf 12416622761)) (node (lf 8389353557) (lf 130853695766579) (lf 8389353557) (lf 8389353557)) (node (lf 17114833147) (lf 891809492772634638) (lf 17114833147) (lf 17114833147))) (node (node (lf 15101075615) (lf 109964250415148) (lf 15101075615) (lf 15101075615)) (node (lf 4228341807) (lf 8855274923874838855732) (lf 4228341807) (lf 4228341807)) (node (lf 15906676963) (lf 999913472794427443) (lf 15906676963) (lf 15906676963)) (node (lf 3227907) (lf 8707755000186771390490) (lf 3227907) (lf 3227907))) (node (node (lf 12416524453) (lf 1035935129564659776) (lf 12416524453) (lf 12416524453)) (node (lf 1646791) (lf 96766418903052) (lf 1646791) (lf 1646791)) (node (lf 16040960235) (lf 7674584199774221926408) (lf 16040960235) (lf 16040960235)) (node (lf 3522871) (lf 1062958375522631750) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 8191246184813662093372) (lf 1106053)) (node (lf 4094009357) (lf 1117009268907638868) (lf 4094009357) (lf 4094009357)) (node (lf 1925325) (lf 999876089398845452) (lf 1925325) (lf 1925325)) (node (lf 139104396091621) (lf 7305793433487435923464) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828891447050372) (lf 3473779) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482931) (lf 105564659515436) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672278) (lf 882795691481915428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056371) (lf 8781496932788888633356) (lf 2056371) (lf 2056371))) (node (node (lf 6862900449933387776138) (lf 107215269134360) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026805) (lf 8855211860285916020764) (lf 35738222026805) (lf 35738222026805)) (node (lf 12913288357932669026390) (lf 1062952873400696883) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 139104664527037) (lf 8191246159524894654478) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528894341157) (lf 109964250431534) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441222253865320504) (lf 98415686901772) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 13208400242012121219110) (lf 1112519965682810988) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244303) (lf 96768030146596) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 8707755023276515573828) (lf 9463472261)) (node (lf 130304812884109) (lf 1144037459110920259) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758931085) (lf 693632411363393550) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574767) (lf 8781650052977196253192) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10109185075051814371347) (lf 3408255) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 466967) (lf 13423247412) (lf 466967) (lf 466967)) (node (lf 16711868617) (lf 1071955128611618852) (lf 16711868617) (lf 16711868617)) (node (lf 16712114357) (lf 936825696897597452) (lf 16712114357) (lf 16712114357))) (node (node (lf 1286285) (lf 878296495940796446) (lf 1286285) (lf 1286285)) (node (lf 95509714816837451367415836) (lf 6641602572536254922782) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161129118) (lf 1062957271447273523) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1148555360443678910) (lf 7305649328194964455450) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8412526040113757855906) (lf 1026927929504596020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 846775145363636232) (lf 1728707) (lf 1728707)) (node (lf 16711999689) (lf 8707493781512778776584) (lf 16711999689) (lf 16711999689)) (node (lf 3244315) (lf 8707755005684329529380) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9597689991) (lf 3342687) (lf 936857582734803014) (lf 9597689991)) (node (lf 131403519221927) (lf 1135043454868357240) (lf 131403519221927) (lf 131403519221927)) (node (lf 22549364817) (lf 936826795805245454) (lf 22549364817) (lf 22549364817)) (node (lf 9372026984762097385646) (lf 6051225687487578062860) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1677910035) (lf 13087653934) (lf 1677910035) (lf 1677910035)) (node (lf 2023591) (lf 14362935382) (lf 2023591) (lf 2023591)) (node (lf 8255168603) (lf 114361021104179) (lf 8255168603) (lf 8255168603)) (node (lf 1693423836756623476) (lf 693632416530776078) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10671546511) (lf 1080971124227833896) (lf 10671546511) (lf 10671546511)) (node (lf 139100905971885) (lf 1008916279237279788) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007331) (lf 999907975236206643) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590849) (lf 8191201130125690634266) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 22542605918217) (lf 1144016569262653498) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489772093634) (lf 74775381041160) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664419893416) (lf 6936669400828223897608) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3260715) (lf 999902483181191228) (lf 3260715) (lf 3260715)))) (node (node (node (lf 109960357789828) (lf 3309933) (lf 1071986462277091436) (lf 109960357789828)) (node (lf 132503030849705) (lf 125354795368476) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430150867) (lf 891797393312735258) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 8707601870102859120652) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 153935386189832) (lf 15302418532) (lf 153935386189832) (lf 153935386189832)) (node (lf 16711622825) (lf 139653278580836) (lf 16711622825) (lf 16711622825)) (node (lf 6510256157) (lf 12013928576) (lf 6510256157) (lf 6510256157)) (node (lf 17114816747) (lf 1071953477867782158) (lf 17114816747) (lf 17114816747))) (node (node (lf 123158188507292) (lf 1008900883859898412) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523341871) (lf 9298167921729048674362) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 1062963868517138483) (lf 130307497681061) (lf 130307497681061)) (node (lf 3416479) (lf 8707800036183045177370) (lf 3416479) (lf 3416479))) (node (node (lf 11879653513) (lf 1116999922857476160) (lf 11879653513) (lf 11879653513)) (node (lf 14027399365) (lf 846753699786547212) (lf 14027399365) (lf 14027399365)) (node (lf 16846282987) (lf 738665114269679624) (lf 16846282987) (lf 16846282987)) (node (lf 3522875) (lf 1062963873080770640) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 8191291220809935880252) (lf 1597573)) (node (lf 59927477723173) (lf 1117010368419266646) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925327) (lf 1062926485121556492) (lf 1925327) (lf 1925327)) (node (lf 139104127393965) (lf 8781532959386884407304) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1215997190170861574) (lf 3375481) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1482805) (lf 131952938975276) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 891802890870874148) (lf 14430134423) (lf 14430134423)) (node (lf 2007157) (lf 8191237151226128269324) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539877081226) (lf 774704907143184412) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 9150449837458353291292) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862875) (lf 1071960072789655603) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105000063164) (lf 8191291195521168441358) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10773348927599370633253) (lf 1080971124630487086) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 106115557171377) (lf 135802974158899) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 130850474541107) (lf 16040911047) (lf 16040911047)) (node (lf 3358995) (lf 8191201135623248773156) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1155205) (lf 3490135) (lf 8707800059272789360708) (lf 1155205)) (node (lf 1062952877965025420) (lf 1117018061242564708) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966989007) (lf 1112479277443743758) (lf 14966989007) (lf 14966989007)) (node (lf 13503521126143666995246) (lf 1071931486695702536) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10403111059) (lf 1597464) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 105565599039546) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950537) (lf 90168544387108) (lf 16711950537) (lf 16711950537)) (node (lf 16443547829) (lf 8781713105571002810380) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 1116979578335592478) (lf 1302559) (lf 1302559)) (node (lf 106115557187741) (lf 9371720695450234617886) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338129) (lf 1071964470836232243) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841401) (lf 8781388854094412939290) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412526040113757855876) (lf 1135006071473012788) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 178126521409602) (lf 1112496869227397128) (lf 178126521409602) (lf 178126521409602)) (node (lf 16175112393) (lf 6051171642093026263048) (lf 16175112393) (lf 16175112393)) (node (lf 3440927) (lf 8707800041680603316260) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3457381) (lf 8781713137456840015942) (lf 10134610055)) (node (lf 131403384938639) (lf 1144052853146370172) (lf 131403384938639) (lf 131403384938639)) (node (lf 8855446076609906966728) (lf 1112518859862933518) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946257) (lf 7305604284502109274124) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080563219) (lf 13087752250) (lf 2080563219) (lf 2080563219)) (node (lf 8120639541) (lf 16644636792) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 122057602613299) (lf 16846151899) (lf 16846151899)) (node (lf 16712114361) (lf 7305649321597894688782) (lf 16712114361) (lf 16712114361))) (node (node (lf 14966841503) (lf 1144021519011135528) (lf 14966841503) (lf 14966841503)) (node (lf 9298023808194401697964) (lf 9298185928430976794668) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930162520101) (lf 1062958371697426502) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926621089889) (lf 7305793443383040573466) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 11342766245) (lf 109964250579008) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 639588120886624268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742819) (lf 8191047997842755108872) (lf 7315742819) (lf 7315742819)) (node (lf 3522863) (lf 891820490170613828) (lf 3522863) (lf 3522863)))) (node (node (node (lf 109962438189188) (lf 3260783) (lf 109962438189188) (lf 109962438189188)) (node (lf 132504104607913) (lf 138548935098396) (lf 132504104607913) (lf 132504104607913)) (node (lf 5704933445) (lf 1112503467505221658) (lf 5704933445) (lf 5704933445)) (node (lf 811091) (lf 882802293383659532) (lf 811091) (lf 811091))) (node (node (lf 32437673615379) (lf 16107724912) (lf 32437673615379) (lf 32437673615379)) (node (lf 4228341787) (lf 138555109113976) (lf 4228341787) (lf 4228341787)) (node (lf 1567305452923551772) (lf 882808893070671932) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 16846119099) (lf 7674692289463813898254) (lf 16846119099) (lf 16846119099))) (node (node (lf 1335331) (lf 1035935128222482476) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 1135023667752697940) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 1071971072536854608) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 8781650062872800903194) (lf 3178761) (lf 3178761))) (node (node (lf 7181033517) (lf 1144021520621748288) (lf 7181033517) (lf 7181033517)) (node (lf 13490495625) (lf 882782497342382092) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930667) (lf 936845488643768328) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 1071978768916922462) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 8707863105269526151228) (lf 1597575)) (node (lf 97318390243469) (lf 1080987063388209219) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925339) (lf 1071933684510515212) (lf 1925339) (lf 1925339)) (node (lf 9298240007368015970476) (lf 8707754990291166740488) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1215997190170861574) (lf 3473785) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 103916265447589) (lf 102266258800686) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631447) (lf 936847139790258212) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 7674737324360576057356) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093878299) (lf 810733699330375708) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977645) (lf 8412670146501176623132) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862815) (lf 103362683920444) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023726687) (lf 8707863079980758712334) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 99517413499043) (lf 1135014320159031342) (lf 99517413499043) (lf 99517413499043)) (node (lf 869299194305118384) (lf 806221308240166920) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143297191) (lf 5682227753418909384712) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375385) (lf 7305793448880598712356) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1613957) (lf 3244381) (lf 8781650085962545086532) (lf 1613957)) (node (lf 3154436111) (lf 1117019164512288870) (lf 3154436111) (lf 3154436111)) (node (lf 16040714439) (lf 846754799298174990) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 6936615359831718608908) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295670941) (lf 13087522846) (lf 14295670941) (lf 14295670941)) (node (lf 1515671) (lf 131953878499386) (lf 1515671) (lf 1515671)) (node (lf 136353804878024) (lf 103365905145916) (lf 136353804878024) (lf 136353804878024)) (node (lf 1040503) (lf 792718206342217742) (lf 1040503) (lf 1040503))) (node (node (lf 52228882882575) (lf 878297596123529256) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021037) (lf 8412499018511429255212) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321425) (lf 107760730013747) (lf 15101321425) (lf 15101321425)) (node (lf 70927023808625) (lf 936845489851727898) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11745435815) (lf 109964250529850) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 936847137911209992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712081609) (lf 7305550239107557474312) (lf 16712081609) (lf 16712081609)) (node (lf 3309861) (lf 8781650068370359042084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3424615) (lf 8781650092559614853200) (lf 13356032135)) (node (lf 1071953480082833550) (lf 94568469331996) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1080987069898670280) (lf 135799216537614) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194349) (lf 8781343810401557757964) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429642899) (lf 1638467) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 138552693194836) (lf 3825541145) (lf 3825541145)) (node (lf 1126021967331868826) (lf 129754184122419) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389615675) (lf 8781388847497343172622) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 878304193461829676) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 9297996778346138517550) (lf 1564735) (lf 1564735)) (node (lf 59930162274341) (lf 108860241657907) (lf 59930162274341) (lf 59930162274341)) (node (lf 116061638510497148659695712) (lf 8781532969282489057306) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 101716705222821) (lf 1008913531800387648) (lf 101716705222821) (lf 101716705222821)) (node (lf 110514274869385) (lf 738667308125552652) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 792723703497785352) (lf 8255299691) (lf 8255299691)) (node (lf 3359031) (lf 1071964475265761348) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880044) (lf 123155906297886) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916741) (lf 1071941381696372762) (lf 14295916741) (lf 14295916741)) (node (lf 2023669) (lf 1062946278478807052) (lf 2023669) (lf 2023669))) (node (node (lf 10404224882845128286226) (lf 16912449603) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138001394393243) (lf 1134992876326060056) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 936852081955274803) (lf 1826911) (lf 1826911)) (node (lf 8389615725) (lf 846754803861651470) (lf 8389615725) (lf 8389615725))) (node (node (lf 11208532131) (lf 1116999921515298860) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 1135039060915486832) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079493) (lf 114361222824016) (lf 134706081079493) (lf 134706081079493)) (node (lf 3178765) (lf 1071941382300352538) (lf 3178765) (lf 3178765))) (node (node (lf 1342130966160048162) (lf 131954818244720) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1646729) (lf 891789696731340812) (lf 1646729) (lf 1646729)) (node (lf 62129722662957) (lf 96766151098376) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522881) (lf 130853695914094) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p43008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x232e45688968e2f1c5c46548d583ea25e2465c8c111fa1d3c46c47c5910a1f1238bc717118a230448b88d52262232a46ac3790fbe07d446a47df80fa0c2e14886f306151c5e38b8341068e45023bac2b70fbe1dd444b86d28e2f23041bc871705ca0e7c13a89168e2f245c03c82750e2e08da48bc8fd0e9623ca38bc0790046004413a8611036608c22a3c8e70a8e23043ab87410e2e245c89b899d13020d2489649698c261c6248bc8c10e9a23f438b88c10eae151c48b8979069244f24a9c6b31293197c38849178e2e0de436386e70e5e151c46089170d661c541a488c4922f245c32f8718922f44ac1a4896909de245a38bc8c10eb61d043ab85470d9a27c44b089e913ea184c37387170e220d4c35984bd21fe05ba2a3c8c112a644cc2a3877193ea1d6c51645479182254c4f886e70a8e25244ee8759143a0b8435e89b713561ad438a8711061a0cf430789c114360d8434d877091371ff444e889a936f0c7c8944547918227c4103807d0eae1d6c4f489430a8e269c894830d062a435c4de454785c21b9c36386bd0842106414786b50e2217cc30790f913c21a6c36988990ede21542b285470a921a544f2863d0e5e1cb44c8c385092614aa4a9c8c12286254c89f830d136e272c1998990939726745168737144d26763a6874114ad264652389910e9a272c89881f5133944c603d82712261264603d89c1073607d48988990948f451450e874d148d45163a58757144d450e460913f06960d148a0c0110042030289fc8e70e9a1d0448188fd227b008400886e70e2a1acc89dc6b5018d44e650e873f145944de3ab8741149609d44c0512b86960d4c895477187161ff43b8889b0da544d63b988a0a2671d043a189dca263190412f512f8f8a221444f512d80f2292c4c08613046d44ae4b0875b12dd254e4a4874d12a526de89489ab0e9a26da894c2e10d7a0a1c34f8189224f1b4c14c9125a22a22624f8c9f1144e1d3c4ee49f18e9a1d6c4f851238d161c4287fc38521fd448635a8714a23f1ad488ec6e70e2926664cc80ec8f4722743d150ff80fa01ec07190fea2370b9435c828f004600441a282ab0e32183c30981b0906b20d4430c88510c144663d080eaa22f1e7c07548898eea222433e47a18f42445645487daa2271bcc39851118eea1f7c15b485b915a216a885c0eb21bf0adc84d879e93331e8c44e87fc918326644604883910a220a4ccd0df133223e488588d9139f1d1c48149a1934226040fa89cea217008400889030e8a239c25990ef82d2030a4ccd0df0ca6108c208899906f243bc46e910b11f2239c36c86d50b761d441cf88fd06921b9c30e8710a2172374877899921be23e432986d90b5e16ec473875106f2108c208839b221609a430e871911f9442e36384230832008c00c864b03961ccc397910b221f1a3c168510d932207d44b7510b8042006424d910982a2039a883c59905a143be4cc816911f200840088a4f8966030a4ccc6c721be194c21184210832009401091070a8243bc25b84ab096227b44898a1508e61d4c16c86c301aa293c37387310e5a0b0c1af838306fe192c2c98999138e1a540dc82890d6a0adc4d987df061e1dd43fcc7f9071543be86f91070a824424363865313da17443a98a4f0dce1ac43988711070643ba883d10721bd442625b88dca20f23643ae88e6a20b1b9c38882250e29440e4f6875d144544061fc90eaa1df18541bf899921de25f23d3c3f90ce2116a3b9c7730f4d43fe2928160a1fb0a4436386f30d2943ee1618694a1f327840c58960a1ef0a3c15550f58dce1c42879c54508b143c6105820d1cfd43be0fa89c6a1db3e2c1098e62a1d7151422b50e990b622b43cf50e78316074a872c85b115a1f02871c21321c3176c30450df91e623e42df88dca1bb22b441742618dce1cba12fc25f0592098286dc17f039543660a58147022a0a44182868905a11c6638c86810e2d435e14886ed061143561488302871f0d8c1c782b721361fe284ac407010e425440b50d386f21cc2868c12f219f01e401b808ca19b12641e850cb80f208b42188039011d43264358807912a201a863c2c9073d41ee01d907a8fab092c15b87d5218b22743f143d3875a0f4a861c079007610bc04750c194a6288c3a489eca17f0bac0b950bd843e023a85dc07b0149420e03c9082a17322943e4476981061e0c3b48807077142de3c290b590f221023e8c3a30abe0ee23b5c76b0fa142ce2f38424a16319bc22e50af87460ee40ca90ad90161efe42687bea157135434a50a9887210ec13247cb914e1f2a853c09b210f421c3e550a58876116a851c4d9084942068408082a14310e4332845aa13f07bc0384831891e19f4418909d9152222a407c8a5101d426e45687dea13308f4329827ca12f1f2484ac8a50efd424e025809aa12310a4330843908b5423e1c286e7060d42363bf878b914a1e2a845c8a50f5542263d69087914e1e32842c86f109a1e1a841c42b011d42060c987830f7b22543de507f88760292230c40f082e116222fc45f0812118283ec463091d0c1e363851f0e61070636481c105a1069e1bf86f3060d06760ce81a7005941ee21783bea0f31b1c32190778392168283ac5490ac941ce1698287031e0c7c14c507183da076c16841a38a92163a0ccc199034600b2367c6bd0d9d2d6635e86c116b1) (q (ReplayFast.packedGroup 6 0x421430449bd8b2e0f741e949b782aa14aa4d9c9ab03ba0b424d5c1f100e5269e0a7815305a126860dd81a2933b21344374995885e024a298c041078114b629884150a59264620b841f0a55262e363837f22251cc6363873092fb00d41fa83c086070a44181496f82f242024a9c7890bb61fdc410c821080d253640288249293020c4a1c44f126f1e243fb882c86070df4181493385da24c61bc839e92570fe422c4913808a2446041878300d21dee44a877a921b1e34481c8a710d123e62e084c085f70a2407982fa91e70a2417d48dd89a204f408048d98ffe020a402c8a710092346332845691971dfc04048c5a1161dfa455c081076e1ffe3c487f710191fa645387810fbf047404047db902622543c7476f908e229441142ab8ffe2004455429b915a1fa2011c8dd0a8e170c01140258702096a011c8f30556151c2118419082201ec011802509661acc3b7829a84db0dd4136476f8d8e1b9c1bc87150e2209b4130834911950a6e48888f8804b008c155801102d20084061402380460aac2a380251262423c4fa873f053500960118547004a0a6e4f685c513a5009601182ab0a8e108c20886bd0e7e27d437380250d661c54388890d061a0b8c2a0829b0b4e278430e869b069e1b4c4d3889908431dbc3ed8774804b1b9c363842308421044012802113b21f7c4ed847301b6231427f882f05ae269c35a87150e220d3c30e828f0acf159c34a48c5853616cc4e947df8956274a18cc0db08c61242011c2ab0a8e1d644e780230b4e0c62011c0230b660c662a0829b8dce1b1c21184191339008e21184210832104403d80250046008418c85b10fbe271c1b08289118a1a5c35a89b3061e0a6a3fdc6c70a361cc416584a285370b4c14d87db0ede1fec1c5429b85a60a6a462ca370dce108c20888c5094a244c38a8711142a0b6c06a830d0c3a0d3c4d986a522321dd2462c6e70846104401080110e2a1c4430e834f018d0c6637385c70d5212cc256847312561c42155c54706320aac4c585c511e6274c3ae89fa85570c642a382ab0b7a231452188d1129923162a382ab0b7a0c64468894d11892346211841900f61b1c1bc8261132a09b60df826d04b50aae18c88f305560d241a28339061a234446c88f90eae27044d58a1b05121a7c481492788321044476c3f908ad23664be875712dd23462a385c511b92316529874514451dc6143869f0ee1230624c852a8633151c2e082ab061a0c6434b86b30d6a23641a4834b118216e446888ed118a0a1c481c18f0ee123662a385c111b123065118a0d09de249a3b8c6bd05ae449a18cc5470b820c6436387708633151c2e083190ee3230447c4319804a108c01185470b7216b42a887710dce1cbc18c90fa8ee31b9c4a443198dce108420c871713221cba155c5471266170448186b5223a24cc4818547051e0b9c35a82ab034201f486b877104ee0e7c1bb8375063202fc4a149178d1a1c5218cc419084214bc4d0891706321d048864917938e1d044e0431980fa25f45118937124e0c6448b49338a8e240c14782e70d6a0aac0d281a10846104430e87189207151c21184210832104403d80250046008449989530b82240c35486c50b6217043738713125611cc249899d8e621c5c4bcc3830c95254e47c89b70a8e254c4c582eb004600444a6899d06f20e7c13981b512f126de2a3895313160bac0118011148625341bc839f04e625e44db81b49317262c50e8a430eb627a24c5d10313161d5c4ee497992a601f486b854712f226dc47c899d8a8e108c20c894d13161d5c36386e7133a27724dbc5470846106450e8a430eb625344f486c70dce267617583790e5e0e7c13689958b4e192a4bcc9b7132a1d5c3ad897913d20bac1cf83791299265620884230c3a271c4d98a3712fa26745214979936e262c3ab89c313d225e413681f5132926de20884230c3a27044d58a1d143625bc4cec18f062a17fc7cc498b8eb21d6c50e48d991f22364473498185d60de44b0c277073d254e49985471287170c26147718ee24302499c5470046006400886b322821c5438c86e7128624cc3b882eb129a183c3098277036a0e7c16481f30b8601ba4a6d1390eae1d0452549438a8e1704481c8e712061d14479493380fa435c21084190046004451189c71366294c860874502c6290c49b852f0c1e184c2838a3712fa06d40c783151f2d24ae36385c10b6216f42a8861d0d2a0b0c162872f0c96099c12d49178a0e03cc7a748cb8c96169c30e482f8d7a1a7483e86d3119620ba47ec1d3056e426c3e048d98eb6236246ac143056e43143db4771a2661dc2460c8e70e82240a3efc37f0fbd1dd6143829a8e2f1b1c373872c8a8f23042a387170eea235439b88fc91ab295c3a789f511aa12c450348d582d2284452b84f312551dd62a3877502d2008400880c10eea1c5c2a388c1004200440b480c30962446c46a49118e7e240a46aca070e7e27fa3bac8d90e2e23043a189028e2f23042a38717122e150437386c721a61cc41af837f070a0e0c49988d50eea24343ac891091ab250c3ac894c8eeb034417187750d621c4430a89530eb2270c46a899492a726f44c581f512c11dd635e89530eb226f44c5877513c1254e35e89c3132a28cc3bac28903721a6c3ba493392621d6449949178dce1b1c01080110a821cb44a9913b1291) (ReplayFast.packedGroup 6 0x20828e0c23d015146fe0bf802ca36340643bf91b11f9946ce2668102a36304dc3c59193236604747a685db236146ce09b878b2326176c8d9486fa032084c4378082a37b101427c51bb824643322c2c5710b0a1a52437d0190426176c43751b987e60eea8dbc9030fca13ac304517b807a45ea8dac87b0c6d46ce09b91a91e9a46c66808d05029a052c0a3901703b2131c3f083a3074a400c806803500aa0f7c03851a9a11613348d48100a35f131c3f051ad823a46ae84584cd020a46a600487e0a34f0fdc03a51a582463d328d1c033233d46862c4871b0c69467e0f0806ca33b02cc088516d872a45b28cdc255217546662ed87e0a32f10fc8cac5970c95464e7029191808a02628c7d16d00d915ae2b5918d8b2615428c5c255088e029a8c4d01b0caa40728b1c045223b091404d5103808a026a86cc44100b602a2866c0b3018542f6379837f060941f609e88dd0002026250ec0270181286e2cb89bd87ce0f4a4d9c59707a526ae02d880083b307640f582d09343110402d80a2916b01143bf878b013522b61d287e09153026c00181fe914f00c44d948a580fa436244ec447220522561d19162912700c44d548918886287218cc6c30631223e36089a0911b10f4866488b80f242f20d1c6c10345164636085908b1f1b042c743b787460eda1dac3a307690ee61d183b8891f1b0c24748858d8641f2368c6bd0da11b4e35e86d289231b0c24847258d7e1c92391c6bf0e450f361d283cc878f0e941e343cb874a0f2a14cc28705310a76143829c87930e941e448518522286a40dc4452239200621f89bc8fdf20043f747d790021f5a3e3c8010f8d1ea640087a88fef227440d479d913a1e723cdc89d0f351db63fb876c8fa71fdc3e947b58fee1ed23cac7f70f291f9645387e4801b229c006479990a21e6241bc851106d215e442885690e722a4445476591521d9242ac8a910a902be45680ae909b213445a47f5909a1fd23b3c8950ecd204e44a88128fc322943f04763914a1d8a423c8a510e5207e45288468cfb224c33e481d912219f240dc88d0cf92066447867c880f207420348179036101a3f2c819080d1f8e40f84068fc3205c20342b78fca0ada3cec7e3056d1e5e3f082b6815f1e5c057479b8f3602ba3ccc79d015d1d963cc80ae801b1d94006476d8eda00323b3c76700191d8e3b1800ca30f0494046840d0221461601a83be92fb0eac4be499580f22652130c6c704c114c61d58530a1a71b1c869411380fa044a087c07d021d045603e8114822f01f408b43d7875a0f5a1e7c3ad079d028603d80a0815301ec054472d8d8e1cb2184c29106111cd636387348e5f1b1c397411180fa0442239c3af08e5024603c8090812701e4049408b80f2022a1dec3ab07791cce3638732a0ef1b2483b45a18d921682839c6a520e50f561d683d487a30eb41e84551876215421ddc3ab07750f0e1d583c287830eac1e043bf87560efa0c1c2930305029e03d80a6814701ec051507f80f641fa047c079011d023603c808c89471b2c25140a5888e02928c1c43b13e941ee1d5907aa30318e4289887990ee212e43c884aa2ff0154018917d87d201ba8bdc2d122f30a8c0605177900a1de28bac43d118145ce12690daa2e30934168487b909a21ea2bcc5690af21a528b7c71f0c711e064538780a2db0e748ac516b87fe01da8b4c03d0361459e02583a50ef21e34408806700d2026404d83c901aa0db48b2c1b911f9458e10c855f0ed11e063c0915ea2c31e3404c813702d945660289158a2bf084c041515d872a094c140515b8b12172a8acc05305a1455e2ea863891fb01a403382df11f945562a9860ca1cb43940e951538772454686486068efb1fdc3be514f88a24536412914ba25a020203bc1ef00eb01d40078076a2931c2427c5147809201a28a2c3f90981427615b867d213a1f820dbc1e705a106be0db8015035d029603d805904ae02928a1c2e7018144fe0038104a27b0ffc037513b83e20b423f3c2b710021f9a3d6c8a70f5944e601380c6a26f1aa43894b4b85ea2d2a899c3ab084e0ef288ec07b09b2057488e51318ef244b64538780a25714fc22b5129875601041df51278e02402a0d3c291034d2106420887910114476088801b0145446e090811f1cb5290e37887308f93290c3e4511987060972889c04f221b00c40365103814e190429750ff8afa06ca87dc12f02d943e6384860890bf227442f50d7a18a4062437c787109a21bc30490c58e024072445c88b0cf9430608280070405426e01b812901660322840c01d03611ee642887b894af007c2124a5389ee292e41e882490d321a44538824948f0fe426147ab8f56290e4528802906722744194a37837e0972182c291060928ce02790ba945b17bc2f68694944f1f3c3d8810294470eac01a83f5077d2876395852e94371bb41824a1587621a52508c53909f1283685c8866940f11d427d47f390f21fca3c4c7f70f1127fe08d8084907b229c41e49f180f227c24fdc3ab085e00ec2be83be93eb01ec4f8c04f014527b636586c70a6527a6206840913cb1b2c363852893c3103c20485970cce192a36bc6d70d291ec643c87b093bb096c32849db830a08d24e0c9c10105276624180c293a7087413c49cf890602cc4e5c03f0185271e30490850109210e4ce884293870a54149802c9383))) (q (ReplayFast.packedGroup 6 0x481a8d2ce8903b6486408c80891a0234141d2804b1f9a021c3c3877f0ed61e2c8e4901b0cc6463c7ca81790ec607bc8ae921d050208f492191a4a43b076c6808d05073a4564886518f8442463a8e4d2190232021c3c3876b03b63f3404485e1048a47240ff8f9502ee08840f0921ca487012c0fe80f7013d47262f082452432046492151938aea46261f9907a83b704bc0ed48c19182026a50dc2272185076e0ed8e8923124724220805b2326400c9288a1b2035494690c8119010e1e2402d9250a327016c8c988012035492e37d8618a32702242168e890bc2464c220805b217608f490c8119011208847ca924382f2490a8e4d1891c0a3a2490c811901123bdc92b808720361dfc3c5924b1f99464e11880410b060f741df51899c0a3a2490c811901123404682900d0092472480d85e723123bdc22391932006021c3bf8783101e1dec40383b90aa6451c0e6865f24b2192c2e585c904b2095c36c84af134e0b4492dc057247702c40735193a392406c80691891dee076c702807b0112179c22383ab085a10942628e89243204640438785216a464c11880410b060f0c32f8475247618628c9c77f101e022422385e70092198c12a925aa31302242f38e8924320464043877f0f16203c8499193047a3f3433191891c0a012492dc64b24b316241e55189826e46228e4cfcd023248647028e8924ae3bdc80685e100920e940ed808904423e540bc80870f0e1dfc8e4876b0ec61f8410181ff01fa08f47a68149014d47268e4877ea4af458c92ad08d010d49161bf86f30e69076e74492452006076c7e645678ae6159a928c5e124a1494e1c1872ea4a30eb41d183e7111a470c80b524f87ce2232917c56510ae20620edd2190232021c3c483a30112076c806924f1dee48bc4d0901b02aa05242f090171e9a1344410524f83b6403490c81191c0a021c3bf878b249b02248b1901b2497179c331843f0b2e192c924c23d2205076e90c8119010e1e0c403877b0efe203c3c5912d0112340468283b90aa6340c77b866d03b6491e20484170c39340e70283b9009233fc68190930486459c8a380670796464c122823f03a2223c06882b790c20ada922c089247310b401f85752471490e043909703fd076e336924103da076c4d380a3014e015c12882d0a4830a0c13e839502c60e74126923f8146015c168523d8f7a1e0c043523b8df613ea91cc3f3077d48de2f392358cc6187290cc12f243148ce1d180490eda20341db522d8bce197c30e5219a4323bdc919922d233f3f34019804f233d48ce90a8e88a45b48b47e65231888a14ba916d2191dee081c044922d245f462c331825502c609fa916d01b24323bdc702922d2006081c0448d011a0a1784917900d00b6268422090bb02c6054c0a7824d05a2077c3368282a45f02246808d05009248bc40883c9091219b40f1857704fa0a0c0d7824d04a2058c1ce82d100ae02f4073522f87461f9426691a4a45b3a2490a82071f9a0104044842d0b060f0c6808d052457484c2f585e9244f11ec2408694a4333a2490c820b0112081c6808d051f2a489c8c78fcca4531334082518f8066198c0f0915d231e0a0a913c119010244b47028f950112179c1038cff1a063f343319167201a10fc2cb81e30aee191c2e481af0c361b9c3578714a4333a2490c9214a44b1e240405223893a039a910d147243f062c1dc521d806615dc0d85219a03602541038119011209147e6921903c200cc336857704fa0a0c0d8839502fe099290dc66d0aee187290cce05116a02028fac035090647d290bc6b30e2948561058f94a42710b433685750c39484601b80c8a41f00e410f808aa41b07a4036520b8abe05e43058a0d03fd48262a0852ea40f0f7c02a806ea40b0b4406ec0dd01c200b2901c78b013148063d88791013147ee3c69190a39b10bc86851b1839a0a0280cc09f1183421c0ff486f803601ba044d0190bb647ec4378e89025e3f3446091cd011246c452f50c582f207fa460c8c1203221bc744808b239a087c7ca855f0772202c4ce90c50c1547fe2cb83cea3fb13343f051fb90de3a2401b886f1d1204bc04651f987ba41ea84dc297213523064378e89200623048eb50a38886428a8fbc23d013547d61fa83bca3e7015401651f189320f3a8f7c71911fd47b63c6809aa3d7002c0ff51e98bb605e43b68820a3cf176c3f25177a2ee0ee28f2c7e110cd478e26684c71e9a206c80b51538746157c8a951e1898e476e8ed81fea3bf456403651dd848a05e42af81ff141a181a8edc7d31041475e217803b011946c608c91b0a39b21bc7448207118246c601b808a918321bc0978e8890df4064109808310de04dc3bf91b11dee05248e68f4c90df21bc460918b1f99230680c82131182020a2b5c1810ad5230680c85db1181462620a8443202e04f48ec8f4ca1af21cc42e48c18f0e26743bf8ef710de4064109918923ae403446087e10746400c86b860b0906154c40083dd001e0f02460c4c5098e405c2a088c0a3af21bc3bf9189101e0e9402587e1098a131c8eb9016a3b3048c8ce51d7a38e47562a0852aa38f12241e45189888610fc8e3486fa032462443751d383de0a028e8c24503fd473e3bf8084a39b047480c85db2351472e328852d0b1212241e651c9888a11048e3d017201a22b626388aca38b094418251c3898e) (q (ReplayFast.packedGroup 6 0x203c3bd910301320f240338069047e090c06d850505be235299bc049104a208c413912d0f16203c3bd8083220602641e4820b047e090c06d88fca66b480c41153338f2a20b2998c7e110454cbe3be882ca65b0034995c7650f2d25be105896e832705e40c953298086012c8cd8dbaa64f204c413531ba636466a992c4450a554c6e02c931aa647240c30350858c0e42140415321926e020a98fc4cd0fc94c760aa918aa4630554918531ba31609544d3839d03be09e298cd2a7091d4c5e3e487d0a62b006c039531388fa1a52988c5e70c994c3e3ca8820a5eb1adc97a51b5a36a1f8a986c3b9101620343df877d0326000c034530b8906031a856d0ad03251f561b387d4a613073413e53078efa01a22b6c4d709aa15b2982d1e50c0d4c0e26b8424915f157c1da472390e622bc39153018096026297fc813102d4bf624e83d0a5f74bec1db52f9899613241e4806701aa4be297dc47501854be61db83b907920f2c23c854910614bde1ff8074a58f0ed423a92c6a5eb06ac87b52db87e64aba519c48325b527c64f8838114654bce24483d0a5e3176c0ff5293822a4a4c08852ef80aa0eb41f4888ca5af015496b52ed848a424a975c13702014ba63e483b8a5cf0f9c4d952e580b6493e1d6924e86ff1bcc1bf872ea5c70e24140437d86fa0452853c245214e1ab2970c227011d4b3626e84db0ad915fe0ae84d90146029c212801b04a24b3408b456d8ada15fc34a52df8d5a421c84952dd826e027296dc3db07791ebe40987aea5b307142a78182a5af0fac4d952d583b2444a969c789010d44ee0ee913aa2e3028c8b890baa5a3095c12c82d0a2e30e048b852cf81660452966c6f50609452e8a58778a5971e2404152c9877a0efc2b49226a58f02ac00380c9258b0a5c0ca52c38afa14c2960c7ef0cf94afe2688100a57b17840ff52bb888e028a948c42d25214ae6020840d09ba136c2c283c2a56f06ec872d0e5111d4ad621691f4a5671abc36c90f6a56310b4957c48307794ab600e81b2a55719342d18650a553176c1098203212e0212953c7e710714a96843809ca54700f487b52a1826e026294fc47501914a760188072a537017c1685299892611ca94bc099211a020294ac5e7214701f4851529386fa2142948c5832469478e02280669f9b478c04049b3887e26ca0edc53909e9032e017808c811302240ed80cb25163f32947c5970b954a36218822d0072024a945c431044e0242065c0cb251601dc7e6528b87fe032a906c03324194a2609e809c833701f405980c1033600b293fc0c10d72030a933c375073d27d60aa844513e9493622380a5134e27d28cdc4472335478e3ff83b8a3a317ac80dc5e90d29405e06080c30d7243da806c14d0221400e1e5823d1f2b16243254f4d8df613d2744c20b0d5934063e586ad8bc205e48e840cb9d12032c3568d011f99341626e919c9a03076c680900d1342405c0a48f4d023a22e2680cd051a020224336927720360e947ca91e320053e566828d01011219b493b901b074a10b42ba927f24ce3e5290ac55307713bde1d5842d084938162f087e48d5b032c7448ef70d5a3f32681c03d01851ab6681900d1c0a076c0448d011a0a49343c6912d0106081c90a866d0aee078c01e926b0b9617440d886ad08fa1654254801d0d2a0f442f5840924354a1e0e68068a4af1e2c88e4d03a4ae3e540448d03250b10b42ba9283807e0efa92bc089030a49fc92b9002a4ff10b493f51958bce10fc32f9194a503009c0d8527f8b0644a2681cd03200549861e587db8fb6424a065c3e724c1031606580130189405e02d844101123404682866d2336268485d901b02a605540a78149047a09342f09071202e3d344d384d1073a1f8c141876b040e08840ff81791f2949f602d8441134242ec12689a724f70e740ba5279829202a2938c4db0d29498674480891a0234149308ef707e6400c938865f1f9a49de8c58255014a054c0a789a720e20e74140527580921dfc3c1880f0ef6201c939c3cb228e0ee41db85490376163c351885d10aa1592938d00d074a406c8f18fcca4df498c3bf51e383b602248f1877f10060ee41db855308ea49ac7ca9267081a082c043811d1e9a49b60a491d8a4d708840f19269807a06c401380c2a4cf076c044866d0416478c3bf8087023a3d340a480b323b2043c20a841f014e1864932c37b10a1478e0ed91e324c717843f052358bce088491a5261a01a3a241f9900324ae340e702925f0416020c3bf8783225a203c3bd88071a05497e3c6878f225a4976402877b24434884041525781123e542bb9257047a091480d85e70cbe3f3411081e3035e486c30d84090d6a1c54373864ca4af381402480890be6440c3c6878f100a1dec40983b9076e019c8a383c90796152435180d505be159407587a910b1276601f89d8a43b04f404c521984164696041919f8efe1e2c8b1517d80aa45f20edc12f03b6469477b804f233e00c490e806ea33f076c8d28ef71d12486408c8d011a0a403404387870f121dac8cf901b24a3111c05289f5134e07c4889519f874a076c90c85e11042494411e81ff02f2467c7ca525183b6013c85d80a1088a052480b84d11e99490e02783f700dd481e0ec806ca34b469480692071f9948761f481da91531e1c3bf876b0f1622a2903c1db03de0fa403a51c9806a) (ReplayFast.packedGroup 6 0x85404353ef8a3e4fb61c287328d7b1af417180d10f394fae32d8fd4957f16149f54ab395662b1c1878abea7d701041e15337808a4cdc03449bd80b626f29f4d3e701322f529f3cbdb182204f45ea53e5a2ee019a623c0450092311a908c28f052a48429f1c82308a141f6845878b20f94f863ff80868f571eac0805255a4aa4a229efc045009636a206fc0df00594f762ce83d6a7b71b243638650a7b3086c10c8f80a7af3f4410a8f8a812f011404b438f83720e3a04fc04b013d4f5681a813d1e054f4e4a6845091b323641db53d1883e10549e7c6c90d8e191a9e6c04b008a37d29e5c04500d14f2602e83d2a78f00f406050898162030246ed289211223729e2d15900e54f0e3bf8082a78317543f04515826e122428a53bf826e14aa9dec02f00dd4eee85b84f6a773133427c53b7898e1f929dac4a907a14ece02583caa7630e0412e53af885602322bfc15d0afe007c05153ad805e4b829d5c43b08b14ea638f8512a74f004c04653a5873609fa9d1c04b07914e8626c814d0a554e7e0ab8172a73b0bd441087d304014b561db884109ed2c9e38f8b2682b700c41ca839b073a405c8ac80b1240d05660ad815925a94e6e0a480a2a73310c48675397926e114a9cac04522060264034806722cb0db40689164a727208c2275391854203029c7c78701054e362ed8202a7170cf406245d980920f222ebc3a3099a20944118827100a1f943c5877b076e175c2ec809900ce01a423c847710e604e409d82df03721e5a9c4c94d076d4e1e2f98234a5c310c497046238b6a06c230dc61b081e188a9c2c6e70a36434a9c1c4d902254e0601689c303860b42374c6e90dd610929bfc03f25630f6c958537d801e00740da537b84b2054c0535379898e1f8a3b4c3a30ed14dde34f86d2a6eb1b8c479537380b6110485d53718706190413051358d3a03ac89a86d0a6df18f4399536d86ca0e328c2c42723094dae06880eaa6d31dbc287536788a24ccc04d53658bce187a9afc6e70e614d7633584578852115a508c4c714214ca609e84d1261e0262872c783225a201c3e890e5077149de10c8082a483198c223864a976314dc22648d5a64e11420fcc08911aa07e46f890d11c0636949ae8e0901120e8c5d88807104e20343c48803010602042278207041613946f087e10ba6486a5d8d35d1c122ec404452358a7a19642264bb1876e11d41dc85530cda2ebc5d983a3176217849af8207041618746f0841703c649ac92081191b76020484692ec97630edc23b84790772154c3368baf17622eb45d983a31c164ca493b9235245a36ec6f082070ab2020c9af877f0bca1e2c407881921260f2c430823f0b1d11ce239901aa6c7010c051535d84264d729b0c14923394d7e041877f225a1f8441284e1089d4d760448083225a2094228865b1c1907e686881f8a6b7174c37d861ea6b314dc29e92f8a6af09143c69092a6ab1f844338608911700e444552f98cba220442fc85f1066163c33b848e82f705ec0de81fea46705e40bec17d02f61f0a872c0490ef22044033806907960b7c95b50d7a1ae223a5f9c049098e4be21bec37d23391f0e0e982f78f8615920fcc3a303f23f2c73a90e51fa20bdc89688050102020c1dc83b7040e154c274922d1c0a3f4a0fcc1f91d0e2fcc412912d100a020404183b9076e0464109820b0aa611d4808926b1f252fce227853d20292fbe27083b68cf705540b9446b8cce49da0fcc049074607e45f78bf305ee20141dc83b70d4611dc9aa8823104e203c3bd83cb0792019c034854901aa0b7c075879f10b6222444784cb1c090bde024877910222094033806907960f2422780d505be03ac0dd85370f3e1e9486e87c5110a123c0e9846b02f248ca0fcc0490746439417b912d100a020404183b9076e082c351811d09de11dc274844f0fca208c2f181f9101e159400683c910a60a3406c80ae85ef01241d1877910222094033806907960f2422780d505be03ac36085370f3e0bdc86e867b091d4d56227853d1d214396024821301061dfc3c1912d101e1dec41283cb00ce01a422882df0cae43929a9c41f0c390bde024877910222094033806907960f2422880d505be03ac0dd879f0f4a1f140e9820b02f2020c3bf82f70ec611ac05747c390aa1f0a872c1bb0746084c44a90e50ed14d4608c84f8a69b13649a3c12923394cfe997844e91ab434446a5337a4061dda46ad347267e23541f98e84a64b101c85a84f4a627048c681c14d2339235604483f31f9233e467a934d1e924c9405988d5104a4cdc8968ef301064d3c10584b11a063e4246acf4901664c9467a8cfb19f233dc228844f0ca614d49a78ef311aa020c10382130416401c7c885770c46187401e926b0dd217a493f9312a69f05240b6534d99ea33e43ef912d05ee2094228534b8aee49aa17bc0490f0e1dfc3c1876b101e1dec1e483cb228e0bdc03353498d8a172280dc6230c3a1ba480d42f781aa06ec16f80eb0f3e1e9442d91110f8a0bdc0e9820b02f207f4101862d0bc6163a806c4d920194d1e1f98e00a68b078c1108282a6871d9c3c153418aea48b299fc3f320014cf6222815501454c967a48cf519f2012408c80810efe44b440788250792113c244853511aa14dc779900502921364992457f888a15fa99dc15502e14ce611e80a691ab01243bf87830f16)))) (q (q (ReplayFast.packedGroup 6 0xcfc93246498c9e105c32454d18862024aa67c0b3021d46fe1d6805f237d533624d852aa9971ccc4c5837906b553263528774a6db1414077499981a20b6c4cc936c8e17082c1068eb88d330dec12d438d8372074a155c2dd0d320c4c36f838d05561c2aa63c2e5298b1ad487b54c383c206c2a60c6df11e552fe1c18732a97b3bfc09e9022a9770dec32651058d52441289fd0b9211608040fe8405227d4a9695286aca97320ac22954b7a4ee1ffc4575453899a514c46280848e4b1b8c392514b808a452c03454b587c626caa57c78b2205034e06994aea967046c17a8087065e1fce3f98784a9631cc432354af81a20262a56d19f010152ae1058948a95321a4304520b841a1784122920aa94f001404d54a58426021aa51c807102d528647588e70059527e0a48125230e023400d8409014552761f0845ea93700c403748798c7621e4287484f8f2a213aa4cc02f28b1525e10386aca92b01bc2e1806ca927075c2cd90daa92302b40688100a91f016c01650cf8252433aa46c78b2917208c5d8542f886e50baa39c03928e5522621590d0a90f133417a945d000e4ce2a40c41d0ca151ce1148092a8df0124a37545f8882016c4d083d1026e122428844218f2e1a9421041eb83d63f72a28d16b1c29495e02d882b28a221ec2028634a35710f48f848df808a495c411407180aa01c222ac2f5040509e617a85e1235507ae338903704f23a6446f81251eba133422a900703d6199c821904514e314f4382923514df292c27c48df84f23a640f588df28e6483c52e8fa50b6e29bc0c58a5f04ea09ac5338a610cce16fc2d59043208a29d453882450c661d6c7838a7914da4fbca40445583d609e474c88df28e6088c099920f14be29747d2818b0b6e29ba0f5c6530ce209e474c8455026e046481b80370116087c11190cf200e10342288823023e1e2c7ae814903d63c1c8c88e1488ab046401b845528be401a22ac11921a210348ce811f1eb909e633890370ca634cc69784551e0e11444128823104e44b43c5877b04f23854a38940ba20606e4022809900ce03441b6940a84f351cc6988d35006201b4021809b013208f409b916d04f205ac10381190109521620e802ca90740bc821945584aa4dca22ad4550a6a19c481b94730ca611544128823225a207c04080830232081ca40813702ce05240aa82791eba40f412a84d12086144c38f9044a903462c0b5904307360e542a090450e66401c81e87190e3e1c1457d54558ce240dc329945508aa20948968081023205d49a7839b1eba046c80354558ce2515481b5331a662113246fc671206e237ca358ad0a8ab5204a2a903ca903055433d844504e2029aa2ac53b2089237e338903728e6194c33388df1e0e14d422a88230f16410ca2a91631c29515629a845510461e2c412912d290201c40199454a903410c021911ca8ab3e94017946d1d31237e82286672086237c74c9481200e04c4534811d1eba515440d81490166043c38f898b15b5237e29a8671206e194c22a88250cce410c46f90452902401ca30800f267a17849db903ca9030c3438c870515b151fe74c820f200d51f638f8adaa103003c840547b8c6e21f63e9887ca8f310d41f2947580aa0f4aa39d4730ce240daa19c435286551cea3981ef1c2951ce13b8d311a6a51cc783947502d6053ca3bc15320e151d63298119229e04bc74c5473839a194ca38c04528df11449978068a8db082c041546b8a7a4112a34c14b02d507ae0f58d311a6a056c0b58175026e14d4a348f5d099a0bd4081908b107613e43829044a8d3516c059814b0186519e0ec946683d70c346988d35023e3d74059815b0186405c0ba81eb28cf12c403a546588020024201945d05ea1ecca31c76b04055186099945f8446022aa2ec2f5023e0412a2dc0b7028e0442a2cc1330115515e15381aca8ab3d7481e812b1035514e08e81008b0342dc042456f8b0215bc34a5181814642ec09b823d23015146220882b104621ec40f85130a1e04dc24480a907ae08f42c4863aa89f05944d05353881a4d4aa26c0350781512e38485d5138d512614483690fcd511e1a48718a88b195c22954438cd610a422d54418a8a05ca894c427225150fe2ea85df245d50f62bb8431045a48b2801c04b0f16203c801809aa877176c10882f5080e1f8c3d8876b020a001c9c65439886208bc04854378856222a9fdc53f27f54ce684590b9020607f409b9338a86b21a430353bf901e1e2c02593a3013212249df417b82f6068aa19c3e108b150c602483ca90830edc42084f4a85f14fc495542d8aee186aa15c149134150a621383d90779509e27c92251089509694d94238db21302446c3ad07b62232a10c3ad1119507e1cb81df05054eee9dd80848fab1f54101541d87ba44a2157c2d501d503be06d888481d303bc15780e8a537017494d52a3818a02cc35782e92546030aa0dc42f077950661c28116a82f41f43bf5415886a10dc251541382ba045aa08c8a30da5503e022877f0f061e2c3bd809b013201a403380d106da50360dc940b85be442aa04c11b20f9501e01d83c2a80b011499fd33f00cd500e0248066a27300f489c81b4a25f44bc369540180b611041e851ff887e47fa9ffc6d310aa22629fec00f25594fee21b8458a7f300f406393f7804e06ca9fac31115594fce09e9190a7e3) (q (ReplayFast.packedGroup 6 0x339e022828d051600343b688210f1a07dc8814cad842a48f4a7641d99b2e4eac60f95052756307c0ec8d370746339c146828b195a1d8c3bf808102325402656c043009601146ac8bcb03c20fa494e491f807a515a0ecc91f03b232b248fcd972756082c60f41d99b2e4eac60f81d9041e345a0ecc1d92756307c6738d972a062f2c0228131054e0a3414582872a0e020448f9342aa0f0a9c08e8c7b01664f1aa82c20b1959540e0f0820f1a2e0a9c0d7858304263622a80c11d024231ec68b80b329c70a9c9e34d97a756307c6cb912d0105365e41294e31b12365ca7fc65b0a7a114aa71d3ab183e0a2414594e30ba6477e8ef8202a9c7540c67381d929c61dfca8094feaa0719b4673550199ce0a34145842d1a6e0e8c3b1804522d62f2aa7fc7870f7e18742a994ed243632b2a76c28b050e0652957c035255d538e9d58083183d53861d188aa820b041463d54bd87460a34145804508a21db4416540d885e222a4cac03b13294eae0ec938f806e04bc04541d9851a0a241458287040e339c0ec8bcb008a4e3c60f821f044e32b46c4938d0f9a1ef43b3819507460e942a98d3723f235629c7c207051a0a2414580830f0e1dfc3b587630806080a8efc76b271d46161f8918483b3339c9d58c1f17360a14a0681190242047468b8c7b073600c4059816b272249bc0a381d923bd503667393ab183e081c1448287010e1e1c3fa940d1b12089468b832f0e0a365aa06c76b040e0a24145938ca757081c144828b050e4eb410f8d89195a4e349d587cd0f7a06529d5c5530abe34dc2178a22a6c30a2414381210e120cba93ec94d089949be09382fd0296043a935c06f00a2076403a50b1829a13640938110a05308bc04750278062408e027913ca03b16842e54fd5809e01ba706c03507ee427a2fcc5f91c1a45ac7ea500b8036030a7cec82508993d562fa87e09dff08cc8614e918222105405146038c06348474845f98c063a442fc90271a4310c48684d1d87f2510a2fcc5f90112180c748812f297924ae8f388248bf315143018e91085624ac2fc900b0c063a441d1843b087210dc77f902920460114a7185d5024a4ca47aa48ed885242c2301c603203a151468e8603203a17e480583a31a423bfc4768439086e40a481184c7281a38143c648ed8c06407468e8f9d085223b27cecd1d0c0619ac80e4d2188520fe49d54d1da04e348408c85f9201622547ce803d023a3d540598d1d0185405602291609a43180c80e85f920160e8c45585450e320fe456c84ed15a1347623a8d0384262362301c5f92016340c412912d1206201404183b91a3a3484813860321c5348693e90150bf2402c6818825100a0ee42a9912d0106081c0408119076e208c3c583a31a4249ac2a090230fbe53849db8f551dfe174c9b0840d0c4149ae27784f307ce2dea690c5f92016340c4128805076e11d489680810232031435a87150fbe1bac37692cf1ea9347668188270ef617e48058825225a02040418805076e0ee493580451dfe49f480a81190ca6081c6908d1d24de3f52935c5ff204e154c23a811900d2062c7ea926b1f3949f62fc900b1a06209440283b90aa60edc23a912d0106081c0408119104e1dec91091471f3a0734934526fa4fa26840b3814f02a6347e83882829a07340ca764d1ba4de0202681cd0300924054021924e9a07347c68d85f92016340ca7f8f5508a20e8c3ef811d099a1dfc3c188ab21161f843bd86a308ee17d42a5806700d2524416f80eb0f3e1e9444488830bbe1972a7fcd03024653fc77f881b29d953fe05981230aa6346c68f84510ca653ec10385ff204e186ca7ed353252553eea078082a9f311d446c4d039a0653b68db90229a0717e480583b9101a1e247e681190fbe53b47aa840d1a0553de24c83e723fd53d602d92e6942b0ebc50a48d188722342a79c0b325f553c61168620a9df209c22749fb87e627ea2fcd1cd0bf150d6a1a8450a3e30fb483d51a1887a12648f891a10a59537e02d888ca613195c22851b78a6e113a894c3ef225117e61f985f88c9f08f498445f9a472409c748864f011217e480a91b71f3a0864041877f0f161e1c3b582390bb605e4463820303fe0bcc11e93731dfe011404c87e10ec604dc07d84c50156045c7aa51b7a472409c8af9239204e15f48db877f225a1e2c4128bb12046223424c805b23fe537c77f51b78ca64fac32b81e3251e40a22fcc64f01123a4491c90270bf23e7410c8239152117e61d29239204e15f4569871915b217e42fe860308a2453c8db8824a25315f4894464f87da193a8e2c4dd014e4714a6743078c9619241c285ef060d46e624191b8a9db43447488081023a3d54989c4d9262546e621691b8a9d71c6c32354e987da510aa73c5750775539601a83df077942b685683b8a9c752f4a44901ca97b3f54945920f23ae409c7ce900b0bb6157c10687d10746202c4018807133a1f84413860b09c6113aa06c04509fe52f47aa900b281a1de48968805076e11d409180b3018600dc01e94e31d215036022809b013204fc1b68d1b1a3e5032a71d46d1f3953860228099027e026c1b68d1b1a3e209c3bd940d80d2503403354dfa2c640a2a6ec499097552f604a94bd01314c1e983880c8c9f193ca6dc54508bd5366338845ea9af0fc422d54d5809e466aa69c5690d29193e3388fd4867f) (ReplayFast.packedGroup 6 0xa1c10a81c1065e154c37d861a82b32314144828b009e056405190bb0bc208f4102876b0f0e020c107814918d12e6e3368b9a98f70a9c0d74b9b83de2f3a0acc04f014653541428b9b02b231ea9b0c20f296509e608f8278871f086ca2542d985b20e3a964c3f32591227603d889ca68b1c5ca6552a5848a4a929a1c11d28a50aae3a782aaa26b0b8c89a52dd85aa4daa96dc4cd28b94abe005946493ff086c4ff52a980624e42950c66d2689490612a9240a437088490d479b851a1e6a057c28d015d1e6614687988ecb0a343b25029886240a2392c36b0e494a7621f93dca53300fc96d526b85ae4dda91ec36b26e948a6223937aa40f135494c4a33807e28ca8a8d151077143361a294c69a0b00eca0d45ed885e501a2b5c5ed0ad531660ec8c5899ff105c30f4cfd85120a2c637c5e104052ef65de8450979f0e6c1414bc58bc22e925dec94d07712ee63c385e128c5070610a81c101052eb62e98ba585120a2c107820297474b748ce4b97886e150c47644038ed64e320e0c7870f7e53b203bc3a3051a0a2c03b88030ec6012c8458d05080607048bf8c6e838302cc201803100ee20343c48081024204641d1828d0516200c3b1804b00860a140e08cc7172e33f41cd926f240e051c0b541c18382100e03b880d0f12020409083a3051a0a2c4018763008a422c682840303b22e8c5d69313178a131c5d24b9983d201d2453c8670c151fce263851080ef1fcc03b83fb07460a3414590cd0ece1e3c201911d03b11dbe3b78512912718a404d407780ee1fcc1d1828d0516224c6a3804b0ece11fc3c781190242026467f8ccf026e0e6c0b54893918a31c40e0c285033501de3f98b9922fe0ffc03b8cc6833701541f4929d075a00c4059812324fe066c060889321ee49bc0e0849d028e039a0e0c0551126229c0e086cb07a91fce3f98bbd080607641d1828d05162ee25dec8c5080607645de8ba326262f1429b84c7174a2eb409080810f0a42d427c8705179d2e9609180b307460a2ca718ba50bc20914901c20b23b51fce20181d907460a3414587f3177301143b3878f22c51fce3f98bb90096480a593c539164d480e1d1828d05161d9c3c7847f0132046484fc1370a8a05b23f9d09f0fe646b45e347f3918a2e8c05987f3115e2eb45d2812b29c546b61f084352885427e1f08435213e510c5e3513d8a724ea23f9c121043602043f99360a13f100c0ec85d507460a2414592a90426091427491da9a0b047467349b3806244f2201c403136634141fe88c5074646b423f804325ae00c484f8cc6a35b046409092d7050a2e5c6378cfd293600c4059926f27224562682c3a3051a0a2c68250eb8e6219326cbc66529b526ce1d1828d051626cc682c04b0ec61d9c23f877f0f1e020c849828b07460a343b188030eda0edc27481f7104126ce201843907460a3414583f913662ee402287630efe020c2a2935d042635524d9c40307f226cc682843907460a1400d800f008611fc08c8d97253619942cb83f1081e43aa6cbc6650b2e1b648a185ce9a0b1b2c8ff49798246052ca67837302dd100e46284031a0a2e644bc92d718dd2e661d1828d0516012c6cb49799a0a25e45cc90cd8086526a5ccc3a3051a0a2c3b187670efe1e3c5cc80829a0b100c86688c51a0a2e8a866c3a3051a0a2c0228d978ec611fc6bac8031acf208c1db84ef089d34164bc83a3051a0a2c6b387631a0a4f0a6b3c043009601144d98bb89a0b0e8c146828b0ece1e3c5ccc09b013204dc8ec84c503ee205a201c8c512f20e8c146828b18e202cc6ba8119024233fc858926f1ace131c2018bbd008a1d8c3b3877f0f1e205c682808288072e641428031080535d64bc83a308fe010c02589b31a8d231608e87df118a339a6a7c0312936048c935916d28d125e64bc8d970242047408c83a3051a0a2c8d68d4f076e11d4277844f104a00340258d75006243326a7c28d0516200c4038763104e012c8db8d7501660fa467e90b11a9d46b64bc8d970242047408c8c7119fe00c40598d85018211d415388d9041632726cbc11d02320e8c146828b1b2e1d8c3bf87771006208c04183b7077213bc2278c71177a02cc97d8069007a062c64e4d97809601141f38bb892f30e8c4bc847f010201143bf912d177a422c41291b719ce2f149898ba292f325e41d188ab010211d43bf908b19ce35d46c2c031237535d61f48c6e99cf0a34144922892f30e8c025847f851a0a2c9a1808087e325e432343d98066530a0ecc1d91aea0f6469b83a32756307c146828b08fe02043bf87630096356421a804517960f941f894431b1111fe1ec8d37074607646ba828d051611fc3b3878f2542339c63d93ab183e0f6469b83a3051a0a2c0ec8d7508fe1d8c3bf80830ece1e3c3b68119233a13144108d0583ee026a673d3ab183e0f6469b83a3051a0a2c0ec8d7508fe1d8c243c77f0fbd11fe9d58c1f009601146ac8bcb07ca00c45cd8285023204740908c7b1a2e02cc9378403a722456403743f185120a2c95443d987b22f2c0ec8d7507e2109c95743d9807e4eac60f804503b235d4213828d05120a2c673877f0ec6480c20183a5026e3564a1483d908fe121c1df8d85235a31ec0918d049b0b2e6c14294d299cf00fc9d58c1f03b235d42138081010604740908c7b1a2e02cc8588d85098e339c1d28a331ab1))) (q (ReplayFast.packedGroup 6 0x5484034555d8db20b42a90c5d90796500c06a9520a87f1774a1f555b898e24ae4958bb0aab3131c49591b6aaaf0e8c8f341e580660792aaac13107320a84aa9c17509620312aa8c6c50981553e027920caa9b0dd412e554b87725526864860aaa8f17548d75545a9ea3eaaaa1c3a3101e2fcc3f0541b891214d42954135826a0a9ca0d9541804e4f1aa9fc5d50fc920c623c8477106154f61f3945eaa770de439940b588fa02d2a9cc6d90b9154de32b85d52a6b157c1069150a7a74f4c3e855338a6e4ddc226553189121762a97c23d0c9154b608f9486aa57124c34a46f58dea0c22a94c65b1bfd549e32c8ffca4e701244128823104e2014407877b24e502d605a9206aa4b20944118827100a203c3bd8bf323cd548e26391e6aa43221441a888eaa3f06042a8551d88ea4fe2a8dc03928b1546638f8760aa2f17543045513aa2606caa8ac7e509ce1822a89c027019154462a983b4aa1f032401381b4aa1b04a4967489f90c2227aa85d4f51cd126f622089bca0eb41d40d1885b10a54c5e98b9464aa131c6c3285507899a4f02a82d4290899540e405899d0c1954062af9462a9db0a3c14981b2a8b308a4a2c54d5852a0a3c06354d387fe1742a65c23d28c9531e32d8e82a98704ac08a54778aa6081c8a8546985464f1aa32c5db041a4312a31c5d522a151762669457823e50eaa29c37b04b948ee220923a985f11140ae8c2f022d512e2ed88aca8534f04411541b8452247aa03c7011c4506de0eb81b6816f02dc08b50db8b32436a9eec0b30252030a9e1c0b302564f1a5b3c4d916cd4ec64d093b126e54dde9db88249ab3179c6ac536b84a2029c1bb827ea503004c9405363851e0a4c0da534980864a1c8405321823a160495ec4cd023a13e2925c6c70d960554299435d854e04c41cd835ca483016c4d0814f22e148ee36486cb00b60f5a7a9c121023a3d4a619c2210cda15dc0f182ad035e0a3c61947ff810e1ffc1db4bb982360bd45dc8086a383082c1078f9a99ff09440a980a0995b13342638dd6990f14dc29e8e3098d30e6c2fc4c33a48e30cc61fc24d04a20bdc61cc39d03da0a0a619d0bb014e09f402b947681c3095487b92290bce111c331864d01c22f163478730975b4c84228415f80ae057c24d923a974b1b241eb4b9382f24af2462c40919fd1f5e26887e086570a9c89c42b3898e498a158c66d2859092e0ef8b9083fb13342638f6c83830a541488114820b04140ac80771872089461f8121020a01dc61c81c1189619bc2148159044230cc1128c3f040e0a241458287010e32b43c385530ed61fd4101832f0ba6492a0e0c077020a056461c8225187e081c2f982b305620a24145828701061e1c896876b0fea20940fe8cfd0496113c22887d7110e19743a8875d065504160e0843b238204145c941c182b2081c144828701061e1c3b587f5238204146679349197604840e0924124da2eb41978653081a492a082c3a305160a340ac820701061dfc3b1804321161e1c3b582890442466c6438c69118a2e945e28405020931a61d1828b051a020c3bf876300861e1c3b5828918d147061d1828b051a056410380830efe1d8c02187870ed60a24112934918d3052493681fd082a470233cc44502ba028a0acc15900ee19e461c4c2f8036028a0f2c1e500d919e633c8c2f087605645c948c5918a04846344b93874632ec9a4812102924d8c23f467982b230bc21d828517264d2409381490166028c937800f003a016433c839902d54a86059812b007a0a9c064527189ba49c2617c159172630bc2a9828505160a1c9a4926d09ba136c2b79377190107062a98cbb038215dc6404c2f82b2333c9508c2f0ca60564920ccbb26920484989924101014a86617865302b2333c0ac92a12693231463052a1826205640a4926d2626533c206841f098a188437d833d19ae14dc5d88825107a13d423a80c4a48344b466b8d17904a2ec2617c15926a623149368c6082b319b403b815926d601dc0ac88c5185e345c03b828b050e154c2bb93771865345e059812b0cda0a1c9a9861b022a0cf468b8a8b041630ca91fd397010143de2228155014d2f2e00b802b03590566336815897230a7c0d74b678166045a33cc07b05a20bdc02b80b1082600b233ac6b721ed0bde4d3923e855b1b249a4415997220ab415986750cf20a242f982f717220a140708159051a0a2414583a3190e083c0418a8d0f0e1dfc3b58763008649049b9827f217641fc5e5837316ce4f0a920c20f01061e1c3b58289051608f40fe42f7830a15dc0f1861b04fa09444288a8d150a2af417b90e697232e441cd91df826205aa5c8d3a5050a09441cd814f02920a0c83888c51721345e2bb92a103c6186c1a281ae81c3095422385e7279e466c326827d014e03841c29070990f0a241458d17190e178410591de9ab3165c9204bcb9ab201245e553c3993a082c67e4397872e0a0a5b3c289050e102420b861f243621448668b67168a196410785f8a6eb10ec1fe944297371c7c57a41598cda2e6c03b815926d74dac61f415997364dd40ac84170c3e0a2414381ef243609f41418251219a214455553ab915a208a9bdc3b9129b25348db5377841642ba9bac07708122e6c0ac8c3f0cda4dae09080810f0e1fd403b936b18660a2414385770c361bec107832ea6d702043c387f50512) (q (ReplayFast.packedGroup 6 0x553c6fb90e5199e334ca3b433986e60ce442847998f322072a3bc5d52a85517e86680c4a56f130c23e84a2a4eb1b641785273869205ba0c0c3b1030200b28bcc2e30da5133e2ef84cf0fc1221e36a86948f8f01b481387c7110e195c32d95291ffe084c041865b0cae4394a7a8fea809b195c1d18769010623644a4855b0aaa17d43bf87e1101e1194267850110e60f241e3885d009a163a443d02700da515c3e3cdfb28be1f1c7f394f522f11f1ea2f917928be012403f862528ee49cc1dc93e510062034403880f0efa209ca1885d9228e113c06a82df03761f1c87881d28f8f1f043e3885b21ba221c2c7865d0cee14ec24752738c4a4adc939878324ea1dec0c59146a56f200c406880f0efa50c48a3940305be062c95b5273876e189492e844f09de020292ec825104e497493954778c4a012404188d912921dfc3c1880f0ef6201c1dc95532a41517e03f8451175a2094103912d100a02041db83b90aa6517c23a812106563f42a2fd0f11f15516617282d0a8af11449d8c781104945e6a938ffa9fab016c22083d326e607249d847ab85420312371c0331fa9041e371949e8007000c978406d80da561408387ab0dc63cfa3d5c1072b0a01b4a4f8f3e820f5614083958700da1eac0078039267a028c22394568f57561c03691790f5613341d18f8728be3fc23d5d5852b0e01b43d55179ab0a041c22380a300ae0294914806d22f23354a3b82d0820f01b40a48f3f2b0a00dc08354578746515a083c1552b0e561403683a3020e1eaca2bcfed1f0e55547f847ab899a0e8ca2c94570111041eac2806d014a45e43d5812f011608cc66a84cd026e269c1508399018203140ba80ab08ea14d41db88031012422c85a810709ea0bcc37d83588f5745e466a87aaa2f30a54ac547ab899a029409b89a7025e546c1519179018a02240558475023e1eac1db558b851e562609780c0a2f304bc8bc558780da3fbaac2c06d1cf555ce22281550151556e32086430b9146d62ea91b4a98f175411e858923690806421860c80db531c100806caa03195ca80555589a2517e2ea94a2a047176ca514201806e0802391c8030fa1080681182010e460e8caad865b0cae3ffa391d49f204608041d1945f0cae555422685352ae61c8c7a09507099a200c1db84ef2876546c7e7557382aa4cf487b805904ba0dd40b955558746208ca838f4102aa150487d545f9e8a3fdc266815525ca150499e90f71fd2016412e91e707062044a98852ca5d710244d380a2a04708047fd83a30bc2408c7fa95270746517c37192eaaaa714ec7fe545fa93e4bae7a187d72915408e7fd85e102aa4b942a0933d21ee3f9c0078059293e09747a18383099a14b440b848910261762748d2eb13411b8e0078013029204947484201888e517c371800f00724cf405190bb026e08f481195530c4a0802aa9d3171f11408eab587239f12157c10685db22a11b8ea2f87232ad61b8c00d8537098e0e8c2ed90230fc211d4401883b077217f427c8119018551de09795828e471c8caaa949f1e8213341d191e7104a113429e8ff88e47527c1d181550a821c8c32d816d1e8e046409984cd28764faa391c1550a8255f4223949f0dc643dc11e805b003a0e8c2ed94770e4605b40998233011e103429584892aa6204441285d9089a14f47f555538f96479ca3284cd1e5151de1d18c63099a479c412844d0a7a33ba391c54102aa0294914844705ee05cc85f957b036651dc0d646e3814a48a42238625267a028c85d8137029e08f4aa982012ad50dae09781748403196c26385370746176c81191e726f21f8423c847710921dac401851307721afc2aa85ff23b60804145836b0dc61c8aaa9ccdd19b20bdc2ed812f0116081caa995558cb63fe2aa9ccd919ba45442a9855f1f1245ec15181b727ed517e01b80a52452111c1d1949f19ca33847a182f7099a554c7fa85372ae6200c403908b101e207c3f088270ba61134329812f0116560c10381370a261c6c323858928623f9ca2f95552a5a3f42ac1c0a300360304172816aaae702942238ce12452339417b83b708ea04bc062808b05460a841195553814a111c670922919ca0bdc7a181550a8205cc1cc8ffd0e323f4486a9572aa6b0bd453255058cae5412811c3a30bb6479c3f09325104a200c22685fd07693e768f38f9c80db531c0369553204637f432b85d52b0600e4a9a8ddeab07195c1d1949f1b9a541c411844d176214d46fc812f02aa05b2811d023298d554e8118dfa80db01b401b9023293e373426683a30bb6554c6fc853726ee54a4226555382aa15040b68119026650ec6f8406d9bf63394670804f005e49347ea806d05d60b9caa955818566208aabfd3ab176155f636586c70a5955ee0529229088e0a3c17282f6aaf314f45bc5577904a46daaa9c12f2aa555d62588174aae714f438282f516dd408e0179022aadf44ec03a556d8fca21d2a63ce7f2ada531c1d1955b1cfa55bc74084510746208ca839571a6263942ab7c62508a220944118827100a203c3bd94f5076e0ee4ab08e78aadb39fc5f48bed1b4655b432b92511d0155b64fa8e7d2ad7131c1d1892aa947528c3e846d785a206dc36b85c8a6a31c249a8556982620a9c06255678e12047c27c50e9a1d203aaab2d2e51d6520e641c95638f5203aaab0c0492a41557e29e8eb8aa43) (ReplayFast.packedGroup 6 0x25a026c04d175915fe1d18e370bb6020c872877f20b64b944d0906d02921f5c7bf44eba96615fc10984eb03c6274c04b90f7050217e43e48149014e105493647c9874654a4830917b1ee513ae10985d505020e8ca31855f09d61f422bfd4b30f92084c0f18097047a0a042f9807f07660e8cada958b2a2e17e42bf952920c257461598121239d15fe03d8445086615faadac1e30baa194c8a885532b620a041c785f8aa2f17e4a9495b48f9352cc11e82130f920a04a31d5291f751f263e887c91725317e0918c5ea8770f841e9517b89a2046ca1d4d4d8e06545a140d4b30501206e6a68d4908d5092e10e824a8cf743dc128854102aa55f499e8059088a19ea140c0971036078c10994630e02574429c84c72642210423a95c12baa09548c5919b014a199c91482810292053c0b1801b18ee45eaaead5a71ee145ee639917aaba3025c40d81e32ba2518cae995d520bd574e32d9456a8c7084ca3155d182aa150487b95d104d205caae8d33d02aa150422290f7001e007402c957d04a206b4147867b85ee0e7433d481b8e02084c40d958d8abe563240dc0970426206cae895c12ba55746ae08fb8860f19c421d8306973719545cd54638e020e8c2ea86552a2e271c433886b0fc2201c27483b6a193432430250a18abe552a40dc70107461754a3186552a2e157c4e38867133a046408e91af1056574491a881b1e61274e1cd89d2860f09548c58bc5081e428422e8167060e16cc1404bc584aa43dc91493cf178a1932aeac25521ee35b46b4846a978b2f1423555d39946327c23555d1975a3ed2ae7c53b089957360a69174ab931c04a8b457b8b2e4b9c21f91ff251e173c24a857b0db228b4ae455cb8736087413d55c987e24a6aae3d24904f557161c78088ab8722d40415593a2d637b2ac8c01d002a01ba1eac05507a955060ab852aaa4f006c1e844a1a53612841eb551d8a8a05d2a65d16d234518162ea86550c091836381860ca8531b1c32453e1898e13d27aad4292611356e41188270f161dec9ca4cb7854e356a659c33d02292a1e01380150191244e3bc878d272923f632d8e36832714d42274097842652cc5438193012e45ac04188951bde32dc659940e812f2a1c0c995c1012e23f48b594ca812f064cae08a870c4a199c8b58f5501120e6c098816b026e025c0e689132a4d025e140823d27c2020c8468096a7c35704a934f55a2d65704381830d0be61c647aa808321ca225456c83e71f553d566f393e10fa12a1ea598a869afb131c7034c5f816645ea543c1e3030a064c62f86530cce2eb48b58d7d150e0874ac94d5baa82247a543c5f30e322a1a62fc1e3030a064c2f9958b22d6317c38c8a872b2235f2543c1e3030a570404487031eaa020cad98d8115b22a1c32a83e721ca356a7aace290caa0e3a62fc1e32b1617cc1d187192a3a17e47aa81210e1229dc62f81231ee554760f1958b0be61c64312916b2b82022438195c52b8e020ca8e95c2ab8f00f4a7c91baab8b0f9c56c55c39baa43947b155b5a27e3dcaa8ec11b18bd540e2a1845e8327064ca59c67106bb0fe4a6d419384260d7403f94b31e3a3b642af87d128c6202c78d87bf0ed6199c0c954b386ba5704ada52e38abe540c3e8435d84260d7262fc0870f0e1fd489f82f5047a4b8c196435d83c6317c3298bad0bb60d7262fc1e32b16317c78e80890e064f8401e83b72a3a11d414b91bb29663b1a947c3e7251d317e62f95c18cb62eb262fc1e322d6372462d8c5f0ed254a446c80830aa64394793847527f23c54973915d05464a6aadfc65b0c1956f61c08160ab7708e461c55178caa545aadcd3131df1532e6f38e29193b157ca3148fd8106225464e8ca111fa3ee20c9ced90326532aa31c65528c5532e76c85f329960a04adbc27d073608e2adacee10abe1da2ad9c0832262478a6c0c0830f0e26748714d7d9c5635f46c0906711fa020aad8c21d18f50d7678e95b11016267430486fb0e060d72ad8c03d076e547423a82a72376022476387030236271aad7c4752375562e1cd958aab5b078403a48fd808a1dfc3c1878b0ef6026404d88fd00cd56ae94d9420ab5346a43bf435d811208741ae4003848a000aad3c03d237513ae4058803101a26743f087890c1613ac04355a5a8b641c2ad1c5d50cae1822ad0c5d50cae181aacfc5fb0771567612288a99152020aacdd271022d000e04187870efe1dac3c58002ab33195cacbc4752b2b4e2422840038006026aac9c03d123e04c41538a1c87d704648b2407187d601c284ac4cd212956461d18f5581061da446c8949175a1dfc2708f54ab1f047496953e182424f82ac6c5db2a95562e10e8282871f04841c755878a6e25220c9c1cd0325561609882a72a8155562bd86b5035d459609b816e9ab7011489688250f061dec3bf878b2aaa4c2404c910318b2356c8b25555808a1e0c3bd877f0f16351c6a5904d0132440c47ec0d106da091c47e55538abe182a89fc2f5023644fc8e755478d7e1b0431a53c3854e4f0aa8ec3b9076e154ca8e55298cae2eb2a93c8951bcd548600d92faa8ef1f5c8e747c785ea44fa0f2c04f03ca4932036c7c71fde01b410987c728ee3fbc03683a301061dfca7a92e51fe2551c7f654778f8e3fbc03682130f8e3fbc0369477293f22547c3547780da020c3c188070ef61f1c7f78fe30efe))))) (q (q (q (ReplayFast.packedGroup 6 0x20948db877f101e422c46c810509a62c2c5878afd2bc2113c584875d0ab2138478a8c5d1d9e176417c94911061134e46c84ef1291011e0418783100e0ee42a98785216a236423a866d07ce0e2c0238f1709a602240908b059e3a1ff63828a1089a7089409893530c362c34062811d067a4b3c763404791b211d41f3838b010644b44128047236e370a023c8d908ea0f9c1c58083225a2094082804709a646dc0908c51238e3b240918a6889a746dc77c438b8a825372023c0830f06201c1dc8553225a209446c84750efe19b41d1830d044a04c41cd832b0c362c1458680c5169a134c19e82db16920d841c587fd0f4603ac02380cf1222061c3b1532b88a250c4ab086272a85471e08e88d908ee020c3c1880707721a8c3bd877f21161e1c3b5913f25b60bd40038001015a46cc101806712220db42f2854b05be06e484e515baa2e192a03bd16b00ed056ea65815a9b27154c8ad4d7381061e0c40383b9225a20943bf880f0f1623645d68d67089d35be3c5880f1acd1b462f0959c82fb471c25d407780ee056436894b302fa01346b7417d809a56cc46c83a301061dfc02281850f061dec9e5880707720b7c351817d0ec6033c6b987a501d535ce04187830ef64f2cad982df0f8a074c0dc88b480ef52cc3688159009a01dc6b7ce2712920d9e29e8e3480ef01341d195b3010601143bf878311b21e2c845877b100e4f2c1dc82df00ee11fc88181b91ade3edc6b9818708ee1d8c06780eb0f3e4444057836706da46ca6b7d12d104a113ca07853d1b2501de0418783100e0ee4ad9877b27960b7c46c912d104a1dfc3c58045009a0e8c08c9103037201dc1cd885d1f6e35cc6b78187023a11dc1218763019e4caa42ec44f10ba026203bc12100ee344ca0746d182b252cc36853a9847a4312368c04d1e324ea4043912d104a1b443c188070ef61dfc4078dc51e320edc1dc85532bba46dc0e694af1e464a3cab08f10a95f48d479253a9a966013478c8083225a2094026811d236e3b2c9898f1ea6971c1427e4159841e056293ec0b324d3048c0604159a9660562912c39b2a3911ce9a98472a133082c7d74159a2d605626b3d4631069244e3c6878b100a359a327c57721024832301c5772b610e4693e83b882b30e440ac81e30112081c30189130aee19b415895e521024d4c37d864f2132046409180811b9e1dfc3c284cd20fa42d427c8e070a6a4efc9278e02a133081c0449269100e209c645c44f174714f42fc464f83c6081c489866d17460464040877f0f061e2c3bd864e9747081c0449269101a48941d18803100e1e2c41391031746113a489c20703c606140268d131c12343c489912d100a020408c92688c0701346dd8efb19160464040912d104a113c29e86029917013477d909908ea4d2a0acc391011245949d48159041637820acc20702b20114a5783b927ca200c406878b0efa440c04c93cb03720db406882df01d61e7c888820b191552be1038159295e0464040914b225a062c6458912a95f19b4103855326a6056410580451916244c896880501021f7c1db8f2b09de52bc8ce53a9809a082c7cc516584163b4a84cc3a3076e22ac403811d104e3b048db95b887230e441038ca1854e078c52ec03d035a009c09893c690bb14d48b2439187222172327d3cb0c9e440a44dc0452796114404d81cd213121761dc8805040e3f34098839b10ba226c0ac8a5d0416379c650891294bb201c41388030746113c52e8ba389ca07dc3f04a5d900e209c227853510061e2c8b2809c9137201402693a890bb3f341dc8807104e082c269ced909a64c4c8db8eda8da3194c2284391840e21745d195e30cda571c0c5856102620e6c5348a7314ba299c2e28a7505ba1d64368889b0721571e1cd95c6abc70134040912d2753082caf34ba390ba154c10393a90cda4d4c1058ba2a95f113c09b9334974704641cd828304fe073411e94af1bde379c29e844f023a208c6e5878b174552be11e8c37808a01a4a57877690bb2174af14c358a7a1e1485a92bc90bb154c103885d0cda4d4c1058119186e30d4269839b0166516c141926f20e1579e6558ca7122637aa9d4c04d07464ea2af2c66d248d2176026885cab8f020489688252b8e37bcaef8de6ab8f02043bf878b22960734ae355e3810244b4412820b2bc33b6477095df8a7a113aaeecdc51e32451c03491b71e22010c9278f1ea753082c6558ca71bd63edc08e89131e6a4c4c7de91b7276e208c0fb94ae90c702d434a485d84163b72269c11d1d791196268813d275105ee02583a301062364ace88a90f0e1dfc121876b0f16203c3f0809927664e8c23280db02f6142c42e84d310c554be2c4952e906b4ecc9d19301212606f40d1883526d9576e1bc864c89a721cc3dc84d3028549a61dc83b70aa611d49345517849e545aaecc3fb08b5575e09b810eabab04ac8ce55b78d921b142e755b5851e0a4c0d6551784a60b42a31d0930c5a4ecaa2cd07104f9474e338917b88764402872c3e3086a116a6b0c3f92a052f160638b9d851e5162195c21d06551f26407877e8aff084ca9444eb80b2436a183c65b1b9101368b5804c850356dc8e94097824e05aa026c09709d60c1c04b84eb088e199c109825521ee4dcc9148281178a17bc39886490d9211ac1428d611afe361c5ce804c89d713ac10982810afe) (q (ReplayFast.packedGroup 6 0x597621685750c31596e17a8c6aacb3421ca32565785220a3c556caad156e0c5c565564d80f25932b2ac079075600ec4e1565389063412b28c65b18b5593e10f95e0ac9b00bc5b95623843e00e4b11564b841e1b42b24c2212bc1591e2d284bea1ff0a4c14790feac8b1dfc3c1912d0f161dec412889aabc30784af05643a25a20143be9220ac8311d4a7356018cb630a2985c20b041e32228f9c28f052a4c2a617c255088e179c331864a96e70a4c14a83ad23e52dbe41391b696db13646174b6b809e58025b4cabb15620c3c5624a6385220a3c5328a63061e299a5b2c291051e2da45b28b6f061e2daa5b2c291051e0c4c1918b6496d30a441478b6916da0c5c5b94bb9841e021c5dc877f000e422c96d55d1841e5742b1fc22503c615dc1588351035d58f600293c0a9870834af842ff81660bfca614d4d84363532b1dc213138158e69d89444908f211c41d5637841a181ab1ac55303f241eab19d5a3133a20ac228450180920e944888083175a1dfc3c1912d101e1dec41294310bb2019c227862701aa0b7c3f080eb08d214043cf90dd091d58c6a83882290d321a46a6562f8aa62872b16c603041e38028dcc5d5237158ae10c9528a86b15f450e51b98cae50d250ec03f09060fcc1e045838b0646e248fc2a7007a451c0e68a1d123d58a601b9460ac4f204441294310c5a1142301c1e30c05583e10485e12c1d589627395a2ac47078cada521590064852b10c52f094a14caae3d5c70f05587e32a961d8e02438aa92d5252611586e4138450ac3315f41f985d0ac2f01244128823104e2014407877b077250c403485530b1207342e4522ba456539ab0ad23510d25722b09c3f30b9558463168b9288f710b42ba866d29ce11ec58754e7885a0fcca73560b8412582ab07c4cd05ea20843e995f081b30364418560d8166530ab05c2f52be158263808604ac0f0b840e95605842235323b7c71f0edd490e01a9242aa4f082ca935603904a44b4a365601875600d44e155ff882a045aafec2b30efd57ee08d93f0abf30fd4a4d47b390f61eca901c5e102f2480aa3dc5e128f62e4aafbc20d0426399aafac95b031a25d2af9c23d172557c60bc8c6eabdf086c10c8f90abdb083c1058f90872f08941cb55eb90d25682af4c65b1d75579e32c86571d71578e2a9924697bb2f745ed82d0abc300ccada55dd84122fc2974d2e91725571e40383b4a3c305e42f091e0922f362c6c782d0812f052404b46858d0a245aadcc6cb097956ce1058ca8aa87045c08881270609549e04390971725543e3888356a133084c84c510f8d12443aa6ed3970105474609882a706a9040e153803d23a103fe07f8103000e101410154cb824204747a85381869a031a990c1312a3932ce0d7928119654b3e0ef81d505a147461dc83b70aa611d4a8751c7826248928b2c18d151542b69c081c705a1406e2a288ec9d9f083c8b244738c3a47441f384952a4e11ca0bdc2bd02f53b26903869498bb113c5e0c8251046209c89688050ef6488492e83b9076e550c1f2c6a308ee50fa1ecc20f01110ad6112861c82b301541f2949a80ef047483e4047808e01dc0ac83d8808f01dc585804682f70aec132404780ee011c0ac82b511b2317423c8475178219b408280830efe1e0c3c5880f100e0ee42a98ec91c364ecc9d193010a92036c09b8e2b1d9e186c112808902f62c242f288309d9f11d42448e2b178219b408286fb1d9e02245848e251062150436d888309793b3e112813107364d4c0b791d90a6a4c846ea4ec987ce22947128e2b161202241128a9098bb19b408295b301061dfc3c1878b101e1dec40393cb0772154c7648c5d01a53b260e6928f1d92034e16f80d29d93458c6bc40d381a603ac3cf8ec1808a440c04c81b906da444262ec6c12766352a441c6a90e290ad603b8047020a056402680831ae644b44a488d9104a11d415a888298a302cc627c1230229220e6438883114b0f9c1c54883abbe388a314c8a502210ad646c80830f061dec3bf878b12922eb41d195b3279653ec88182df056a03ac3d288830a7a138432e86290fc1011e03b815907b2011a624c5532159310e0f7866d044a2f3a1ecc08311b21e0c23a88070772154c62181ef0cda00c41ff910d0ba2006c00e80c7256608841ec4c4391b211d40418783100e0ee42a981ef0cda089430d8031221a006c0638351018511560bc8454969305e45dc4b0f844a186c387901a808f01dc5858046961b0fe421b853f26b92c2e336835c961304842c087fc85f304c41cd8174808f056446c80830f06201c1dc86a30ef61dfc407908b00ee04141d1804705f237046278f0d0092451c23b806705be2c2478b88ad0bb250c42a580d5037603ac3cf885b1112133c0d14b0985be13fc9898ec7099a0474a4880eb0f3e437444285d885f3011c17c8949065714f46e442f9810644b441291b70f06201c1dc877b0efe203c46c866d020a0be41958f0f18a24caa57ec6272ac10cae041912d104a4c4caef8ecf020a2364041877f0f061dec40383b9225a20948db84d30656203c3c483a3099a2bf422894312ac2189c4104afd820a31248e3432b901e422c77a8c431d82500ca188bf30bb2550cab094910a92177c41842f981061e0c40383b90aa6236423a822502620e6c19593530c36031419e92cf01061e0c40383b9225a) (ReplayFast.packedGroup 6 0x170433285ad228a130c131947908de27d48c1814f094551061ba83812881521e1f69486a1e70fb48795487890644caa24c39902e90bfe26e82fea45f152c9174f4d88ea3d32a08c84f0a1d4ed66b383b8890f0e8c2668486a6171e3440888252615121e3f08486a617518c22852ad957a2082934c05928a6029a0aec15d0a5d498e46387e088bb198422e51bd810a1e1c3c2899d216a46f4305524181a25124a08429d85aa0a7286bc6c10a92435a8b2cfc9042a3e0a860c03d054e06d2843c5e90aa10bbe177929a9b2312d49da4d878cb617e2648c701138131f685d83810145147601992ad00e5145e28e8517084930d609780ca97a311049204b658876117255ec7b50fa6430246ac8d528610a0614080c9009a2af422888250f02032255ec0c90cb632d442e8d40955303242f9868f0d0e0a44147839b043a543a42ec04103c643fa140c0c91552194c32d8abd0192086404187870ed6061403f85f328ca08f41408bd110ba0e6c11c964490bb032410c80830f0e1dac89688250efe1e2ca32823d0be601fc0c2828117a201143c1877b2796073442e827b026208e2140c1ef05012af606496511553032410c8bac9547016c22083d286ab00c41aa48ab85220a540a48123021d0d56147829524d10c9e8438b9281930c9c06491f306aa2fe41abccc306ae0a44945822702660494546965b19ed0d5e661928b219604cc648820919ed0d5619380c923e60a4414788ab040e083c6618cf707360d541ab8119024e1bec6a08081186a31aa455d1f3064e22aa54fc28f052a0302541c031018122ae041912d104a113c284c53d1a810c9e06488ab064e011c06488ab0a120a4c1478a83044252c2541c8ab01920c9c482930b01062a0c8968825236e2a7c684931d1a312a7e041912d104a1dfc09095df1b0e422c5428445263a521c63e4a838746020c46c89490efe1384931490582620d52284c0c911561424193855302323f32284c0c911560d542a98577019222ac19383b9101a1e24985808286ab0a441478354864f0a44147850915060c9c1aac39b044a0d52193c5531b222414a9a8be117b62a0c0bc855305222fc4aee82f5215e2a345328615064e2b02541cd910aa62414a9a8be117b604c41488bf12bba0bd4546861515821c146144905920a04949454905950a4dec6084509858a0b0c15c82c7120a089c33685090bce2a0c5ee8aa3150b136454f4a838a1236441138be1044a2fc43368291051e0bd45558abd031a2a14133827315052a8e148828f052a048c0e0810f018210340a480310c322f545cf86fb008a2d9254fc291052a59b2284cd91044e2f840bc822517e2081c1d18c21153e45ac5cf8509047a2e4c3b5882b246a30a2284cc210bc20e8c34782c30d260b1c9b990f71802128c39a8c110a12131c70296268a13476c551850915512a7e16182b9058e0b1461085e102f20a4414a8bd504ca09149528a9f23b604dc17a84c5022e2f72541c5e717e21a3c3438a830e2a18625b2cbd505220a546088537236e131c4128823107a1e2c27c809927d20464aeb4a838bce1a3c16184090c2e1934398854118322d92482cd91120a54d45f0866d051e2a0c141839b2bb92a0e541916515252416a9a8905039a0a4414a8c210bce198c0709353248e2f540f78b9f008a4f2c99b8777026e1e2c8018117180253dc9f44905920a54d40f78b9eaa6b04bc9454905839a1a3c343866d0c36241494581330e2924166c88be1120a19646144905a8de51c46008bd500b6241454b4d91851e32a611081e30aee06ba455c0c9115632a46c895350aee4842a9acba92a6a432c5f455358aee073416282c32a6a24440218049008a332461d92e70882097485d553585260a3c10394b1807a06d26c8cd911751173e1f385ce9b23523c6c88be91992599ca9a88d90a021dfc3c1912d101e1dec4038825077246dcab04d918ca61a3c1618cef0cb233a42f3843f0b2e53dca5845cf8b2e173a654c8ab019236442bb8d91007a48440e68ba928de3324a388ca89b23523c6c88be8aa6b599c041548f851e0a5401b9588a4230a4c147803d03653646b338bac9b0704cca1c4ca9987631e603d8293052a0eb4a4748ab8062032469094d508ea0a5414780c1024604641d188ab17b6133496a8c198a7a30a248bd16b00d903269088c1923e634c4670804701920464040912d104a1144227891702aa14dc6c14917a42230648f98d3119c2011c16282c305720b1c8c589170cb23642064d211183247cc6988291052a011c064966518f103269088c190522032465495b31a22046ca9a55b385220a3c1cd821d06a903268f98d3124223064023828f052a0614ad9808311b244b423a88250192364400792352336362ab39c291051e088cb395211a422201c4139675089d48468f98d31076e11d40979210acfb0a4414a8125021d47ce01f91f295772aec558831715d159ee09280caacf31dfca36566985220a54b34567795722abc1878ac29f2b2eb41e586531f2959d629e8d90ace70e6c1aa56718cda59be11293a4acdb053408b566b885a4d02b34c127021d241634782c305220a3c10395dd17d2466c1cd8c21267a0d541ab85e118221cd408c81270df62f6c6148a110e3e20ec48287d6accf082c64156658292043ab31c1cd2cc315d4b09565f90c21f725b5c07b16d5))) (q (ReplayFast.packedGroup 6 0x21fc2178443260557aeaf59444ad37012499f5699a77e5a5e20f9002ad2b083435654338a8a50ca22ecffd08521172b49c66b06b935be6b7877ead231034981568f893614cab3fd0930f1a44b4b39d277286a3e3a981c3ab26064b2243fc40f10fd591e221803507fe193432587270b12164c1e692270912591c1e055d9a5de3faaa62d1e71ff9505e3ef811d282d494e295852d09ae494a873c1b921cd0b9e17394c4ab030a3c17382d0a1e3068495950eda1e243b2a90d3d71ce9538e21595d888bb10e422e517383aa45ca275c1d709d5507e1d287d6a1b7075c86d4bd1843a507a1b0d23b17a1066e1aa819a85570d841554e05874a3812925c1332ce50df6059837ca1ff010487f429d8d4e0a728fec03129a9472e1fe86e2a2c3111492542b184420ac26b8c0c91ae1409622191caa02304c4a714fd18dde10923b2c76501120fe47e8876501121514a6c5007824a4eba7ccc39502e53d463ef8e8da25a55da68ac3db09060e2a3b2c765200e34548e68e8c9a2b34540408c8ba25a20946454d158eca401ca658d11807e120c8dd47659fa21d9474680471a2a34447a8846b20493d467e887651d1a011c6888e091df719ec2394e098746343eac091b68ecb343c3b28d13904659123b2cd0f0bc21d947a883a323f9343e8128ba31a1d20d63c5880f1069343e8088e091fa234546888d0f08d63bec930813721f5343e8088e091fa21d947a8854108e646dc4128823100a1e2c01b812f27e654848cd8efa8ecb03c48088e091fa20e8c6898d0f020e049477d920f008a3e648b08535089e4984a0288251046209c06888050f161dec1db83b9013601a41b681cf03a2061c3cb876708ce1d928b0d0111c12041c77d8045024a4584b3ac805266b0edc23a932f806e46ea808d32f20223a32997c44b122e011c7e85011986a10346458823265e1e2c7a89011026e4d1a997c12f0896245c77d88230f16404409b813d02da150423950118896245c77d930122fe4042930c045266a113a8f1c50508e546f63268647047a16249305021881a14aa80fc07510de405c0d080c0a01f111c052922905ed40161d293c09f9f196cb0e4f978e560e541c34f95847a42f43264f4fa6263d22239c47322d63f3a77cc53d0e0204748de4e8b8cb217e25ccc3ff1731381e01d92b09a171edc0a14d07848a4d9a489c451265e478a43fc5ef259111ce70384731f9e341c802842f1d1621fc77c8913203e59d40448d0b2042175432b82132cfd342e6839005085e3a2c43f8ef91226407c02296750112103c204968f01061dfc3c5809b047a342c4f0900e9a173e540414d0790fe3be4489901f2cea02247e78d871a0d3426097920e9a0f34247459675011201146838d0b08a24d9c41285d7100a3d3c3e88f972d1304a49074d09809a3f3a489c0452cea02242068d071a1610c42168e8b200a503c04087df02323d3c8ce81371226026243fc87f204234242188e8b1f9e5a4c10380e09a1321fc810840f081259d4044901f1a123a2c8fb90051f9e466c12a968f0086016c041900f1f2b1dfc4078f949a1321fc8109675085e4014684806c9a1b466c02b82550cce4daca2c4d099a1a3424235487facea022443f901f2d12081cb488e8b085e40140369501043e3e5ab48d6752a520222b44d6912d123a2ab48c87f203e59d4217900500da0e8cb3a80890cae54dc2288f971046483ca8381291e9d5a26b3a808910fe407c32b85d522be084c3bf912d1382231c9e0921f904a138ca2251f7809a01b243fc40d086210b4745900524da3d3c2f0848688e7381c7e7968910fe34246868207245640143368473204248b49b285530772200c406878b101e1df490f900f009250c40348589039a30bc13e91f71df1487e2f3866d232a10fc2cb825326be191a239cd091a1a081c91590050cda487cb488825104e20143bd83b7077211d42a995e508e630cc7cb4473840e154c30d8d0d1a12062c0c780690092403c1f384730d6a2abab48d6750112591691a85f8a43f3be402380451d16222c7cb8ec10f1e4472760c77b100e487c9e5487fad12381cb488e8b2cea0224041912d104a1e0c3bd877f0f161e1c3b585f31f9e341c68596951df201145d6964501324f2c8f1844f0442034416f8ec11f2e21fc744853d0cb95a56b3a8089010644b4412877f101e1e1c3b5969320421144b4a8b930bc23e5c0ff82210aee078c0bb9168ad2b08f431693732862403ab49d6750112020c3bf880f0bce466c12a84470086016c7ca900ead233f3cb449675044e2a441f381f8ad1359d4044901f1b0e5a22b47c2072186084c7455689a03e3f3cb44929920095a3609291d6a9732674a5c568b8a7a2b92b44d67501120134745888b27a63e5ab43c801001e4ac2b42c3f104b55a0e2529400ad03105c30c567f93821c042fc56759f9e59d4a448e8aa1e710ec21590f2aceb521c802804d1616407aa43c03f290d59b621390f2accb15141f694d8acb70fbc468565187c62342523d2a3148d567e1d18825225a20143f28bc12b3e020ab13c7012bbb1c242fc486f802621ba1acc71106b10d6e1bd835aabaf2a5c54d85fd1525571e09093f0a7b33cec7ed813d1dc9494e3209252a2471ac48918586a7af4f649eb558986ea0e040b954b1ab8e021aa20c2191f05460e1fd80750a8a117c13781bf2882) (q (ReplayFast.packedGroup 6 0x133e2678df08c4f189ca1844cf8112133c5d188398092113c99f88251046209c402880f0ef60edc2ec806908ee035416f8839091d133e02483a5197e32ec8db8537104a208c413933f100a203c3bd83b7077250c42ec806908f211dc2a4848d03760b7c075879f10b62224267858e9fd70fc49af4fe1809646f27c7c803100e1e2c40788271e8f4c049d18505089d3bee3c5877b01a601a277bc1a105cd1bbe377872c9de33b8c9e18ebe9d1b11d408c94e09bff52e43044d0d87460aca5d9c65b08b92ebe145828d0ed9042603d84472165001e5d781090eca4b8401d8e010746003c8cd8e0b0bc2001c99e8d7c82130424a1b90f31bc23804106855f1766380c02d9373233608f49748e0a8213176c6ff8e03074a2ecc0038e01281a37840848d0d047a43dc6be41098f9a42e44038867021137fe04485db26e608f47468e010746001c98b8dfe9d1b016c8cd8e0b0cae4dcc11e90c3281a081c6f0947b0b120f745514bb3a912176c1d28089000e2ecc6f0820d0abe361c8a84dff9bc22ece90784cd0252373a5d7c42b23a5001e3f0880310ce1f944128baf0112001ca9a876502123784445821f08122ecc5d88efa821354d43b28089041a1f44700842f03f241ec2a98d870c0d001e20387b10fc61dac03d83ad00b626849b9823d000e34246f0820d2a6a1d92003c137218a07fc6f0800702ee483c01c802d023204240808dce9a1b430ca068207218a37825d9cbb3175e195c6868e0a99e719ac8724cf18bb605e43058a0d0405295e21d8a5720fd33b685a87ce936710aca174871957a21c222ec45d1fe652244d9445d88ba3f848e689b288bb26cc22e92211de1117622e8ff9262633b47a3811f099a17e44d9812f28723ff41d1951b20463e3a676cced1bfe11747fc95d908ba3fe49898f47099a26cc09794c50f1a20949808cef889e04dc29a90fa99db11747fc93131e8e13346788ced19de33cc57e8feb1d1a3ff497f86571ffe110c77b52ff808a11442ebc5d726cd3bde1d186531dee1f842e990029def0e8c3bb8803076e0ee4ab085f525fd3a366798cef08ba3fe44d9812f15fa3fac9898f47074600dc94694d128723e3c10385f92c1e0bd47ff84430bce197c80187770fe2200c41193cb076e0ee4227818d09da0cba57ec499087a150405a83e7249e22948d584c1090a165436c86952536135caa049b388ba3fe46788ced1d063a344d98feb25de37fc04096471366541c7f549b39d063a3422e8ff91dee3fcc4d98fe126263d1c8a68ef113ea37fc040914f29c23f34243877f0f06203c3bd8afd286145363ef8d6fa9c23f348a7912d1ade4532b23d40f1de1541e22e92e51ff1531e9809333089d4536412844e9def11747fc89b31fc23a0c7468ef71fd60f841c5847529c13bde22e8ff91dee1dfc9898f47099a45347fe90051ffe4976332835ca29b11745868ff89def3a0c0408e8d88ba3fe408e93131e8d26ce4d98feb1d063a347788ef71bfe4ad47fe83f708ba3fe49898f4700960e946778cf309064a6450e96730a8259fc207877f098608f440795070b6a591c7ff4ef788ba3fe49898f47023a012c6788ced0fbe452c3bf87830f161dec06980669d1b11747fc8cef19e61114a438ff3016a120ca739299143a15e47fe840d0aa615f47c7821902aa150429791b90e4e3ffa4d9c45d1a2a3fe22c5c5e708863bda22ec9b31fe614dc92e8ef10b163d1c09e914d08ba45fc7f5458b8166162c097803713663fcc29b845d1fd63a342068a331fc2113c412880525f545369308dfe9d1b476409b925d1de226cc7f9853708ba3fac930819b1bfd162e74189b31fe63a348a6811d1e8e02cc09085f92022162a8a6d14d2d41497692e94c71ffa4ec4b50c9b3236e3fcaa63d4c71fc211749bf8feaa98f26cc7f98537074601b42278949104a081c8968805276e1f7c04083b70772174c7a38119024211d42a9926d029217e4062840d299e0cf431049b3898e11747f589b31ffa0f84a438fe107461514b508ef11546117c9b986530c7e531c7ff56a1a90e3f8422e8feb02b237fca448e8313663ff426396a10fbe020c7a3821b043217e49e18f8ead430e8c3bf878b0fc2440c2e985d5047a3ffc3329196ad3f1e243ef49b388ba46b47f5445d88ba3a0ca448ff3098e26cc7ff91b72b3f381441249b3898e11747419489136556261fc90909367562441288110f1a3fccacf8dff104a204422e8e8319de33cc9108c351de21024207804b17620f2c32989b325ee16241f880512275567e22e8e830bb2113c282922123223bc2a62c3a52989562622e8e83074a04bca62d399298949767419221825e5224690806d23ae3f822c5d46d1f1d11762c58ff308ba1dfc04080830fbe04847a385f927863e3c10c96931ff911762c58ff308ba22b25e2c12302d911762a285e10bb611747ff41c782e6028c053801b001e071c02b95891789162e2c58fe1244237fc01891b7104a44b440287df076e56bc7a352218b163f846788ced098e567c8db458d86ee0e7a2c5c58b1de200fc24191bb1e8e04f498087e90f19162e2c58fe1236e00fc24191bb1e8e1fa4412458ba04e37fc024844b00da17cc29b933f089e20944118827225a2014407877b24ba0ee41db83cb2442451c351858d0b160b7c3e155cd8a821364ae6569d884e0fb49fd53038076) (ReplayFast.packedGroup 6 0x42162a985c307de4a349fd4cbd8bc233a259dcb3b2826194c335908519c12ceea098b3b0cd6338259dc19928262cec5b591cb27f52ceea09855316764844641855f1986109c1f7928296772ea40cc81cd0b5a170c5518cc915df44c40414199a82643840cc8ce918762bbc59d8ba9197a46148d28be8a30b154c670928d1906157c8f88cc2997b30ec59d8ba9008a43846748aef19c217543298aa501364c8c3c64b3ba1c22a948708ce915de33842ea8c3b0332504c3298cbd199251e42c485a30c6e50848c288751906330c2af8b3a997b33842ea8cbd19864d8c43386070aa6157ca108c82a6c70e9414882950f164f0404f84c5026e045c2668c62997b012c67091850aa647b459dc5d526452bbe3359412954b33a41228c3a833343840cc8ce8931f00e4114936283334384a0985ad0b72170c3358aa5051e066421a83d326fa263c1148aec931f32f46704199a1c2504c2d685b90b8619ac55281e9058a0b0c13182c5058e018414a8c3b15da091403c898f03322cea576cc3b0da22fa2552c2c5057207cc8c282c30d1e1cbc1318ce91906330c670855f15da2a943198aeea26344c48a35421806653b2541c28f052a2a0aa09d0e119a203242f98672a7f7320c2af8cc2a7d7032487f928d1986154caa54cbd88ba1a3c34382c305720a44147839f0e2632f4381912f2cad4f76483874311f54cfe0648cd0a60745ac97fc91716d6330a95dc13323ad4a3601c94eca4430b141638c3b17524884661965529ee0182910ca8518c62e5414292fea29b475c86189fb046531ce1488295098a1334a098c72a26733445de8cc2a1c3199432f86670ca64382119c133046543866b8845d19a21c0429e8453104a240c870512f956a0c3c560511b8a7a11721dec801001e0f748ff840f0bde0ef41df846f0af1439e02285ff08a24d9c4899471104606e416f878b2236439a893c0450fa20ee42ff845126ce244ca37882303720b7c3c581d3223702643e0907586da03448884fd38f9605e48f38fcb801a03f607e938c8a4314845214e83842639da5c4c6f914292e1e33685868d9f1a743674b7b9f72082c75646f18de242aa5bbce830e0239fa5bac03901152c6658c8b7509e613bc5bd4b7596ee13c45ba4b29805e022a56fc06d1fb913b656f84ec8847108ca424b218ba217342c986728c43102c20e8620878710b41e14b1f80b2028a535cadd14d513b65948b1f09da2c8217dc36905f52e16209948095c710c430c4adf95be13bc2788b8695bf2e142798b8895bb046456e8ade950301ac090811f1ca129fe204840d0a5d29f653f8ae31502140c53e4f81a23611ca571c5050a0e2b8a79cc25b257609722a7c54f07ce1682771c20f227d39d61ca8b9c9be305fc0d84cfb824233ea170c1b92c0e0b8434e912e9b2f1b1436485cc95c341c42e84a7f95d62b842868a7e9b0f1d946c38088998315dc2e84b1d8e021d9258dc705224e1d9258ccb19163a13b458d4cbf8d8e0de45ce4cbb84223a1256ec4f309e22b72645c373060929ae56f8a6d09da29aa56fca7715be13bc5744b579fbe195c7ec44cf85c220ba0e3c62d20e901ae2678fc9239a39d42678fc9038e11cc035803f290e120c8dd8f39023a1f7c3bf907d197e3b8a4a6c4352cd9133e0e3847316ae022429b806b1be2133c73a894d076e322c23a8f81025e00dc94693dd00da3ce4771813d24c125360e3847316ae25340444c8b8fa2322a267c06b16ae133c7e581c708e6022429b8df1089e25244128827225a20143ef83b71e7211d48dd803d1f023b04a158ee296af071c23985450bf214e41fc8ad08477452c11d8080838f2d5c04481c716ae0224a448e7526263ce40358cbb1be12d5e0358b571f92330465e844b099e2bf47e54c8ba1a210c43b241c782aa2d5c7e494891cea150c21b93131e723304266811d038e11d42fc83b7101242d427d8701161a1d925abcb57290e02225abd3131e72473473a8c8b0fbd08ee3c1877b0efe1e2ca05406ba28601ac8d383f503d24ad411d9521152101ae035854122863f246cb808907f6117cb4980750eca07a42dc87192c4e3e0411d95210abe2d5a6cbd1431cea3f2403589f51dc64bbc7e593131e722dbe08e914c80d74bdc0f483ff293611cc8a1805500a201ac6cb8fd30912128c2378b6f0112151489984c296df2dbc2394fd39fa639d47c09221011217e432c853b2573580c22952218a8a1304899c5c108bd365e0278ee300aa3f2c0358051228639d47c08473198232f48998fc92442365c0448f8f112a0edc1dc876508ea154c6b985e7097e197c89d82070b62491c1f8522180d611cc2448b6f1b2e02225b7c04f1dc601547e593a310262dba899c06b00a2015400791432442128c237944d22660ef4044842d0eca08eca9085b927d62a5a910c48300d651342de84bea37b01e49815143805e04bc04583ff203f01d44379143203d0fa602a83e9277943ce1ff956ea16717bc21246758cea031a7ffc5f91ff31c045084cbf811217e429d8e75198232f42638cbf0eca4fac3808453104a44b441e87df010613d479c952108ea4ae49364cbf885a4dfc0fc928499773b8c65f8cbb0fbe04743bf878320fa1e2c3bd84731ff23f2c7fed40b228d3fe61f093fb0a8a10d424c83e12842330465e840d0a56055ca124ff38e3e17e25d1c22d0361)))) (q (q (ReplayFast.packedGroup 6 0x33a432b83f315a910661e28419082608cc64182c5058e01844e1803900820ff45f4445b8aba334406482331906116c2218ce90cae07a4a1090ff0aa644ca22dc4190466320c0198b731992104c4e180430aba3344064840919b2176c2ae8cd10466320c0f490ff19860a4c019828f035a081c1d280c90be64bfc61d93291ae6318cb3d8be887fb08cc641803d19860a3c14a8a9f1d1a031a119c2330ce20ff422d964d19d217c4103851919c24dd457645198ce20ff4b2685f1030a4e1a22dc67107fa59342f881850a3233421feccc9046633a4338845b0f1a0ff46618b6b0d250ff61198ce90dba17cc22d878d19921a4433881850d0e0ecc2af85870d264c0c1fe8ad28dbb116c3c68233199219c40648ce119a24dd46748693a5da30ea22dc693187620143388b6b19861b74668843b225a17c4103808308b62fa236ec7d101911a4e3e5823319d2525c2f8445b8ce2000ca7142338ce2000c22d823319a210e421394d6846708cc2f881850a334e1c064445b846617c41038cc308b6334434980c90f06201c3e8445b800610e428c842908b60ff433845198466276c2f842338ce217c40c280030a321b7466880c923ae17cc11946dd885e10e4a6b45198ce2000c661851919a210e4a7145198be2081c06485db0abe1464aa546718be2081c3388cd1019217cc36e8be9229a330c2af87d1100e209c2ed844f08a2552c3a8845c8dbb19c466880c90be617c40c2807f04691a4e0418be88ce30b140c282b903e617c41fc86710852000c872868f05862c34848873519d233640018691058a16842e5861508ba1c7c5c18b810ea215145be4671830a17c433880030d2610e48804693830a17c433883f90be2061411a8003214a0b1415c81f300061a4434382c70d26168403085cb2caa161a349c00321c919c62158429046917c60c285f10ce2599c1048be91b0601aa338c5f10ce22fa436e85f102f219c45f48693175217cc0648cd10852000c674921922f630ea349c5f3019233442148cf319920e9416282c30d260b1c1fe93752122510c61d825b19d22a94a0a84370096178480c91db167a142c66c46dd8be603246688429268248b466185530ed119c62f885f301923344ac49083001e0b14161825d20fe2a9454445f18be219c48618be88ce333842ae8cd10432020c3c3899d0ce21b745d990e28dbb154c00186fb2bad19c62ed8bb30c0d17c667081850d221a1c2c38cc30abe0834549455d80060d7228cc70108b904360b380a28007043428c8ce10006081c2ae8c83042608445f4806b0072263c2dc95b48abb043428c8ce1041a000a28cc10d0be619ac99f44df84261572086c6710cda35c40868003040e523c26f85190432086c644451997c2085c5f844df8736137a086c003040e0a3c333866d2c4621740f18d71035e154c0868aa90a3230845fc8c2917e20ee438190c88a33013428c455d84222fc228cc21317f104361098c0880070434338810d000619b46b844fd8b1251ea001d1f30005137e347868705220a3ca8740038006043433884df09fa349cb0a8d4089fb13f46bf8c9d193d13f6a80961519690a06220805b280216ac1eb41998b4616dc5514003821a19c4b11885d09be000c0f185d50ca60a3c0cc804d181245442a981af185209ac4e990f718222fc443495ce8333349ca948bf88007043433880030502137c086868f0d0e0a441478c4d033230249d68d7109fa09ac13a8223011209146bf87130e06146227ec10d00060a040cc8c09275a35c4b278c9f189a137c87086910d0e0b1416190c3170e349c2af8265048a2cfa0ccc281189a000c26f810d0ca6066464f8e890ed61e1c27e92771ae113f6336810c83335924af08d71043a5712001c28109be13f40cc8c4d177e30240019219193d000e08684df0502066462684fd1812000c87082c5058609941228a88800708840018d708a332d845ae830f16bd13f60868671021a588c1408c9f0502313427e84df2caa010c85344fd8502137c08686530cda19c4b118c4d1a4e35c464f85d523b90a06a4784fd0a32137c086865301920a040268b9f17aa0114683451989fa137c06485d5021a194c28c885d196a15746488be08abb03242ae85530a7a57aa2aec2c5058e59548fc80608a33137c28c80c901061e1c3b5899d0d5a572462d451989fa032426f810d0ca614642ae924b23ae04948fc85532b42219c2f88c4104f230c22f8c4df01920f7483d85532b42219c85c86ac8abb194c26f84fd0a3203242ea8b9f17aa01141ee8c291a021e3441288750132511409b85350a764684608451981920b1414282c700c259545cf8bd5171e30048dc8c4708a223541d2946f0aba155c41281bb03a2061c9b38913120654fc0068249019e568c36e846d21390a061408bf889fb45ac08644dfa1c206646bb865309be3084041912d104a114c29e8d9889bf438408681991aee492c68c80c90be61a3c3438291051e3664389870315362ad45608275061e595a0ccc671021b504c33590e12826066465e8b3b17d204343298ce109be454466144dfa1c2504c0cc8cbd16762fa4670842b19d210ec8eb811907de1174682845908ea14d438095c9108613f2086c42b087601ec348868f058a0b0c34985530cd63384842907b08b2330c2af8c83007209742f893af014e295c28c810d09bd) (q (ReplayFast.packedGroup 6 0x162a5b5c2e505d606ca5b0cb3f0c3d2d7e2ed9636845f2cfc117862096bb08ac8604b3f8e1a1c3c50a41db898e1c040ed48f3825a088c4ca47ed84164a923dcc1bd0c66068a31dc36911e6050c3dc87ec87ab1c7c8b7863b080a1624287848907a92cf621383ba9137201c413880d0efa200c3c5889a967720f43f2935b09f12bb657690d1085e3e44a448089074610c43b2840f081a10246468c8916760edc23a8037025e46ec79584cd167a3b4c33d846b08e63e6c29b9504967b176c022932923ce11cc2a090149677322440188070f16209c8db930908e63e6c33d8ed3008a064c04d84511f2608f4329919695db45ac6f04ad389b20442414d0b5105246da55ac245041a4b7a554c44310065a5c0c94aa78cce07bc8ae8356954b1754109959c9527144c11e871b0c990c9e122809b14ae0c9a544d26d0292048c20a91c4950b46dc407932a83e70bac0df81f28a6315f41f985308327200c40393bf104e064a531d07d1075295e0228ec10f1e026a529d1772795281e529844c93b710ec68e498fa58a031a482c5db042243e2434c55325d1217608e84cd25a91e8638686948e2742ec02b827d26d64b3a347c2dd0d3a4b743d087748d0f0a9c01e95128be31a7423188728abb0e049024529a2d24aca284c4d70a51042e1a8912081cb042c18140df81ca037a26fc345073d0d6638495a286af01bc028956e858b08cc1ab839b058a1a3c3438291051e04c41ac4357a3e60a4c2ae8d27058a34c467b8709291e2fe410d81210a3202146958785150a42d4635850925790b168f982930466000c16282c30be603246938357044a0e6c13f90a920350d5e14991f309be31ac119835717f233dc10785f30192349c5cb8d2b00061a3c16192af2ba244fc69c823d0872179c87544df852647cc67b835717f208cc2f980c91a4e0a4414a81230382043c090841514c6059c4764357852647cc1ab429389be032411987130aba35c4434885d18122414044828f1952327c10583a30526048404387870efe1e243b5880f0be2263c6a48049138635dc92c8c2e93871784410498fa32a4b946bb82b31ad1241626f855d1ae2241411948698aba137c0648233008e302442ec55d09be08cca9a8d708e27137c064871300060d745df44df8aba137a36ec5d51041137ea4784de8807084420144df8dba523c26f47cd808a4ca226fc233009a21745f085db10d2137c0f18bf10e121f34aa54869826256ca42ec233009a176c2af820d2c024542201c1790abe176c3e890a1215e202c18b84028f9b154c908476984161b4239ac20b11511c4e8b582328dbb47cc1198d27009a3022349c5db04261a4608e94768ce310dc89545f1847a09545c98d768a33131c29b942689fb1bec503445b8416570a15cce0510210a4e63984c71ad1098e13191cd18120fb413191cd1812000ca6d4263a39a098c0648c01052631e402d919b26e60104610823d17c2195c1ee820d09fa2a8a149c263180247245cf8bd5008a0a4c15c878d104a4fa460c826318020324a2294f718410ff600792e68573306415c82c3058e0b145ea829317ba13341fe93e704c6300406480030a8253dc61086570baa287c3f243fd808a032404c878b104658042294293808a2a146088293107a0ff409b809908471e2c20cc823236d0ff65428c11098e14dc0648291052a59a4087935117e10a4e5428c110a6e01141318c010192000c14882950f1a209404d8099288a08f409b8c21022e107c8cb4263807e098a142c20d02f247a47e987670f1a1f3404c80fb2719098e1d280c907560a4442e826300f6270c02191cd17c20a145ed8b6d029230448c58537098e54146104285874a03241478295099a08342ed817923d220843f091db0fa620ec11e938d21ee0bd407a8c1117e214dc098929f09ed098e1e282c5058e098cb2a806103de469a131c3c5058a0b1c131916b00c1098e5ea804b10ba2f841d280c907560b1416182b9058e270c03e8bdd041a098c2288fd31049098eb0080c88467157466880c90be6098c61d806d198608cc8e68be8846708cc641855d19a203242f98263187601b4661804108322ea41fe8cc9009219c2131c55d19a20ff46648419175203241198c83172a0a14131803900822fa42f88cc284c70ff416282c708320254030855d19a22ea4664804904c603241198c83172a000c1428293052a108c28c8cc30be22fa422d86570bb633a4801877710064f2c1dc9127039a17f49f545f19ae6459c40291268a330ff416282c7083202540308ba9199201241198c832caa19c45f443fd8a320ff461d45198aba334406485f30466320c0368c790082330a1fec51917d210645d4823319061a442f8804107f917c604a800305260a542f88423220608f48cb8aa48d23146420c8ba9008a2fa41198c83001e0ff4338c293051e43fc2be81cd036a081c48845f1808a1e343c7912d0ef6020c0348207039a56d228cc3ad0aba33440648233190601e401c89c318f2010c5d9845b8aba334461d8419175203249b38451154a208c910878b19b24fcc04c8c63026e59f220cc2930466320c019828f03d206b410390ff198650842a991fd150611d408c812f29622fa2131c45b0aba33440648003058a0b0c20c8cc9088210fc67482630cae2a9455344198aba334406485f30006106403684471986) (ReplayFast.packedGroup 6 0x44144e44b478df606ac4ad833113622cc63a38759137644144da410b8df606ac14b810b219a4acc19889dd8dce26b635c8a4d0e8629123edc41b00521ebe09192928f0326b43a489ba8e1726144bd873f12fd1ae635c87470eb22952367c6cf0e8e1d4c52c46cf949a1cf452446b993ee1cfc4f746b78d6e27cc3a589ee8d6f1d643a98a508c5723ec3a589008bfb160427c45f188360eac014811902424a4c08e8f488aff0bd407f455b8f16203ca31455591e218ac48345038a06259418a89a88a070c44187895a859f1b2416682cf0d8e2772231c40b002e023c1a3808c874300ac00b8577174506e60dc82e1a0ea1f040e942b58a6e531a137cd6f010106ae59c841d08160eac00f845d035640ec5a28e9d056a3ea490d904504de3c2c8cd857f208d09be1d581ab083a09bc70c8b451d3a102c22e82b51f52486c82283ad2066350c69f878122cd0ad61d581ab04de38645a28e9d1a8a0eb481982c508ba107420982b5208a19b417485f92b8e1dfc3c582e11e16458c801904685c32ce41d581ab20760eb4819826f1c3201245a28e9d08ba0b1415a90451a8a19b417485f92b8e1dfc40783c9042a252400f8413267a31f48cd90410e66140c48342b596720eac0d5903b168a3a741d6903308ba107400f84132c56086404190470efe199c8cd90031e1509be8b5845c83572d1c22e80170356011c13792e11c9a0ad417083b6856b1174162826f0cda06ac023801725c230b415a82e9883a102c1128b60856b11d40d5845d008e005c13792e1075a3a9c20e840b243600a48dd916b018e030c7308db32566046426688fb116e44d406a94910f5e1762137c40b21a211745a381ab008e0b1475c83ad08ba011c7538e4d009630b4015801711c20b841db87d107720ad473985530db6078c0d98a1504de230a170c3ad1d4e106c2098f8f03263ad215ac45d0abe39cc0f188c30ab6155461383ad056a23ec25785af0b7e239447888f708c6195c86b42b5984e30ac36782e1113217c43ed426f8d6a1ae4357890111c623ec2fe82e126cd06ae22e8b39081600ac00b801f082642ec11e82b50356194c135826f011e0ba40d882f18b6e2382174c2e916621c2c7e242e9809a4c5c73941ab856a007c20990bb047a1174051814f058a06ac17482f11b2a4c5c65c42f1803e104c85d824d07620eb48cd85a118fa45c4838953885d3007c20990bb049a0ec41d6919b0b4200ac00b81e3055a06cc2e482e922e106ae15a82c508ba102c1d883ab05e2161c44581ab185a01346ca41ab803e104c05181e3029e45c41ce8c39035649d2178c01f0826028c0a78c7d0cfe1adc355917120e20e7417842b588ba19b420e840b2436005c970801f2336104c051814f22d62d1c16283ad056a3ecc7e38e731bde32e42809171040e30e215ac45d0cda005c970801f082642ec11e80a30292466c0a78c7d058a0ad475d8f7f1b36082c89f917120e20e5c2fc42b588ba19b400b92e1003e104c85d823d267a028c0a4814f058a0e8415a8e61185a3ad40bc85e122e2134461c820723b50ad622e820b074217845c982b50ed64de47bc42b5883a102c5a492e90bf2154c15a4b4788ba2ce420e841b08160e8400f8413168a3abc02690652436011c7dd926d2176466c7b9823d20ce13349014b45881643425a1c3ff27792d068468082967352cc22e4b3784361c240438b35a16e13ea599c44500f6135c8594b319d722eb48324b2f833e06a40164b2d847a596404d4b038cb619647fd4b01824e2a560a69382852b14f49a540bb852a02ec2b740b7828e02da52dc4c70a7221023edce4d1d4e1f6c9d1456d8ada10b41df42019a0a41ec23a8553040213ea4cfc3dd23fd26566d0804d1bd525861d1882091f31b9c89b4697868a0b94138926688c308a44ca4459933e1d3c4cd415d89b211140ae43fb8d3a1b4a1b2c0d106ca44420e3c1bd038d0abe06a82ae86e30d3c77b436f8062407a1a1c2eb04e60e7a19bc5390a6e3dca143c0f30c75072636081bd20e905661728341073d03b636481c905a1038e32381c90c9903362f3865f0c8d01be26184bb0daa54aa031c3fb0a8a2ea403a845f0006038c0b990bf04ee05645ea915900de4ef4019866b0cca43b42a283fb08be01d4071817304ee2ea485f800317aa45649de806f006608d42308459230616b4066806311f2126c89d40cd87f6151422f80e302e601d485f896080c701d40b9816d000656445d48063066e0d0c1a588f90e661be42dc85c1227615445ac80cd092e1a5434b836f152a0a1c0768b39168a2d1c58181bd05c64902143c37106da2d0a076ca5b050e0b54076879f0f52444445181bd0da62d021b7cb2d16622ccc59b8b3516022cbc1b787b9051206f416a82b681c715141fd845f00ea23e4071854507f6117c001807517521704261846f22fe128c0ab803106ad2f562a2845908be0b2c0b9837911f22f5423785c109852f5625194150a5d2ea6365955088b310542068458973f04645cf8dd50242373c9128dcc950f0a9c5438b5c973f2e7c0908dcf1752252429e8ddc97532ea41058dca9753180c6e64b9f9bb22e7c32d8ddc973f37641098ddd0e0236025cbc45d24ee196c9cb4b958cb211725c7d44905ed2e1e36586c9079d2e0e026876487c719ac21a83e308ad2dce33193648b174e04061456d8ada))) (q (ReplayFast.packedGroup 6 0x4dc4373861d1986159a42ac9ef0be61ae44f5860f0b5a278c4f3869b0a92158c42a88990d361b4c171890e8a0706fc4a282310356184c4f585030d7218ce2e289d68a0706fc118894506e226a430a89e30d4a07cc2f983b107560eb4363907907061b9c4f3935f0a92158c42a889924d627bc3548a1505d32c345f44231837e06ac17482310d6e170c0fc445994aa1cf452842e9837e06ac4a2895505d21d4c4a785bf128d07ce0df810b03560eac00f841303e6251449f850312aa2d643a98755129e252c32f93ef08b1140e0d5810b037e07cc4a285030d8a0eac3548633129e1d1c4ab8cc3168d18ce0d5810b037e07cc4a285030d8a0eac01580030c26183c59f893d0a523f2418f89408a0724fc4a283ab003e104c17489510eb61d0c3ac894b12ae253c847865f08b302a40fa42e78dda220a148c74f0e8629643098a4c83e706fc0d581f305222634173823108b10b9e0d582e713461b1c20e8413167e0b0c0018261132e192c3ac85b113350b9e3a38743132e17044cd429183e606fc08581ab07560a4428182e70d8a2f82281c10b07561b1c5f042e787561ae417389eb13ee000c32f85ad167e279c3198d3c85cf0eac35c82e70e86306452242e7875630645264291837e042c0d583ab003e104c617823103ea02a414882e714a21d6c3a18a2b27de2962173c1ab17aa1d3c39e93ef14a90a460d589f313de1cdc3a689f727de277a118c41d081617042de861883eb3f7c1228ee483e707cc0d5810b037e2d141d58231124a1554614896512fe0b9c3a18985217a257c2818fc883e706fc0fa85770356107420581f3217a0a440d5802b002e214437682cd142a448435481b50c262f6a0fac1bf021606ac0fa8577083a102c19a861d1dee24724c4cee51fbe3cec12282f5131124761d588db11ae234c1878fc8866b170c47041f58aee107420581f38c32170449041bf821606ac20e841b08160ebc46182eb03ea06fc1cf82cd05860de41b986f90ace18642e185c10e1506fe46181f51852042c1d5822b1f062fc401488c303ea30a419a841b068e0454115820702160eac1d68cc31fae3cec0bc81bf185e3f7c0f98ba31dc907ce2f0804b048a40644c480f3123906fe1758375037e096c0f9924d146d30be20e840b0826197c32585a70c312fc60858bf098531074205861f0b7218820fac8c305d6042c0fa8c01073d30660018c11998a2cfa600c3ab17c22fc61d58cc48aab107420585c10b7a18720fac10b07620eac20983ad05920dd41bc837303ea4c442d088f70aaa3f7a5edc8f711f61cfc48341f58756197c30985ad03ea25dc4c28bdb12b107d646781f511ad2fa60648d2697c3330c59f4bdd8a824d7a5edc6331fbd2f563a7875514492e8e00f841321752d8615e90c696b3255439e895694770eac1918f83147606344aa4b498d8e2d1e3738a14924b459473b4921920223ec3a788da8e17280c50287371411116622c898c85d30ba44aa45f18b7a06b2174c9450e9e25420fcc9d714061d3c502410b83561074205921b0cda042c0fc82c505d107e620e840b044a187c1d586c50d8e325438581f90d722934522874313d507e6112840b0756005c1a5809304162ff2085c66d0356107420d83ab082652cc08586c50d8e34a49e78d3d0cb22934522871f0e821d0c6968a2113d6059c4f6410b875652cc00b810b03f24b8474a41f9821619b420e840b035607e411385f10c3223dc49086b70b762382490c3ab0cb23a6c20e841304d2192c2d2862a8be30eac08583ad035607e41138e931d0a1074205921b1cce0b1433684130c2a14f42f886591d36249413489210c9639042c493b3102653ba492c3ab1d0a399c103841d08262cc44928b470c9a0cfc1338b49128a06344f14b47802e00a43739217018d2cc60d59121256628d637386b8924b06ac59889a88be3081c0d58a350be227ac4928a450e86293437390bd22422d244d84925a5661aa44d88a150dda2d222f8c273219a253c0c689b083f30b14336841d0816486c1d7861d0c3e159c37681f90be225ec4e28311062a27ac86689b08be31074205866d0c3e0ebc30e85670dce486c1d58017082619642f880cd0b4a249404782091ccd17c620e840b0cda187c30e921b07563e9c184c209124a16ec4b341f98756005c9708e8482170eaca5982c50cda1074205921b03560ebc209810b011207e430e861f0ace2d1c373897b124a19642d28647201107e604483ab075a400420e840b24363e4420d801f0052081c0bc81f90df617c4043853d0f0e1e143b590b5142213e495e8473080a3d24101867905e63bcc08b804b026e4a5a0fcc20701120eb4205866d22d607e418487ae82170eaca59841d0816486c0d5810b1f421074205921b0a7a25245a3c3ab2bd9249620e840b075e187438586e70acd1ade35b8a49148a1d3c4f54921803e104c13490ba8fb71f6c5128a2b0e962882085c1ab02161c1448047db8fb629243ab8a508fb71d443a68a448f5f27f4502875114010c2629a8948852b282450287391401042ea59840b083a19b490d841b0052042c37687af0611042e10a83ab0be2021c3c290b50f0e1fd437d81ab0fb6042c49082f51eb2284429e8f5b0a822492085c6fb03560eac00b802902162d1c5a4832d05ea3d6414a8475018d2d260d5830f12be27143a3875913a2) (q (ReplayFast.packedGroup 6 0x6240da812d04e60a544ba427386a20d4c01580170d5206240da83ab04e60a544ad42738e8e0d441a9802b002e1aa40c481b5061a0b4c352827306e225ec4af85c1127a0b9c14c85db0fb2182414d886d247a42d49dc437187560a56099822e84e70eac0f58fa5031e25ea096c8bb01521c641a883530056005c3548189036a1c4437383ab130a26ec0968a3d0bfe0a520c4c3b10756161c2de8bca825b1aa405487110dce22ec38c835113760d4c4c2802b0d9a06ac1d580170ebe293445981eb0b8220f431189572bee062409693b91e5906fe35480a90e2200ac38c83530dce06ac1d580170eba1d244c28a4d03d6170431181332bed06e635490f4834f1c040f5410b82160e0c0b48371015206ac1d58719163624a2085c371070605a4014810b06f2005c0d3839f05ca03020d3c38302d200a420d816702220dc408581a70816005c04680a9075606fc08688c911ae233c45f88b704e608e414480f31186061463682df037106fe1c1816906e2102c00b808d01520eac13481be82170dc40548719070605a4014801706e2042c05481ab07562c6c5248a590e7e030c2598a5087070e841c18371021602a40d583ab0e322c6c5248a2b0e8a29621d0c10b06e202a40d587190fb50e0e1b880a911f206ac1d58b1b12010dc61b88341068e08c21b8c08f073602a446483ab06633a0c7ee422fabee08ba18dc41d08260c261ba95da852b063c7d24291823a2e7a085c0a90522023c14a839b11920eac08542958522023c05483ab037d023e2058017011d0a4614882750152102c8688236852302a41d581eb03560d2438089008463005c01480c0845f3a641058fa4837f2324086d47f042632ea085ce8303d503be00f8413021902a60df810b0356107420583ab046202a431086190ca619ac7ec80ef13e608bc3828fc8845f081c11740ef8756042c20e8231081602a430c866b1fb2194c3108207035608bc1d5810b083a08c420580a90c32197c20d80291f9203bc1ba837706e62e8c14a40ef846202a4310810b075610742058619052203bc32f8159073e0af412e8ba303ea264c0c6898685230eac085841d0462102c05486190cd63f643298621040e0a447c140a984620eac0858cc5198606fc07781cd0056005c37d8b3f1f9202a44f18309040e184c4f5831b1f0606cc1d082971cee048419887f50f0e021a18dc185031a2cc44d4430993c607341d5802b002e06c44b2818b1f0502a611880ef039a042c1d5802b002e02a430981b11f064334173d5f50312062c4d740a98756042c6618cc5167e3f2411882e7073e0de41b980a885cf0eac37d802b002e0b945b582e681530eac7e4841d0836007c2098029073e499c1bb864d01520a5608b898884630eac0858cc5198606ac2bb8f8304622cfc307861506123f22118c3ab021615dc7c18573037e06ac1d883af03f20dc450282310b6a1844385896721fa26fc18d820b1f92360c73b4231835606fc08581f906e2107420580170052187c50082950f5e08c449984b3068e030a1b8c3ab02160ebc2b981ab083a102c1d88017005216ec2db861f046229145248737149a0de487e8159138a26c418b8fc9068e0302118c62b035507e64eb81f90b761ada0dfc1ab071206fc11881f906e21adc3a985bb14090dc60fc86b70b7628020fcc5b70b6a07e2118c3ab021606fc20e840b0c42186410386530cd63f641188291a9e22eb473b42318756042c0d581bf0c42081c20e840b0c32194c32f866b1fb208bc7e480ef039a106c0148a3b04620dc4959838314a228ac14893ef217a273408b82f51e750e0e0d5874f0626116485e89c886e306ac4dc873d062626ec85e89a484631d5411892b3137108be1d58cc5198608bc73b853d29b90c461748a590e9228aa174c7550e7a28c2118c7550eb629420dfc10b03560eac0df8231051e1ad41748cc5142a1b9c37683711f920c444e4874313a10dc61c486b906e225fc3098a4486e31d0c148898485d30a3c1d58c108463042c600810b07563f2407781cd04621bec08583ab05cf3e0c1d58017005203040638119025e048c23a8e771e764fc42668b34837f06ac08586c50df603bc0e683ab005606fc1478297167e4acc2bb91690742081c7e48e770242021c3c387850fea42d41978a1105ea3f6c0f9d3131e7506fe0f981be846300ac00b8577036507ce35486c50be606ac1d58413096612d49ae8be9142a1b9c4fe8749141103be08585f303560eac20982310a0603bc36286a905d20dc425984b526ba2fa459f8a1505ce1b9c3c083ab03e63f221b8c1bf05d31aa4362802b051e2cfc50a92b30dce15dc174852912ae184c3a3894e85d343c42aa41f3861e26fa0dfc0170052031a077c503046207cc2f981ab083a102c1d883ad05d206fc9b89079070618742e485c726be0dc427f80ef05ba1d6c3ac8a21211e146c49a8a1301b620bc2588a0a81df13fc51c8a45147e26d43ae85490d4a28942b1908f0a36214c49c8a1721ba12c40778a0e837f0ba428181f3037e17cc0d583b1075a1ae442a865f20ee1a6c4a885c314051a6e16e8743147a290434d854927fe158a42ac41d081618741488a4485d3140c11881bf0356183c4d6823103e617cc1d583af0d8e0e0c373935f05d2159a281c23103e606fc08581ab083a102c1d583af128a140c2aa88550d8e) (ReplayFast.packedGroup 6 0x1b9c469896911ae241c29788c90a0e0c542394029a1ba221200fc0ef011e0ec40158017075e007c01481ab031a1b1c3738261036a528414e88f701261d5c34a86a911f50a76312808f0dce1b1c1d883af000618f434a88f10d621aa435a88ef11f6234c447889f24d506d6047818d211e22fc9c288e501b60de49af84ff0dce1b1c07783b1075e024c34a86a9099e23ea049c293012506360d58907036a23ac0c688f70e7e042c47d418d85e206d447588ef11c20634467829d0f7216ac478429d821623ec42d889705a622da0c6c10b11f603bc34e81cd011e1a5c469818d116e0a748929178836b06ac3a0874511f623dc2df88e081df023c46180ef04c2241c19a88f703561cfc47d85c511c103be461808f05ae000c2d685c1035623ec07781b5169103be4838b850e8209b407788ea85af230c20e841306160b5c323430b8636023c20e801f08264d7c99e826d0c960b5e2d988e084ef47041048e70836b023c35a86b10cfe09dc2d680030056005c130898126e21894186846306922cfc0da90ed12ee256c4ac897505ae06f4185965f03450d1e27187e0866701b4777431d8cae3a020c6c8c311a60634477431780da2d5c7ee43118a1a3e02163c2451dd1056e541815a837f0b1c0df430b8d4e1dd217dc37909bd0ba61d289c285cf1b1c3784007a2d6001a171c35312d10b4e17183fa859b15f4a0e429b886a50ea0e2c1c50a9d0a5621d939a851301648b9428784ae13aa138c05f292509861bc826083f356dc2bd41cba11654b20dfc2bf094106e61d1847e8363046c5dc41a7874a54fa096c3551a9d02a6b24918e811f240409688db037e023c0b484b303f222ea047c1bf0152106c1d78413075a023c16582c306f20ddc1b981b9072628c44e8893b0a5e1abc25189bb14320c5c8f1408f839606fc176839f002e00a40d3808f068e0564060408f826206fc0e585b50c42023c01580170b8206c4876897309e2246a0d3c1cb037e0bb41cf8271011e06ac143841d0816187c87682a7034d0a1e4b9875112f509c60e581bf05da0e7c1a381590461072e0d580a904e20a54049829307360e540df82ed0d8a0a243978733053641c48878287083a102c015801f0c3e186413485a503950a6e20d841305330544a66428984e206fc20e840b08260a24134864b0b4a18641cd8286851309c41cd8288852b29343a88a3085131074205861f050f06ac3828b1c84e3024c149839b072a06fc17686c50056005c00f80290b6a09d41388277036214a414381630b52072c16880e70952031a143c0170052405a0dfc12d11b606ac47d874d015200ac00b801f005252840d5874d051e046420d802902ce044445f8907116e0a1c0df88d6850f03441bc81ab0e9623dc14486df063a0da417d82870fd613fc35e953b26de190447881bd119d0a3e147816911750a3e0158017003e00a4a50427386e60b94199839e837f0de418540a9835602a4480873711f506e620e841b059a0dcc5c440a9835602a40df81b904e61ce439d8a2084e729243a28a2a837f16fc50285bf03561cec0df8272837312cc0dc427393fa12cc4fc41bf83561cec054847513fa06e600b802921dd02a638d812d035602a425b89d6835b06f40d1412d92020a640d58755025a06ac16985bf13f906261b287f8825b0a64085c4b711c102a618889f713e61cec4ef4093835a06240968119021602a40d5840b0756005c0dc8719069e024c0df82a7045e0a3c4b2874912e506e614a81ab03720a6c0c482730d9d0a560d581b905360a54174429b8372042c0d589f713e61cec14a89de837304b408581b9053627cc14a84f113bd06e60c480a903710a6e0c481ab052a0b4c2df829b14090b4e1698a490eba28aa169c7530eaa288214dc75513f90a560c4812d02320a3e00b8029149d07e627988e2831306ac0c4810b124106260c481ad015204b408c810b0356102c1d580170e320d3c15381bf012608bc3a18964837f0a3c35a8b4908160eac00b834f054e024c117898483671b1c3738003142906b609681190461062609681190152102c1d580170e3208c41a782a7012606220d3c02b002e17c40da4189845e25fa096c8bb021602a40d5802b002e04b40c489f30e320d441a981a7035a06d435885b90b7a1c4451a89ea834f042c0c489f301521c641a9837112c906261d581ab0152069c14d8b1b02160a540c489e30c6625140c6818b12ca0d344d441a7835602a41d586fb021606fc0d580a907562c6c37d82a7021606ac015801703f2275c2e281b2825b04b40d3829983561d3c47d41a783561d543a981a70532288214dc7011f490a6625b8a00834f02a40d583ab034d0a560d586fb021602a41d581bf834e1ada096c8bb021602a40d5802b002e04b4480871906a20d4c0df8295036a1ac42dc89dd0e210a56054871906a60d4418681ab07560a54117897f12b61d6c3a18973130a423c87a892f0d6625ac347890a852b02a40998718837f240445d80a90e320d4c0158351061a04b40d583ab002e06b489181bf0056005c0d68370837f25fc4ad893d05ba1d0c3ac869f05ce26144bd829926e21f744ac87c5071904b609681be83130ec41d58188837f06ac0df8a2b0eba2924139c5bf140906fe25b8a0483131aac2c3412d917602a40d583ab0056005c38c86a90e221bb41a88353037e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dd6b0a8e4c8ee7196c72647519ce20acc736474d82f208342ed87cb1f961f9239ecaed00d51ce632d8fa88e6f196c785472f9f46245c76d470ba2d63f72381c28b07190d6610b8358878f1b0436183c68de31c643828ae88dd347347ee46df88864f444f246db8bca1f92367c01326291af691a8e9c8d73209c3bd8049250e1ac235bd2351c311ac64128823100a203c1dc8d9307951abe22186130d491ab602584588d57110c7ed46a78b26421a352c443279e42ac21246a187720edc3518477245d007e2f38443016a4c4432587270e56164c2b386950daa007a03ac3f5006a01d234fc20f01091a76221808312921dfc29a96988d37146445685f717611a3e32d868e8d2f00d450e84830aa6263a31dc0d70c751a3e29e923e8c831e2c31ec823246906965d994dc80eb120c4be807510de06940634633826e08f4812462b806a0fcc94c8483143a57e497b8409081e21bc02880530b72169c06393cf07e25602311d277225a20942ab4017802e2cba310c0171665037600b80dc8abb005c2ae461d802e42b206fc01701bd042600b81088c2b005c94a4517802e145a309c0170dd1184600b90a2833b005c0ce4425802e1092016c0170059183e2ea8657043249dc4e0877f225a487c80245ff845650b22f8c0b90add170e11e8ee28b8308842bb82b1250253f22dfc2090d5916f680185bb8a7a4e4a2dbc53d021516ae32d853d266116a63568a0d2b45161e2638a068af72af44b04197839a065a2b9d6312611158e97693332611155ea7f845c8aab1f442af8aa90ca62ef22a7d23508b9153683e88228a5304f415a4507a40246ca281c4c70a6e13e2278d2af28b913ae7f580cc89c7178426682f5157a0ba206cc17900920e944128823100a3814006880f07720edc26585d90ab2036226fc65b29fe1c04a3788d5104a07342c4890322aa584a267c65b0e0652a422844a180920e94411828b08ff208c209880f0d8250c2236c6c92851118e40896431029116610490a6883b14142ec440b874a2094411878b101e156c849930128621764a3782470c62092406d81d10fca46bc205441b874a20944118827100a1e2c407877b212650c45f986310fc1104e02483a5104a208c413878b101e1dec84993012862176403481bd06da036c0e8879d0fce1edc432858f0a9a1f949db84cd0285102e3ce84cd1a150fee1bc935e876301243c5880f013654bca1842e191aa06f4a37891305be0b821d7c5db074a1144a998825075a20e2171c2e305610eb64028bef23cd0eae0a184c90f6e20cc247434ba5da356c3c6834b089d0e861058bac871b05e410685db0faa51921c1c3a52a490dce88d8c5c86e307448744369a236113a1b2c049074a209441188272c2e2014006880f0ef61b541dc83b708ce50c403487150ac21b6c86b43558772156c401434d840e429a1a5c80517de381219ac45128de2ef4aca88d51046209c3518549101e1dec2b285d92806216406a82df2ac50c8627f911b1071071666081c50b9100a62288bbd2b2a235441188270d461524407877b0aca1764a01885301aa00a218dc12122910c46965884486170114a38891308a24d9c0e781d1104a208c48187cb0f160264068836d0f2e05e410685db271a182430386df0d42155c43983a7001a11b48f342f189361422171c4470cbe179c65482550c9a1b9c301912085af15dc5ae42d3802e02cc01f802c8587048ca6742af820e052420a84d91d52137426d84c5083e10346048c0d1d5e50ac74f82af1d5a1c7c16182d3163e028c02b8e7b0ace19b4128861d161e186483882d104d2448493a42d3847a3ab47578eab0caa455c70288748587052420a80a6855f041c0a4918b1cf50a36ab6916e85170a2c1468762853b04f408e929681fb176c0bc87d11016200c3b587e101fa1d8a147d4cf23b21374645426186ea0af417282eb27fa3ce2118c01714863f4439841b5a8621f2404141b3a36e3f6a0d5d3bf27c5042e2279327079502feb0b844e812720ac4268760811f032464f401fa276174200bc01f021602fc47180170006023c3598b4901264f740d540bf817e007c0d984ad036a024c0d58a090e86280a0dac01f011e0ebc1d686e70ff506ce05f8475003e042c25f40bf8126007c25b84ab017e0b6c16e8914817f023c05f81b30d6223ba0d9c093002e06ac0d987430b6e28e20d9c0170006023c5a485b7147902fe00b8003011e06cc47d81b5017e2d220dac1ab01261d0c48341b391f61a8c0498017011e1b4c44c88a1222a1dcc83994c9061a0c840d9892305c625b20d9c017011e0abc4b4890a802f06ac00f8017011e236c47b81b30eb223ec3548b4905862f720d9c1ab002e236c47b8747120d063636295b881df1b9c441401f803e06aa015c2f51e7d007e00b802b11b6007c475402b811e1aa401588ea817f1ad44694093802e236a015c01711b6023c3ae874911ee06cc483401f8eb623ea00bc093017e03bc172839f0126023c07782e505f6241c05f801f11c600ac45d840b002e023420d83af08260eb4165837706fa588445f84a306222392077c02b046102fe047802b068a08c2049c02b011e10742058231068a433490d8718805700ac047834b0232007c471828f11ee06ac3a292170dce241a015c16302d2023c1a58119003e106c20988e3051e22fc90b80bf0dda) (q (ReplayFast.packedGroup 6 0x245c62b80c916860ffc0218357021616241f8436581920ebc4118451089e194c29a93cf1fc205d41bc819387fe0d5a052c1b301920294094866721a2103c20493cf08d64734097928b1a1218940c98e151a6634bc7838fa5082617d20c9c1b301920294094866721a2103c20493cf08d604bcb14928b1a12189401b819306ce3b74629817906ca133c41c43658a6e46dc05f86b906ca12dc25a8a6a86cf01241d290030eee200c411806727960edc97d83b9089e0b7c35180ab0a6a48cc0069014832706cc06480a50252199c868840f08124f3c235812f25163714801882306ce113a052c1b3025218940978037014a1ba4868808b0812103c0c981c708a2113c32985351fc2400c40183b708ea05d4062834105ca24c20e3c82510461284402878b101e0cd41db83b921264ecc23c81c68dd3029409486e9287a202c40a8df290ab384c9898dd0902b18941b484a11f05202e8c986e983661ba2397c8230beb51ac22740a5836604bc22580a5273201b477644cf8a7a3c92052c1b3019204a40978037099e111c08391cd1a4248a40528f5d21a207ac69a8e1505ee13342079583026e055481e8537236e208c407881f2862144c2c494ea899f473477243ad88361c520d9c3ad22d606cc09783ad186a04a401b840f0812155c41183af8f16203c801930121264ecca4a8137047a162400d805100a605ac3288cbf018106ce2f9844b036601b409783ad165247341d285db075e546c2ab8825100a4edc26787d126261cba267c3a5100a4c7c3e88ebc875f0ffc1b741b3875a47340978a8302520e940d943ad825204bc01b83af0cce34248689629239a022c204840f075a4344207840d0812473409796291a120e948018fe11006208c85e8451089e53fca8684cf0fa22bb42fa945d1b9517d629a83b70772405427085f50fc9133e22583a50be6361ca2e8f60875b0b1433393cf08d60eb46de8db7080636ea1d6c2c50cce4f3c2358207099e0eb42ed85ef0f923b6a1d6c0490cce0e9427f88390a6a0eb440883cb0b1205d4134864a899f3bcc2ed84cf1e150ebe8e683af074a176c40585ef1bf1202e2ed9313101637321d7c81517660eba40ac3a50bb620542f78fda902b176c9898f3b101713342d5845c8ff336e40368df2836704bc01b8ee5198a111c083900f0bb63cecac1931f02aa20940d947dda8b6317a356c5db0bdf4eac8db441b888617ba0e4c4d7084904a6094841b039230d4218916b1ff5072620d812903923484719441b82520724097803708363424945962901161d94103916b1bd6138c6ec81070d5a371220dc41b186a04bc8e681290fba1fe412f92ed048a1e343c58a611c0a208c272844e8ff330d42188eec8fbb10c408387f8883704a40e481939a4237ea094c1932c52342409481c9083645ac314cded0806382a20dd1cd22d6385a0c9c1290be6072409780370896473454f819300da434470b8d3d0812444c4f881f103ba0bda0c9d1cd039204a41d28eef083637f461a8409081a064c3e886291f19064e7c781931fed18a661a840d025e546c906806b0036014ca2e94690c523d1220dceef0096112c5ab81f526cd04a60e4812f006e47340948d092c52022c103841b133a20ac984441b8baa195cad086090e12001c576855f156a3bca094c1c9239a17cc22583a50ae6158c094810700da3cea094d1cd02523b94a9b8ed082534c2441287cb074a15cc01b812f153e36e461e8ebf186a2ca42068207025107260978037074a012420d91cd03923424b14808b040e1f7440a8095020e20d442a855f0fa24f94986880b10060b7c0e7876b101e176436180d50e052156576945d1e6d20d6804945d1ebd205609796291a120e9462c8815105e20d43e8847f100a214e22788458a6a405241ad6291a122bb46588d5b28ba46dc79b93131f7d20be77e84031dbd205662c83a51e123e9c804847f28ba46dc3f5cf5f262640fa3eec6572c665854aee41c9a39a106c690844b0fd61f74690841b239a1fac0248c591fbe3bbc40a8f8d0abe1f449f28a5310060b7c3c5880f21264c042ec943101b6072488b48159dde33ac62c818505c21fee581845c85c301242289367177a56541708823106a531a3f5c44b074a1fac083806d0ae63cea3f5d309104a20140978037074a15cc2b18ebf29e63b9220dcd21025e00dc06491cd0fd6106c083808b040e1fe4b1487650cf60e942718d0f1ee9138e08f84e28ff3112c03683171eba1144266959e8837012409780370836342404582070ff2429c6558ca706963e923fcc3a518a63c1c62a8edd0bc252bc41293b701b1106e7ee8ce319be3bb420d854e8fd734848e680c9025e00dc22590430fd63c8c03681070cf6483c86896291ef6022c8348fc308121d940bc811f099a0bd410391b72672208a3f5cd891ff634247e1847f089e14f483747e7845631ea3eac7d51d3105de72e8eb109b2110c2998b672baa42f2094c03900f204a4059950d28d20df41799159271a05dc01645ef89ae17bc21247818f0239223eec06d1fbd1f6e38d86488fb3114c3eac65b1d391c2e3858e148f93100c23947c58cb63f1a3dcd59508a22ef441a882286ab0d545de47af90fa45ba302c701031618123cbd6592125146e913897d0886192c95585a5097e146c261412b816604ac4ec4781a5da1e2c41192351d71) (ReplayFast.packedGroup 6 0x45ac1628dbd176e19ec2358e131c2e11fe10595fd01050696052822f22d6069402482c5074a020c3c3877f0f0644b43b5880f0ef6209448894310bb2019c0e881cf0d82035423f8f070cf646dc81e447fac561c0a0d2c2c51b7a38545db860f03490e361c692f883e745ac4a480830efe1e2c980880f274614145d6855b03e6385a1b9c04b074a020c3bf880f05164ecc36094fa83df199c16281ef006a56dc553425784aa11b423541a588d6385a05fc0a5034a0dcc7318be70c4602fc71e8257095e368c22e853d0cb211fc22744af8ca6029422e853d0cb2113c74088251046179c4029003076e110c23a8e7d1b0a14a47284257814a1144aca8561104611d46d1880f07fe4e8c6c284891ca212ec29485411cf902fe0d28373014a398c3118bed0466409c6d180490ac2194c22e853d0cb2113c08580bf1d021ae42c486d9095e179c223864b04ae4b444d3925a8c4f0e9431346d3aa624e822b0c0a517d62f9c2288bbd2b2a51bc4158823104e15642b0847703a2073c426880f0ef61764a0180d501d61e7c3d4845d11124444451853d0e3a1bf4369875e8c4702942258e7f00da4f4c3e88e3d0ca60c747c78aa91cf90dce0d28623190a320446185f306e63b445b78f2926263e2422e8f8f0a760edc62e84751b0a377a1b9c8c30be6188c6408c85034a409c1b98dde8aaf02947c78aa91d6912a60368e48834b02940d288c90aae398c3f48da3014a3a044598e7f172a0294a7388cf1cfa150421683f30aea0efc0078beb17ce114446a946f081616240e68e3d2cc21734ab9844502aa12a492948b3814a3a0418e930928de2094481845d10531814b0a47e9814a3a0495a8e7f1cc6490c55a8e3c8aaf23240d287e91f1a155c6fe844b24723fec22e86730432137a2abd2b51ff6120c6c2845d0aae3d123f4c8c90fd220a445947e991920694307923907e6112c3f48ff50a8211743398b032af1189e3f0880f0c4d233e2f085ee91933e0c0d28fdf014a39dca36854fa25a20942a748b7a46a3ea211ad6151dc106960d282351f06188e22e853d2955069611a81a50c4603241f988b71186179c32f94e7085a15d4b2e8481077e004400a86a70d5e3bac66e84470c26489a461c0a521da22fe88d8948916f0fcc29b84c70fd2179c32f966b0776081c18847e9807e120c8db91bb104a1fa47a148b3a4723e2a442d2391bd5188e3118829807e120c8dd845d1e52155e08e868e868f176c1a390e2846b06940528e77014a0fcc1198e3d17da01ec22382351cfe179c32f94e7085a15d4b2e8613077e155c9134235814a0fcc2f986ad1cfa1504876823522362d3a2abc0150d4d146e95a92431c910da60528e6f0bce197c263853710520eea0f9c69d1c2506962ab8369034a146c7c18fdb088608cc02583ff0c463f742f3865f03e61dfc3c5880f01364c0411e81370c9a192c2c48593079a12242a0888483e71f7c0f9451b87ee00d495a8233009622dc6728f8b1fea21fc221845d0a7a22cc3bf912d0f16209404d8453047a194c326864b0e4e164c28d48b3916622ee3ef8f42916f188c22e865b0a7a1c042298825104620f43c591f5257a4c042068f290d2f04dc8ec41a58aae0da429b86971f0606947ee865f2cf21174025829d1e7613fc1d2878b01364c0411e813728da1e1485a88a100d6049c0bc87630156043c088898b082a4c42450c1210ff90696a2081a48d2f4ad402580a5074a22847c5829d1e8622cc3c3877f0f7e4ad47c590ed02f21d8c05586969167571c095806a914314dc5cb848308ba361432d87011e52227e08e885e8aaf0da40528e77113e39f422180a5256a39fc1fb803517da08cc225887f0a822ddc22e865b0a7a114c4158823109a1e2c31993010e361cac39381370ebe155c42c86cd299a15a489d8b20913f029495a8e7f074a131c22e865b1255221629584c10daa0b9a3edc81110921f6a319c04b0f16203c04d863326011f6e1e6850f0b121f6a2abc40d09aa15e451143698aae0da46f992391bf50eee21685752cba3d341dd4845a44e539a1b4c62506d2012c1d28823104e12843c5828b0ef632149ca45578aae0464422889711092166913806e908b046444b88588aaf155c6f98899288221140414899814a39da2abc557014a368c6ef821924ee28743c3845d0aa6267438095be912f1a3c22e4885814a368a2abc55710b222146428c811e52220e44187de8aaf02cc94c840d022204dc980878b1046155a442c219108a49da441d12d22cd21663128859014a398a422c949225a211243ec53b1fb521ce395864c90cb14f470c485f898e14dc5378bb090b312842ab48159ab646da405c78b101e050a0c5c0690316429a170cbb305c11cbe56f8eec8e27001c6dd46e98cf63d6a230c13308c117d695d8efe8a9b15348db428580960e9414244cfa36e050e980909327664e8c1b681bd01b6050c42f87b6896b0e9481143af987e1c4a1b3c803101e50c4024880d0efa01a40dd80670bb203542ad92f886cb1e3440888251ace11420d9c5db2651064e9d490f68253049480640a5814a30d4218840f081247340d980c9025204bc01b81931a6a0d949288f0686cb0ebc3974193814a30d4218840f081206cc094812f006e112c48b836503260d9c32994950036565c061419398ae032429a817502da0ddc0c943678896))) (q (ReplayFast.packedGroup 6 0xada06cc0d902be035c052841d0a0a1284227853d1d6914160528c13181e102c302441d82be107425091b6891b1284228434d869a48aa20ec1f30ab610621b8c3f309850d7e3c5880f083a4c020f9c3a511aa1144411878b101e424c98085d90c621414285933081b3057c02480d7017e02940f9835f01b212bc8db8537104a208c413810b2d362014407877b07721764034888f091a0dc206cc0a51c12303c60980d90c0b48d475a435f809202945e98bd71c8e46dc29b88251046209c085969b100a203c3bd85890fa20ee42ec80691c92154c24681cd03a2073c33685c901d61ac425b8e4d0f3e216c88881a306be1c8431286590e662e322b0cc1d08d50eee3b993d283e7035c05f80a503e60eec2b08e97095e19b41f98eb50cb22b522b0c0a5119e152421685750cda0e3429d94e707e62b541df8ad1001e12cc67f919b15ae1ccc2aac73f15b515261628560877719b405283a51c82391c8db8537098e2094411883d0fc20fcc2e983ba83e702fc06b82c5014a07cc7248c1d1d6211ac4678eb683e7057c05f80d7058a02940f985490aaa0e3432d8ad507e615865fe846b1d3512be16284ae8aab02941d295591c8d152605286530cce114474d8eb31d76209441185370e02131c41e880f09ea176423a83f3091212fc2da8a1c895f30542358eb2871b0b1475d8c2d08d507ce0af80d726122094481865728de02941c681f31d690e362ea85ee83e71814ae441a5905239320afc0d7017e02940af916b1b41057e0af80d7017e02940d2838d03e636bc336848b1b3a12bc6d885e709bf110c2de8db2895f02941c6848b1b3a012c1d28db30a7a48d4085882510464c4c3c58d9f212618c498f448b858a19ea0f9c38d014a2e8416295371b6215540f9438d814a36b41c68daf0cda122c6ce804b236e14dc15a85290bde208c08581371b3e174c3c591d92126105431890031b61122e0528dad17420b1423588cf1b610e360528ba1058a1f44a9b8f8f1b6207ce2358d9c82bf057c06b80bf036b02948b58da7247236ba0afc0bf01ae02948b5820d0bb636cc29e80f78cb61c046ff40d781ee035c05f804d02be06d4040804703e6041408c80490fbe0e348db853717821b04085438d852619ec41c8f330a6a4d3a0f9c0bf01ae011c07b815f009a025414984af1956329c5e091b6836b1dfc3c1880f0ef6201ca18914728060edc1dc81bb05be152435187c282bf03dc05f80d722d62e9c149804708d637b404a88cf071903de06b80f728da118c02483c90d860e943bf8783225a0a2c3bd8807104a0edc54283b881ef02fc06b804722d651b4149912d104a113c33d8c8681af035c07b815f017e0b140f9848b036a02fc30784df040e15843ef923926263cd2307c04b074a1dfc896880f051650c436091668ac332949158fbc89bf012c1d28083175a1dfc8968653051615846559166891745ac6f48885042645ac50e93130aa637bc77c8dca83e702fc24581b503e6081cac341b58426012c1d28083036a1dfc89686c10516459a245c48b22d62212245d16b007e120c8dd8def1b96196c380889e82bf03dc05f82c501ae057c2459239095f3b7433d8fbc8917084c5d6865b1dc219ec7e0438d9bd219ec6db415fab0e081c0af81f3a36e17bc41285d3225a484c04087df0232273c79a415f8426561a07bc0d7017e323c64980f702be3e8c0d28de322ce44b43ef93131e5906968b580be82bf035c6498c8f017e45ac40a8de281ef325416280a51daa11ac7d380f7040e57dc7d2866d2bda17841cd85ef04fe0a0c7d1825102be41c207bc2c5129214dc33d8fa281af06940f9820b034a03dc91c80d681f714dc26383ba81af02fc8b580830efe1e1485a804b014a0e9407d90a702f238cc3b186670156035c2a08e350a7a5374183839b216237641b9c11d257a1d4c0988b12860f1d9411c87190e0a2d5206bc77f0f164c0406b80ab1c6604dc849823d225a20943c290b5009638b414e8537098e22b45d88dd90fb6174c245879b110219744508765024e043c088898b082a193207dc0830efe1e2c98087870ed6012c1d2860f060e0c34a2581790bb64e343b187e10dca03ec31d430781060c1c333869d06e645ac23981210d1e38c21b9d12d104a1e1485a844b0a6e131c5d8831b1b0d0c1e8b58e0b02421a3c71b40f7834a03dc0f9c20b06e503de05f81a501ee082c33681f281ef514493b877f0f164c0409b87870ed6086402583a522d605e42ed938d0ec61f8417980ab01ee131408b8dd084af1f7c6ec41a5817e0694183838d0d3647cc1d0865304ae0e8432991f30cf612bca36912d104a113c8db853d20d512be10c860f09be252429b906c871b1a6c1d084af28da189402483a50f0e1dfc3c1912d0ed6203c145877b104a50c42ec806900ce113c8db86c1037603540e8853d07191a6e336946d0ac301243bf8783101e1deca1880690b12598a257c4af24ee1f7c6888eca895f44b4412844f0a7a3c943078f26860f069405f923922d647cc183867b0ac212bc311c66704ad158610580830efe0e9430782b31c5912be7199277225a20943bf8e2f0d360cae08e8d11173d0c1e8b58dc524ee44b4412916b06560c1c22941a5817e069410583a5095e01242f98083129224445d687870efe1e0c0e7876b101e1deca1885d900ce0354b089358895f) (q (ReplayFast.packedGroup 6 0x119c22e41a5814a38f40d285f3014a112c0368e77034a0fcc03780410afa0efc2068531005215ac052823317da1ab491384691cf906960528e3d07ee01bc052844b286a12840148625014a069429e844f1046203ca1886c117ce0d9473b41a5805201bc32f8577088e0324024856b030a02941d284a9236e113c74e8535034a1de4408848c834b309c61581a4895300a431280a51046203ca1886c11d3a309c1b244a189523a62246d4310bb201a42c48489039a03342e48eb50daa0554173852a85af561416b43f7814a0fdc71e44678b1216da1fbc02900de029422584670be60fdc9218da288d31504393923088cf00a4223806f014a112c064846707ee179c32f93cf03ca368a233c5830a3636ba205c4832ad10fde0368bf917fa07946d34365809201bc0c283a5104a209c402815f034a1dec1db83b9021601a418ec47908ee435a144c2a702624f1c062802708ea54445ae41f388ea12ea014c0a503e600a475b95e903e602941d280291d6e0d948b58db10512392c024845126ce2094411878b101e4c0418e85d88513308433d82892aee3aca1d5c4cd2acd0d9605281f31d010c761b680db81b6176c8f3931f2a660eaa144cc210cf6548c75941f380520c74162828906ca175432b916b08264c241fb8825104620140f9840b014a0e942b18573262638e20f9c06f014a0e940f987d71c8238e420ec3b708ea569a209d43500dd102e05285631c8d0fde05285631b390d96052878085130d9432b85d5261220ac43d954710460a248b580a5074a19ec1b383bb1d2e303c1c143bb8baa195ca9943679b4e34346d642898baa195c984882500de15f4020916b03c602941d283f30a6219ec1df8d9708120d9c46a85890512173425986d905ee269c7cc4367a76e36b21b2c0a5069717842f7867b1d610c76014831d014a0d9c2b18e3c863b0294225806d1cee01bc1b2806f0afa01041b393091046203c2ea80a5063a0e946d185d9091215cc728814907e60efca998409069639f21b3c0a51cfd0d961fb86e286970fcc2a09021077d00a61a58029014a392c6118c1f0be601bc0c283a506ca45ac6d885831d36071c19a844f236e14f40d283670f1a20449da83b686cb0d2c0528e80869701bc2bb80290be606141d283bb082601241a582210cda57949a9840b037a1074a01833500d20b7c2ad880310460edc1dc844f0d460d94919800d08ce033c075879f0f4a02bc42b85650bba4c7a20ec0a5074a4bb42f0878d0f1e1e2c2f7931f1026208c74b8e550bb2113c0a6941a881701bc0148413077617cc0c280a51c820cd432c8e4c869700a420980a5077601bc0c2840b17ce2fac1a58e7688270294209916b1b3a02941d292ed0bc21e342f7931f1b5a4c4c6cf4413814a0e9420592ed0bc21e342f7931f2ae239f2205c0a51c790eee2c1806e86d315dc840435f80264fda014c0a5005201bc6198e80834b20140af83b70d4213843f24029834a233c01441c98bd6072215bc5e92a3d00a60378c330be6061415b8b9500510d564089430856f01bc2c18c33113106960d2954f00dd069603780a51866368a0c5c67b1d65057e26586da82871e3440888251e8d03e6216861081b3344479440d79a223cda05fc0470e1501be0af80d7014a01bc06c84ff017e20e429e8e72817f02fc05280d700de050c738866701f2399c06c82c50a8200441428e731cde208ca7f414382be035c052806f01f22f7c5f18d5b246a39ca07cc0d900de02fc06b82c5014a19ec71d40d9814a035c0378bdf17c6057c73680d9102a38ea06cc0a500de035c73680d917ca02fc162846b1c1239c206cc0a500de035c7368e6701b239c42f783f30bb60da206cc625014a01bc06b8e6d074a46dc3a8882280df057c06b80bf01b201bc07c8143031619b42a081a5056e0a142dd41a58a8203e40a1818b0cda17cc27f8049014a0adc554828510720edc1dc87770f7213842778365280601a432e87ad262607444408e610f4652440754143831601240a1418b89fe0b14052867b034620e207cc4ff014a062c0d280f92abe20e20d2c2c5014a19ec1dd8e4883170294a9b8049058a19ec724814386aa06f40c5406f81b2057c06b80bf02860694037835f0cda0b1415b80118aea10b41f983bf002a0044a7384810bce1a9c357965c856f029460f8c23056e3aea1afc0a517f62fdc209844f0a7a3a72037c1a5028603640af80d7014a12343ea806f182e306c75c82b78826577a037c3f30a820b14052865b1d7630b42218797047a00fc50e848310fe15a4955872700dd0a162219698849357a418541a5828603640af80bf01ae069412483f30a8201241628ba9069909260528bfb17ee102c35e41a589fe012405283a5037a019c03481d1039e579c22888d5104a208c360878b101e0a2c84993010bb2092431880d1034a1f920dec7770ef6156cb0d41a588d24c620a1c0d9017e035c0528143037a0b1433d8541034a0fcc7248e4b0cce393429e865b16f106f62a48e40828703640af80bf01ae02940a181a5858a19ec91c8e40834714f47264143814a0b1433d8e490cae4c24a3788251206069207cc1a30fa2200c3c5880f2602050c25a80f90509068e02483a51f1e0ee420c878b101e0a2c1af9093260250c42ec844f028204fc36081bd0a16209441387e50ef618c403481a303a2) (ReplayFast.packedGroup 6 0x794014804d074a02fc02481b9089e042c5d7882c837306e40378185066a1394277853d0a6e0edc401880d101e189c3be85d92862451ca0180d503764be205fc02903ca013405f8121056e07bc2468764856f00a40908143091a36ea0f7c1e501c330cc03740bf805201341628143010244b441291b701c202fc33d8e2c81c300a41d280810efe53848968825089e13843f0853d236e203c1e38fcd08ee1a8c0a1806f020a088415b8dc901c207ba15bc06f030a50fa0f7c67b1c5d079601481e508ce00a444b80c90052104c040912d104a113c29a80490f061dec03481cd0efe203ca1885890bb212248a7865303de46dc29e904500de3c2c2bb82b70b921b548208155088a14ac173852c8827104c0f7c1ef03ca119c01441ef8052453c5d98143089606e40f7806d1b8907be01483a501021dfca70912d104a113c27087e1101e0f1c3c1880700de061408285e50d410796014806f03de068c014889703c907be0f285f30286112c3fc848d037107960f784a10232050c014806f014a047425484af03ca40f41989586895f01bc115891f0ef6209c227853d27863d82254d3c31ba112860f7848d805204640a1806f023a134c1038103101a1df448f93c3173d042e024802902161b0462e41ef83de00a403784130102453c3bf912d0ca6203c41285d9089e46dc24485350a7a411411585771e1641049a99247136d104e0a18df283df00a403794e108ea55a20dcc02901021dfc40783c7225a20943c188070ef63f34a70804903722a120a1d16b00de50d40f7806f03d2050c0148413023212346b981a3824204740d1448d840e086c65b806a882700a40f7826f00de050c05283a5082601ac10d8709010a1e1485a85031fb64c4c22e8f3b0a7a0eaa209c5f327860cc479d85db212907be0f7806f03d200a48898121023a3bc20f7c143112e00a20bec1e903de1b3c9374143a2d601bca1a81431fba01bc0a1802902fa00a4225826f0e5d050e037814303c308840f0864e8287050c037857703d21f9c014841308cf0484035441380522e548a74143a2d6050a0bec11d02f9050e20981428833120c06243f785fe489c95041ef83d200cc1ff93c507320a7c93a414383de050c7ee41e5823a4c4c7ae414383de03247ef85e70cbe01bc662857703d200a40f28ee50fce01ac090820f010a1dfc896900302861aaa0f2c1e500dd0ec6090811d1e9e11ca1c6c1e90aee00cc1158365a10201ca0f7c44b06ca01b40f78eec86cb00a41b2806b041e22fa1b2c06f056b07a40fdc5770fcd07be014826f00de2dbc0bec12102fa3d0a0d5cf8f0771068e79d817da78601aa06dc3ff241a010c0be40bb8e521942014c1a30176036c162802900de02941d281ab03de114422786530cb614d475a8443050a078c40181fb0f1a2044849930127464ecc11e8137091216244c8864a83f715ac2218c2d0a6a176c8f3931f098a138473083b7029a4e8474e852f09265864393888683df06ac0d180bb005218942ed83a5104a208c98f880a8357068c0d580bb01b600a405283a50bb607bc72384430a82393432d853d29fe4cc441184cd101e1b4c71c41ef8c4a4c7425741c78cb60e320dad2270e4e14220d5c0db22d6068c0da80bb005202941d28dad1b66176c22185410cb616ac26281aa836b068c06d8029014a06d48b580da836b367498e8dac83471ab405d417787e607ba05dc177017600a431280a50346305c60d83652abe113a0d1c06f01b6088401485e702ee02ec0c283350ca6068c0da8577248e16f20dac1b500de036c11080290bce05dc05d8185066a194c0d180a50aae3ad41db83b9088611d42a98fe122720a9c30d8727224106d603780db044200a42f381770176061419a865303463e3c1dc8553248e400c20c41778346036c162802900de02940da8c1d1b5e07ec75c853d298e113c09b8825104620f440793a30912468c0bb916d02d613340e341fb80de00cc0d180db014a0ad429481371cba56b48dd93c302460a3c258816e836b068c06d802900de02942f38663015206d426f8dac8153088433185e70152078433f8689279e562c38a88c4836b068c01480db0cc6179c05282b50a5246dc09b8d9f1046400c20a91d88177068c05281b501763a640528c1d03460b14014806f03f63ac422185411d7214f42278823101e4efc9d9840d083e135c26a8589157e1614a8f922683f70294037802901b6068c02584ff0bde46dc411878b101e424c980921d274607dc0fd81371cba14341fb83b113160b0a1fbceb909fe0fdc10e89690eca1c14560898b15f50fde161898b153902ee06d802900de029494885e70cc6088405d8e971d3a110c2de40bb814a2ff42f3804b00de0e940a18537098e46dc411878b0762400c980921d081210544629247026e395459d86e70176046408841b5836a036a0d1c0a500de00a406d846707ee08840708bd9015236745e98bd70c4a0d940d1844e88cf036c1628029014a158472443f7a52208840708e4086434c7c71c42e182621a1a0e3c119026213e43828764834b14dc9f040db882602940d280db00521894037818517ce2fac73b82e1014a00a431281c7236e0c8473e40db834a012c1d283f708ba14f432d94ff298e4d9c412882306da203c06d93a287ef0694025802900de029473f8da30aee197c0f483ff0b96)))) (q (q (ReplayFast.packedGroup 6 0x4f43c6878f266e201440983b9076e50c40af831c828f007c07f81470bce198c112966b058a00a426483c305ce07dc247967885cf011c7d041f78096007c3318127074a082c0bc80830efe1e2c3b19301212602ac09b823d24de044420a8a432621051e00f85e70cc603fc112966b058a00a426483c3028e123c3bf87df0969051e014801f0bce198c112966b058a1324025828b28da1dfc3c59301008e07da07fc01f058a00a407f8383181a39ac19a80158bce198cb2e857507e600540a3814b20e22b841739660866b00a474a80290bce007c33182c5099239148b58dab07760cd49898ea8877705e40258029180e302c07883a5023209bc3bb8803280601a41dc83b7039a154c2ac86a308ea11dc95185c90b124ecc408800d02be033c3cc43358052179c00f8663058a1324722808904de20ec19a4383870603fc0148089003e0b1433185e709923b6409093f10f0a42d41dd83c3808e3c0a1c1c0ff005202241c183d9024202142f3801f0cc65974162877f0f164c048498137047a11b400ac575085a539c1f983bf0026005435386b3244e1bb4acd4383a62600a400f808902420f6401480870f0a42d425082b7812a011a07fc029011203fc72c8f31024251b43c290b5003e0b1433180290bce13240238f592cba1bec00881fd070503fe00f802901120b1433185e709920adc07f8e6b1c8a0bd408f804b0a0e04e409d80290bce007c33182c5099239140258c071816123c3bb916b1b56500c034814585be03ac0e790de81ff110c27f85e7003e198c16284c90052022408d83d907863b64266946d05ea3b8c3c3877f0f0a08f43b5908b101e42d432580ff25b63c742c4836d000202b438283cd028a13e427d87b710664db21e1c48f239d0ade014808907863aa415b8e44878700a404483d90786046c0148f171db251b43c290b516090f0e08d8029095e3ed40fe946d0f0a42d426585752cba00fc27e83c28997046c25780950052011c81a448f803e198c24744c9888e4f3c23544b5808e3d62257d07d239d12a608f8e58866b1ff4757401f9a42007a15bc11f009607ba00fc01f056d0aee1ff80b300620cd48dd8123090a11f415d82ff255249bc34a8731278a164c89d80cd082a516a15dc0b30062048c1ff901705760d5a231c757162d007e00f80290c4a37dc91c8fd9095e3e1c105846300920e940418aef0f0607443bd880728060ee40c38767019e12a2257c03d009200a46698ccf05ae0224090808129c23f343bf878308ea422c407877b100e46ec8a3940317e63cfc16f9491095303ac3cf885b111e0f2a250d0350ffa40ea212c22b2022009c860438d82920b0a00fc02907fe007c7c3857703d248341c6851d2102022422e8297040e2c2438293611fda4c4c79f401f830a51b401484a91dd2012c1ff8cd50466197c3bf87850f1642d4849823d084a006c028801f08ba3fb4450829d01123cfc09892a924de4562212c0291dd21e2c9808137009600c432f85e7221a12840ee8fed053a109479f44a98052335411992508943197c247c5e70886400a246c0b30246405a212d1d90356105496c81a2882702d42a0844307fe07740d185930b62130c260848509361a5489d84d707ef055c44843c78a7211721ddc42d2cba185437d8f17098e0e0eb2084fa866b18542a0814d06690d4e20d86a4866b110c32f840d14fe224429594cd0e4e124c89d85670b961744173c5992ab902de08b80b7029643ca15bc0291cf50a2e798829d1f6909be3c59003260208c620a869683ef4f547ac41ef85ea079609e850683a704cc94541bd8dce148429181bd01de485c25e41bd86a649ca0dcc517046106ae03e80b30059068eb42864a830301f4966842482874c1c1dc406f898a49b2014c06f286a00a2070c22b245902fe03e80b323e6010410e82a707ee06042b8937c814b08f40f186672b9500a605f80a5005201bc0dd8119023a050c070821d123e1ddc3bd81bd0f16203c41384ce81c3029405f81bb01c200a40d1806e828700a405280bf03760484070804b076233e467a8537236e50144118efb104d0386014804b074a09bc5b784d31aea203c14583c701c20e0c87381ab101503860dc810a817f02940a180bf03a638540a180bf00de00a40708213010a1e1c4ce8fcf1c31074e0528143017e37cc037802901c2074c70b930b225a58b404241d3828602fc6f985e70cc6074c432844e83a7050c05f806f005203844128823225a1e2c80180852126110c0fb88ad1c250386090811d0952380205fc0950052011c014826f0242123403540a58052038405f806f0376048408e80a51de64f0c76140a58052079407081bb023207bc02480bf00de029415b882703a61dec2808069040e073465b810c856f047408c844f236e14d41d8839b267605c40a48f5a83a707940708029037604840f78049017e01bc0528825104e44b43bd808300d2081c0e682b704aa274c08641bb8052012403781850102453c3bf8783225a203c3bd88250bb250c40348067236e06ec16f80d503a61f0442d90dd091e19dc26486270b1d07be0708029017e07bc1738119024204742578ef285cf00a4040912d104a113c29e8f0a856f046407080bf00de247c80440e1817e07941628143074a36f45db80e11c2a19ec2358e130776385a070c0bf03ca050c0708dbc817f) (q (ReplayFast.packedGroup 6 0x386c78680892b8e1e0c3bd877f0f16108c00f8d4b1a8e502a211d5c70f061dec9e542ef828a004400f881a828b53d432f843f0bce165c1f8919505de05140088c090cbe10fc2f3830f8b2e0fc49e78454828b53d40088069028a197c21f85e70b2e0fc48ca82ef84b6017c9734145a32a08f4b4382ef1c22116c78140f995162a341878a8e802b016c93c401180d203e4008801f1bca377c00a96871bc50056331843f1b4200546ac8db70a6e131c2f3844f129220944118207225a20140a287df077204dc6e5813b8aa64d4c8ec4015a9ee37a2008c0f9003e004473480151c7604ec731843f0cc614dc27f8045096a49842278e4f026e208c3c5809b047a0b0c4c593108277007c73494f71cd9005607c8011003e542a008c0f9003e108c7c280f9003e108c64d85f30192198c09d8ed7008a011c7cf80111f5a0a7400a8f2e884703e426494f5099e4654b43823d1daa108c88144cfad0e53dc7d144c981f20bbc2678537236e25244128823040e44b4402878b01021f7c1db83b90232048423a855309be465432f823d0c364d4c88184c889bf137c267d4f71f11132675e8ed327165832250c663087e095408490d90a464c42177cd59008d03e617784c901f201a42508db9087e13bc29b84c7232a165c11e80cd0e364b9c1f38043099e47fa277d4f71bf10bbe17783cd05de132407c843f0be603242f384ef232a197cb43823d279e1414280910314ae2d02282cafd1fb51406a7b8eea89fb010c97344ef89920bbc07c84ef0a7a011cb4394f7208113bea5582ee89c32b943a58ae689bf131c29b805b087e165c06683d70e3612249b4844e89a7122428744cb82621eaa177c2ef099353d407c42ef81f210fc2f980c90bce128426984df0cbe5a1c2cb84c907e2132c2cb8bd926f6154c97383e7251e0bbc2e344df89be53dc73e44dfad0e137c32f84c889bf12d45f58be7030d134e03480f9087e36748ca8597047a033438d94f725ce0f9c6d6804323fe14dc26384cf81361224a0844a1894203e2265d4f71c8d128621f85e70cc64f3c2f980c9232e165c97383e709411156973805d08a9132672084c929ee3a5a264c0450bce465c11e8423013512be44683db001e00642b644a184a64f2422ad29b20e21b642e741458f16207c549809c81f303e409d911b028a03e409d83cd003e3f949898f3d12861f7a1e6c5372955074629e8e22839f17e422a8f6a828b03e41e6813b8bce198c2f980c9099103ee41e80fa802317cc064801081f301a400f814501f204ec08280471bea3b9c6658f3d281e1f7a09dc069003e051407c84a10be60324257813b1fae3f9432f8010827717cc064866302763c040088f0e8277198c2f980c90c4a011426587df023a1dfc896914b252e422c41281d1039e04e409d8ce7089e114429e865d11021e7469180111aa1132e33185f301923d5c0088f64895f17cc0648e1d1c1e37d433180108943007c2508537095e113c0238949104e3b0477344a1803e1282257cdd3282e36fa250c537236e25244128207225a1f7cb358f5681f3007c07c84a1008e4c4c7f244a1820a03c400f80471bea3b9c665818681f3007c2f384a1095e3f5c07c8fe4895f007c257820b010644b441295df206512be2f980c9085a18546a980148943007c25784a11fad12be331801f0be603242f384a11e023494707820b01061dfc3c59191220604dc11e82c323b21bdc20a840d09b619342b38b0f2179128629b8949040e59aa0a2ce431cf22ffc6018da909423a4c2578e571d4e14f42279261280a209c09c813b0ef605149e544b5827a14dc93044af98062ffc078818726263a820c3c3a3008a14dc8db9261104a209c09f8141100a1dec1db83b9279611dc0e881cf030e4cb2250ce43008a198c2f980c90bce128472b9213044a3a1c17a811f03ca004475044a1980a17cc064801480d34b5c034801f22d63f8a034d2d70be60324034801f22d63334928448f8ca62ec2209c001252d0f3600f8e7880d301a41e1c431186901a696b8068877711745848fec870744b468b8fda866b082c76842bb824248fa034c01f22d63f8c00f916b1cf23b9c2f980c9199a0aec79e87df023a1dfc83e80691fc90aee66685f301920aea18ec5370b0d0bfe01e82a702624222173c253072a09fa130c26102e509be29b8f8883ef08ac5c841ad878639120a3c83b107e203c3e38807286206b41dc40698cbe179c20992f6803f348400f802900d2051c0fb82e31c8907de00f80690c06179c034801f044215dcaf28ca90cc650b488f8fe0828f007c034929100520b8c1e1801f00d2198c0a3857703c60ab4162824b044250b4654834504f6545c386856b0e1e1a549a9963f19664a4424b85770442078c9409081221203fa0a3c14700d2007c948802905c60f0a0a3c1470052022424781211195051e034801f2522198c0f180ff0246170207fc04b00520adc7ac829d206901a600f85e70cc603fc01482252cd6051c74a8c0d058a310c264839b1b563914024813103ee123c3bb880300d20edc0e6847504f61504062816f05420544a8b41f78052051c2f3801f0cc60b1407f84c91c8a0894b358e9503ee396413780b305fe200c93783b90aa657943988fe083ef051c0148ea90bce007c33182c501fe132472282252cd63a546218dab0092301c1d28625243a) (ReplayFast.packedGroup 6 0x50f4127801f0b0a197c0c285e703021cac393819f0b1a42f40d0830100461c5489095550c2e06e406e852e83433a9c78a8e231ac6357ca7d419f8e4e197c2f38443279e00442b585f3003e16142e686d510c50606127865f0302137c22e4181802e110c32f93110bce038c1a88011049e15dc12d802502c2186435483ad0a8e11720b0c443081a29fc256853281bb15b42b18ab2802f037400f8585002250f4127835100d6005c32f845d09be262c373842122421634559856302d6046416185ab12922c2482440dd849e005c32f830108b9005e00885770bce197c12783510b92005c0eb85b10346102430c81a10b8a03bc0358649067e59da00bc011003e161412783510b9215ac2bb865f0be6173436a86d9030203bc38a845d0dda008c035845d0d8a00f40d484c908ba005c05ec4b709de2b0a00bc19f0a1605cc05e80dd02c2005c164806083532acc9fc84b316d21d743a28acc8303004400f8585049e0d442e485f30b9a01ac2f3865f0db215dc30c840903020c8c20886d50d8a15ac18981a90993048c28043138bce186420482cb05920e04030816b017a13220d4c6d903020c8c0cf81a902c205cc25b831282c303740b041818a52145c16581808b9300442bb943d0cbe161400f942d248e03bc06685af08c7163454843518cbe0044115856b0aee17cc00f85850b9a491c2b485e7279e4d4c23184930a6617241a881b70a8205440b943518cbe15dc11585ff035e4a042e883512aea481a2e4c5e70cbe00442bb822b248e093c2e4863183ae16c40d145c98cbe00442bb822b248e15ac2f9801f0b0a17342b484630bfe06bc9408351240e12cc0ba44638cbe0044115824f08c6117426f852193164742231c65f002217fc2bb822b248e13ac2d8846289d7197c2f384ea88c7197c00885770456491c2f385ff035e0d440b584210a41093e00f8585002250f42f3921b0442197c0f1827b0aee093caad86430516150453f814d0942172423182f19d4e011c819428b8022078c11085772bca0a2c1588851003e1614a1e92810cbe4d4c62781ef8b9207ba127c01f0b0a0044a1e82210cbe078c13d824f0aee579414582ad25024d4c65482b10be6173436c82d10c8621440779121189e17240f7854105e117262e481210c61193e326808883df07bc02385aa8c9b083c58441ef9e023d5c8008e0f205a01140f746438c06004231dc78b01361f1c7624631823e395a05ec0bd06bd185626385370c230484a13460f8d061a2c38a4605aae6190c2dd45ef93160dec32445cd819235222e4ce87023a3d2a2e0c15523a90d9601983648b7b14f474f40e78172039a2ddc541246116de24b80e68b573a8474f8e430a9a395a2ccc4671cf1163e1af93c68b1b01ac1078e7888e311c406f45879d4214ec74f40df81be128a2c2c58529ee197c21f85e70b2e13aa2c2c65f0bce00442bb82b1087e165ca7a81a303ae4a3a2b8c30904b515b65628ae70eb22b922b4c5e7279e186c38787a08a670e04395853286030c042b487530eb22bda2b4cac90e962b2a2b3c2eb03ed14be2978ae515e21d6c563452f8a5e158e3ae87571591118e2b1846316561d6c58a44638eba118a2b1cb2516461d6458945618a6e3ad22adc5390a7a3fb22accac515ca1d1c57545578eae1d1457c4549a5364bf4168452f95ce1dc455844e189c22ba2189c313157114a685e825a89bf137c29487590e8e2be2294caf10e862bd2180caf315e21d3c563418183021bcc180852381c6443a290c0e3004a1932189cad906262b0a07cc31501f1146e1dd8e7a8a2f42f4a5d90d48a1705b42c681748557299453a8a770556299a255c3d709560f4a242c4850189142601e807d016646fc62f45058d962e92280c0b324e2045218fc87d08b90c5618f831527e90c7e555831f156d13be56a874715b5137e5638ac90e7e2b32267c381279e566c18081808993186430d8411002d017602e9222895f3dcc7718eae84b7038c12d864c86472ab4897831306462aaa1c2c45b01110e061c283810c9912a625284b107a10de609083788943058c141445b824212a2211c25302ae3e5a1bcc11f1cc10bbe3318253223e4c42145c66304a64c441bc827a80d311d40344187896a061a008cd210021060685e94bb0609051602d8aa309560f5a09dc05f0345023e1ed940080d30f6c6824011802205147c382ef028a004473580691bce007c7d5843f194617cc04785e7044a04ec7d0842d246e2dcc0c084231db20114257828a8847198c21f8255094243649888421870a4d7a09dc1450022108476c80691bce0bbc11286631cd6108c08c811d1e620e6c059813b039a09ec11e91030f1a20141dc83b70aa611d49a9861b2716045209dc045266e050c09b813a884700440a282ef044a198c7358ca3003e3eac2f9808f0bce02047e687850aa642d430d8fbb0df61c3c3868a111f6a126405a86950b3a154400e929c88430514008801f1ab23eaa177c145002239ac044812100d2379c040877f0f16007c7d582ef1db249248ca42ef8022051400f9544828b004400f81451fc6007c00881451d3e197c0348e1b1a96351c1778f0d08460894b35902b0746033e186804502f2082c04187870efe1e0c45a87bf0ec61dec11e8243047e033c0e6839b04f5033e105817912de064403282d5019e1082211c01f1d3e))) (q (ReplayFast.packedGroup 6 0x9ec84095e526a658fc65980ff05e205a41f38cc081ff00a407f8eae82d30f9c1e88169093a56f20bfc1e3072a45a40bf826504f906b6066822103c615dcaf29353002245ac13d860324ca45a462881c50df6078c076955522d205fc38a868b210206b2076c08908b603b474a8ead1cb23aa47228dab0bc20e8c3e640ed81021dfc3c581fd284e14e40768e2522c63c5a0d6c029035a0f9c0f741ad8e2e172c2d080730a7a2de45b8874716f9060629e8519284e48fc26686591eed03fe07f81ac82d301cc0b74167841e3aca0b0c1cd186d0566054816902ce044c1c28a7514e61cfc53c40ed8a72417a073c0ed0052039a076ce791dce1b447f440e79cf63fc43688ee8819b50b400882b1045a081c2ff80cd08b90386584905e819b01ac28d80b90cb21c1457940b99d022c247fb4073895a12dc1e8401f88125a0200bcf0b208215347b0401181ce179c2c285f3003e1734039801700f6197c008856b01c2185c1a986a9088e4f3c05c8621242e0424066815505c60a1c2bb8541037a12f4988849b04c20b42073c01700e6179c32f80cd0022111c2c285f3003e17349e785770c3210340aa8287088e15ac2a081f9016e533434a86d705a206dc15293fd0c09038600b8073002216142f9801f0b9a02e42f3865f019a111c9e78577285a4d4c0aa84470a8207e4a669121036e06ba066c44704b221ca05cc01101c210342bb856b0b0a17cc00f85cd0cbe08ac00b84470ad201cc05bc49304b501ce32f85e7002e111c05b830900220b8c2bb80b9073e0bac17282ed27fa42ecaad80b90cbe179c00b8447016e0c240088585003e0b8c1cf82e50aee0bac176943d0b1a4ff403980a302ce02a205cc5850be6007c2e680110aee02dc00b865f0bce111c184856b279e0a1c11585ff0ace15a41a282d1134e4df407340b7816e005c0088585003e0b8ca1e80b9019a163403980ed24524d7a076c65f09bd0336008822b0a4200442bb856b0b0a17cc00f85cd0cbe08ac00b84470ad202dc27585e7279e0a1c98882590aee03340f381b7134e015c073c49701cd033611581f72502420407689a70b6d02e605b8017088e13ac0088585003e01ec32f82e3287a1aa42d780b90b1a03bc38a861300e6185c5a88b530e8e2d3205cc0b7002e111c27585b103f6004205bc011002e197c2f3942d040e16142f9801f0b9a50f40398301088e4f3c36c900e80e7413c753958720a9005e0398016815302a42ab8af10e822bd2054caeb15ce1cfc57240178cbe179c05b8443279e005c1848011287a007c2c280a90be617342b585770ae21c9c05c858d12660e7c17582e5019a485c9fc40cd86be11747eb854109c216f446c84750d763b2205cc65f0bce110c9e783090ad615dc11585ff0ad2075c0d7937d036e127c05c9108816f005c06683fb0152197c22e80b704da19242d885b301bb2b542aa8ad6816f1614008865f030215dc00f943d0152005c066816108ba179c2b88415248e02dc1bb855b051e009205bc685067216340ac839f06be0afc05b84a3097a11d406e42c98dea145a147c123051d0a2e10685a884ef0c3413b425b888a1702127c01308e103862bb80e083f3135c23441bf887a06fa0a2c4410289078603e82d283af0b9417d41b98d8620c20d4c5f321d906861f381f8833f08346784181802e02a4008865f0aee03340b08685003e16141768933073e499c16583770c92128c2d78a7b15b62b3c2868fe482c3179c115870d248e434c2b840cd8152005c0088577287a197c00f85850bce17fca168619081210342b88309019903767eb88d91cf1033685e8933040e05641cf834321a60d7c15f868d094602dc035845d1fae2aec25e94f90b0d02de29a8169022a0092054c017002215dc32f8221056232a40f195e526a655541a282ef055a00f46f88b9d0e2a02a40a886e72d1d02a60088017056232a41a280a90515005e00b80738b060042012c58d1cf2020c4a4877f20923c347b1838520f9005e00885770cbe005c0f494d3002215dc2f3865f0be6007c2c285cd002e0ad401280ef0c321034a1e80dd03d20ab401983ff0db201cc39593c480e71b6436a83ff217a16340f480330ad61474367920d278a0a5c05b80430e521a5423e80c3023201cc73c80830f0e1dfc3fa80cd1e2a060482a40cd8e0a2c2419782f51ec901ce7438ef508e60a747a540258022005c15a81e90aee009435483ff06ca03340398617075901ce01280110be6007c2c285cd002e0ad435487150dda1bac06e85770cbe07a41568033287a0ffc1b286d90b96185c06686130c8a0ffc2c680730d9e4f1402180b7070e04dc0358e79010605843bf8f1520aa0de40c0d07d1ed50586041877f0f1602645848f0e819b00649064025802203742bb865f0bce1864204840d01c64c44066825b047a009434c85af02c21be400885770bce197c30c8409002e037400f8585002250f42f985cd056a15dc32f81e9055a00cc2b585e70daa1a5403986cf0086133c23e80c3023216340c08e79010618ec3bf41819d0e3bd423992551e95037600b81e10021005e1a88017003e1614008943d049e110c06e845d03021c9c32f819f0602485c2f985cd0bce4f3c39581b703ae16340d185b30342185c011849b037212e20d0ca8f152e1d6454c41818cbe03342d884de81bb005c22183510022) (q (ReplayFast.packedGroup 6 0x440708733297e054c86c810b80523f5a070cb8d0052114c7eb92570b120512054c0250cb21c7c01180110216004401180250e3e14ec32c80a901c217cc064801115ea1b1c39992452a761cb4a5f815319fe1a04345827f26e6006c10382271d26566c74284e31ca902a601286590e3e0044054410bab9e209440283b90aa62bd43998717297e054c00f80a681c3114c91f8825105644b44268083040e03840358329064a1d82070caf52a7652fc13f40a9acde52fc57a402580220b140128ff1015202240668fb9041234840708eac819b30cc01140a98022008c81c8d7b1b0608941cd966f0506093412881cd00ae3ee45bd81790359015eb378251049a08941cd828300f62f4496782f700ae491c462819d0e1a17c2012c023015200440668185004a042c03581af1a423a02085d16b0216051c6908db0828f042c0c28d211d1e09dc0a38e5f038b0524091828f02d5051e3828a5b08ee11e42638c23183e0bd408f857b0ffa178c2f2883b1032072c4308441028e3a92012c0251a423a6a066c011038a01ac7c680cd21963a020e2c10b1a420712085c53b0052113c4a48825225a02047a9942b041e404a054c53b0022042c0548d8329563a02054c011073659bca5f80a8835b30e417b8c49248d02a605484de8217008c1628011035a042c16b8f8c821714ec0088d83021607166198e70821708942f981051866564c0858c3906c23ec20d6c0111fbe30cc7d34023835a07140118fec838b07140f381ad00463f6400b8f8707463ba42638d8301ce01aa0f3c023035a005c7c38e7b1dd21da40e2c1ad004600447f841ad8022008c00b81e7035a3fdc32c855b1fb63e24775802908a63f9441383e9038a37e20d6c1ef004607d40d68ee483eb008c00b81e703de07d432c853b08a620943e58d830b7e01aa0fac1ad1f0507be0f380170046004462c84311fbe3bbc7c68c3503dd079e00b80230022079c7fb8f890cb2156c95c8e7c83cf008c00b81e703ea06b632c83a3035907de731923f005204747c2819b1e5107d60088f8d1dde00440fa8e8100523fa40cd94171e8907d662c81ef99d6061c6fe41e780463f6c29e801100463f7c32c8453105621ec011801103ea17848b740239a42008a0ebc04508b1037629c80bd8e0a1842011d16b0045024e29e82ba804b3e9c0d79008804700941d18023002e00440498089017a03747228ead1d52056626380e682831e2c44987e081cf05e42f082450412476a06ed5c7042a1e1485a80dd1612389206ec011042a038445092191e2d024e01283a30046004406e8dab1c8a3ab40498ea881bb004400b8023004a03740738e290ed23702073c02500460044112801701ba04141d180e71ad6033c78b40eda7e6213c23240e78022089400b80dd020a039c686967881cf0e8c6bc80cf1e3503761d18fb91bce3ed476c8093898e17849879162804b008c00b80110049008e00b801100460e241cd80dd01da0504023865903ae321c6d28dad08a61c1438f809281bb14f406e865908a620ac42680e71d0a3a5c3829518804700a400b80110046056407681410cb2011c0eb8c871b4a36b46d484530e0a1c7c26388251056208c41e884d103e0f9c27a875f0a1e11d43668489097d075e91a8823104e34340eb414198b205020d7c215161103b61d180ed0cb2011c7368be317be54ccaca83e5177905660118017044a056432c81af008e079c643845306ce208a0f3c6590052004491a8bbd104e154c30d871703ce391c7508ec107ce2d420f3d235104e1964014871f17022d6c76083e71c85075e72381c5808a3b0485341af8cb2011c71d8da11cda2f8c5ef8d5b176106b62f0953282b3005c0088c5901da05060238e4b1b62308c0c38eb281db011c73840238052005c008853d0046037432c8453104a20ac411883d109a1e2c40f80e71d0a369c7208bfb1d2e2fdc38284c7008a1c7c8c881a50ebe1d8404d850f028204fc18c82dd048e4a9a073c453104a44b4af6808281bb40fc8048e9b019b1c1430a4023802214f4066845310461e2c0118da71c82458c74d40238022005c29e80cd08a6209489688230f1651b401140cd844a004400b865918b240fc69d8f091c2e3a6c7d38045053a3d7c0939345019e082c4b18747130502f67da864d1cd5009674a8e111f423c0c90c903880473e9c76a91631bc5005e8658b99002e0334012822b08ba081c00887170046037407340238c2e081c00887170d521c54011861308920f9c12f806b15b62b54550862f017102a605e8558804b005c066845d002215dc9a98717035a0ce462880ed015214d421281590052009406ec3e701b903b62bb9353035a0ce462880110b06491c38b86fb0d520bb42128685073e2d8438a82cb06ee1a2c0d785c50b6203b40148463079e12b40dec53d15a106be840855b035e128c2d080250b9600a425b8a7d1fd906be1f3807315a106b601e80110b0615dc92393530e2e1bec26f86a9084a1c5434586ed18a206b42e285b101da137c0148463079e12b429e8558835b137c8408df10ab6156425b8073203905fe24a83ce82d3049c08940178b06005a07fc6ed067a1c5200bc0cd0442078c2bb9353002245ac0bf827b035a08f407f92650bf231441bc84af002e393475a8db3096a398200bc047002d03fe00880cd044215dc0bf81ad03c6) (ReplayFast.packedGroup 6 0x22201ac05300ea014c2fa8053032e0f7c22e80cb0cb600d497780710ab6036473e870108a6209441e81a508ea25f4a7284090b4e51d206cc65b033a3e24380885f023a03620cec21929b9065e06582e301960aec22e80cb04325702065c45d0196065c32a92d71fe1032e7f1805324863ba402583f508ba39ec7c3821919aa08cc01a92770f0e1dfc4ce87bf0f16572404d8ff1047a21fc0658541088618cc32587270b262162065cfed035e032c04441979f0e39ec93b8787133a587422e40cb87ea00d42418131083225f406182970aa6065c3674053833a0bec22e82f71fba14f46728233005e0c4c4038827089a2c0c5a183ff00a601441ab82dd02660bc4065816b0812103c1c04313805e0c4c1db42fb85ee06748a1845d0cb61c041ff82fb16fd0c4e23a8b43025e402a0d4cb1b0e322e2a0cec2f703520c4c014819d1fcd0c4e7c580291fce39fc22e92ef1fea14ec96b8b03257106a60d4831300660bdc0c082ba863300a477341a9835239dca2082f708ba196ca6e8029063e4bbc7eb41a985ee11741898e630abe00a473c92ef25ae39f4740853b035257aa189c2f70613574c22e42fd8426537202bc05708a50bde22e8fef1fb20bdc38082fd2a3652647c382072b190bf68a182f682fb05f479f85db090d0bde17e8fd91cf63fbc17b949e85fb39ec7f7821301120eec98984f11e7d0bee017812f01160d3c1a480c501820a94258886e85ef483400d901085e30e641c982d085df0474209934282e30534093817085530aa424242ed899a131c7b2409f8f2a027a175cdfb1fde14dc66f8ce30e5e3f740c384b5089e3e2c7a1882500722014ad783b685cb3fbc0148fe685c700a47c242dd825e0dbc59442d3935637f2165d445126e49da15fc3db026228cc01f848313b210241e084c3003616941e942bb805239e2157d3c31e790a96098817481574d0c0559010851f084c146c4c70a6e07e2144c02900d61664384885e850f48ec6924277a8121dfc4ff426da7e63d72132cf5f0756402206fc4c3098211bc06f42619c4617e46ee825b874a517212cc5ed08ea281a127c5d52a6508b61be87dc83f704c44ec402d80c200b20fcc12102d3160418d414b82960bf40b441f587ba3f520f7c64b0702441a0f4c027049d079e2048d90838b0f9c2cb85cf0b8e07342a98a52833b00cc0c0c1e900e1059e2f485eb108905168f9857508f60fcc36486c50b8d038635a80fe819348e401140a9841e15fa037d23b1ab9015e415882310f6207c1ea40258882016c38f853b1046038492b881f047a162486c851507ad008e01280230152015c0e280971fd9015e01180a9004a004402b80c9020e004475986590a7a0e8c2f0806f26610326011802501520324239853d028a19640494145820e00440b389488193008c01280a9028a4f0c04b83a11f11025e1cd809680af041c74b903f0cb2015c1d88107229e3a5a02bd03f0cb2041c74b8d2d0be603247ed8057033902a6012802301523db40c08d211d5106060c08473002206c482f41819b063aa408e8fed1b063aa4008905f1ada35a4b378057047a549c7da40a9802200940548473030207bc0fa86590a7a00440fa8d211cb613340f341f59a423aca0f7d03f0a7a3d6c38284cd023e13e413c883a830301fc7c084730e0a0602054c0250022360c0548e5b1d2e3acc29e84cd0cb2079e1d185e12661033608e923e815302a40a280250bc203340ce85e1175a082c2438f32833b3f6c7d1822504162a5a066c025019a3f6c2438f40815300940088ff7019a02a20a2c0250046004432c8ff7186602a629e94ab1f7d0096054814503f202a40a28fd9074600940ce95d10111067605481e7028a156c0ce80250046131c7ec8fe30e3e17846868e051006212443a85130c7204dc11e83b70772029c05084750aa6006c007858b248d05160ce82c5015200940118145074607bc0fa81fb055e49b20fdc089074607ec0fe85e1080e42d43fe41fb82324a2c1c241f5acde08f42f084c7051907be011802501520b140a281ef01120e8cae841ef8046009405482c503ea05120cec19d0152009401181e703de08b40fc916b186602242638d2103f50936686883a83f70e8c74f8dab1cd605e410481fa845b02a40f7864e83f717848ed8e050c5a0d520f7c19d004a0b1405480231b0607ec6068e7b044a59bc61c824d04a2343417b880303dd07ee01181e7033a0b14054802503ea409c7f18d0d1006131c7028811074637dc02483cb0c5a480c1448f8683eb59bc128824d047a089461c8c33098e0e8c68692031006328c17b81efabc60ee20f3c1e7033a0e8c01282c50152008c0f781f503f3348473d41f586c230cc9b98c39047a081c11391e11cd507be054864e83cf008c0f382c5035a156a0f3c19d00460094220805b0e3e131c1d185e10fca212428783e725e506b61b082251871067616280a9004a008c7ec814598663e84263814520560e940ce80892ba2348474a419d9b0659bc74a8147847a480a0a2c36128564dcc0f68c391eb208f41cb822701123b8c74a40e18882016c32c853b0e3e20ac411925710f6207c2c4916f07ae101426940a9804a196429d871f0046004405480e12b9e209440283b90aa62bd439986ef0e2e52fc0a98ae30c3643641038029129239e2070c023004a1c7c29d86590152))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec74b853700ea209441187cb0f16080c9f9919105e6395409b82c2817700a474994f71d3501d622580110fb23a62029c02928aa3a4a01ac04f006a014c7008de300ea385c09080cb27e101d610a844b002202ec70a4053806a013c0298075021a045cae3912d104a48d407c4117a4323bca086ced51f22033e09094ac80eb014c01a804f00ea00a4af680830f0e44b43b58825246a033c81940759f220484040912d104a22da029c035009e112c162807500a600447849009008a048494b81370cda00a422580112062411c29e80bd0046131406dc54122e9014e02980290302036c3b2902f2b8e1e1485a94f7207a228482240db805257bc93b912d104a53fc81994ff0bf253dc146904080a7112c7d380111f4a57bc0294075806a0b1406d4035809e00d46f180751b7a04343b48e16821b378c22580111c2a086405d40758052383c03a8e17285626846e88137023a1f7c2f095a8819f57cc9b940758052383c220805b0896004412a8e1521b249dc89688250cce165c32483d7236e14947094035809e00d4067807481f3486478540cf819e4864b0192351e15033e76a88df116d01d6014804f089601d47cf9031002240bc10c819680eb00d4027844b058a01d400882251a7634dc7848fa7073619b4022830d019e082c4b18083116a0d8c3bf8783047a08fc3c5877b04f602640e6806505b6062203ac22f01061dfc3c5807520863c1c69a81eb087e165c02292e729ee11541f88099003640f42f7841f026e045c136407580a6020c89688250efe1e2c3c3876b29fe519411e80750cce465c236841f1e1653dc22a904102964fcc7b04075810644b4412807480a7020c89688251f4a53fc7d44035809e0b1401a802900a608940388f9f005217841058083118e1e1c3bf82b30ed6064c81640718cda06b2029c22f010644b441292352a52411201ac2c50069014637f94c107520e9c96040358052112c0288011044a3e9c09880351ebe04741058a5e80a300a4143948308d600a401a8fa71ebe04c493b84cd023a22e44a9404f80e20b140278da701f23904022805100a63a6a028c2c500a103e6014804f1d263a141b0942b13420e741518e5506060c5407c84f104423a62027c04f1c0204840868e170d6e2094896869e821b380422580111c2a043414684f110a9013e0be8029009e078c0cd85770cda0ac415686fb034204840408519225a209491a903315fa41020d0cef322c61e2c689419b8336048405c8081233e3c1a0cdcef3154a1d92027c44b009e004465482b120120a5c37d81210a324d843f5404f80520604086804f205e065eae09032830300a469e90312012410c10d828d15fa40fa0bec02901b630cc0be902f017240020bec1e306c20e74151927481b700a4143846b2062402402d8441285642ec2e18f5e819744b441286b68177570470c40b98cae0e3a03ad4ff208d01c610e8ca080af19b40118e9c80ab39040228053848a026c3c588230d7901460148e93009f078c33381a0806b50ac0a4918b206100ce29e853720a900be8cc877f2949000e0178003006a4ad4339402f8c56000e01a804f00660144001802f2051000e0018e771fb200cc02880350ca60ad40f88f8280a3000c0288fd707d2000c0288fd7006a3f643298e7700aa4bbc906831f124a5372028c00300523f62019c0031fb200d401480711fad000e01983c3006a000c01992f70b5a16e40288672806701d4019805307fe00d422e80110ca602e40148e7925de39f471e8e81048a015a05cc2b5006a1174008865301724bbc2ad81f70ca64ae205cc31900523fa43b48f8480a700cc03a8e7b056a014c7c3403381720e8c01a8653006639fc014824e806702e401a8653017600cc0c080cb08b902ee05c80bb0e5e225476840bb806a194c01480bb1f0a4bbc13781f6817700d43298029112a3f9c0cb92ef0336208c7fa80771e8502e61ff8fef1cf6335401a8075000602e40be8f86817322547f7407583ba00d406d8653046600d422e80110ca602ec02a92ef0ab601d490681f680eb01ac10595c7017244b403a41dd9cf6036c774806b0022592c7f840db81b600d432981dd046708cc71e41dd83ba00cc0c0802928ae3f9a127ce7925ae4bbc740824f1cf9065e7f38bb125de3fd206dc03500d639ec7f782130ca60484384838f010e271c7f887870efe1e1420292d7133a203c85a831b09f63f8c22e853508ea065c06d8f86846700a42288e791046066c9778e51150241f473e41f180523f5c977838328d907769eb8bac832f157c30640578a76015a060c53d0ac102ee29e80290b1a5372038d2d70ce501465a1805125ee07c40ee83ff2b2221bc017807921a204bc16e80c124fe030c204840f01160d048ef847d059e15442ae8695017643ca027c04f0062525201ac071256a00d2038c071006a1174977802280eb209491a4071806a4ad401a801108ba01d403890cb00523fa473c865901950366b25806a819700a429e8093247e01ac08e82ae80e300d403a845d00463f8c01a89f500223fc41638ee90096432c73d809b0f1a44b4038808080eb00d4008845d019601d401486591fd1032e01a845d004601d42a0968a80eb00d422e802300ea39ec01a8f8713ea014e0298ee880eb0f0c01a405380221da47f8403580a6472401a82e480e304740908f3f2786) (q (ReplayFast.packedGroup 6 0x3a9c10680f681b700a406d865b0311036e01485db01b63a8433381e30a6214dca998a1f09665862052c44b002200a48e682c5014a3a8c60e8114814b01148e682c50149062606d8ea6814b00a42a081890a7a1c0432d8453104a208c481878b014a026409b957d022a39a40c9c5db041a1822052c0290312196c2a0844b002200a40c4853d0e02029438c8667171506267538c2d0229029629e845310461e2c052809a822f00b48e6844b058a00a408b805501764dfc7914117822e392c0c48119023a273c76641898d1e3c9a0c0c21b03f105f610e8cb6822f00a408b80cb02fa046408e89cf1d8905f6014868f1e29045e01482c50176390a08ac3db087e150424c91ab0b3a06d41c5410d839a32da072c0bb1d45036e33383dd0b2e15f40f185ca81970b1405dc43f07b62e1c3338597077a0fc422a408b89e23e4a02bc04f1de9015678980111e2100d6a7b817c805b0b1401a802d011601540838dd100ae385406581d31bc603e40034057820e015a02ac035005a022c05d8dd100aa385486581d31bc603e470040bb9b7a5a240928de32516385414587011c31022e0168035058a02ecb14808b0196039406d80f91a423e9207cc4cd0bc2582c104876b255e1f8a06dc5e10eca4a2c970800f1d164cf406d847281cb041c6908f5c8197432c10f888b03d634d420483ae8117178405d9629020e195c07280cb02320434266804f1f2203e40bc820d047a00dc8ed808b04d623d2086c5e11e5a3d241ac88672172519411e937321ee3d5c4568f5a8197032c266804f1f2205e410680f9047a51948ed87cf074a00243d88e91200103e69b990f7200255fc23940e58cae178405d9629020e483c08c80cb099a013c33d84730a6e039402d9001074a4cc2072c537099a222c2048ff32301036e29b80292a664004a2788e881973d24384890510da42d428186e8817702ecb1480cb1a423c1c7ae80db0ec9032eb1480bb0cae032c8b1878d0f16240c41189052c89032e0658ec281775a24092928b01f202ec783876503ae3e9205dc6572d120394022805322c6243405d40e58cae3b547798359133a20ac9898bb101c903e6092928b2d120e6ca3082230026024493790b1081a516c0888115026e0bcc07c81eb1a6a347a07cc65701ca131c5d8882510461f2c3c5963d0132530c76a40e59e0a01e47d140db899a17848b1878d0f5a1f9400492da817724147c84079808a014e10690a6805b00d422580531c2e004470a802d00af374402ad629009e3802016c2c5006a01540298e1700f25a2409280570cce00dc86880b308121034207945b022a42f432380e30b2e4b640164075881a543202bcbb701b5014e162803500aa014c02b80751e1202ec7af9629009e402205dc12501ca4024384803721a24c4c059840d207e461c94984c7026e23fc05d40e5824a51841118013012242c4206820d207e044446384c7026e02ee8f391fa80af00d422582c5002202ec0f58029205e10fc02b8f5d01ca1d94164811f05ea04bc53240e58896004401480e5205d015e2258011005240bc69a810d00ad02ee01a8053058a015405d8029022e060407c812f087e199c97383e7001e2e1c046845504a627820c0c667008a0e6c1118b2d04fd045e01481170cce01142ed8179041a00dc86880b3230e1024206840f026e54347ca901882fb10fc02b83e7170d045e09294610446036c00780911a4a1024282410d824a110c0a684d913da4e0c06d90bd241102ee05d8f05021a3c041d285db0e6e54ca086c10d1d86013c0728ef2821b311402b40db824a199c1cd822301220a0c173840d2b4902eea7b8f01074a199c05d8ec3099a3c2c29e865b1f3902ee2258011024a05347858ad30a8214f432d801328c206a202bc6670b2e10fc97384550036094c2f783f10c92107ca0c4053858a00d402b80550896014c08680111e0e3e94022821f2a365a244458b7500521d947ae840d023240bc17a8507026e036a029c05700a602ec0be821f2a365a245ba8119037603e6800804f1ead02eeae6962901763cb40278f908177087c445840f0886078c3338597187227848ae93cf037e545a029cfa72a365a24029405780aa03e40be81172d1202ec02b417d80523e7a07cc0f9022f112c08680111a123e92086cfa72196410a07cc5f300aa015c05d96891f46176c0728f910e1247bc39c953281cb0ff4a3040bbac5202ec7a48f2d1eb61c24108821f241e131c2ed88c702321f8441d85028197013c77940bb8bb602ec0278aed1de6087c9078045027a4ca40f18667094222f205dc04f08e5015e7d3903f1e12546c90796890a6e099408c8a631ebd01560838055263a4b9499e9031001e0e94a30883500e9015602a844b00ae01d40088d3508d501d6690904280af015c083862320620e94b14883480af041c1e29455207e3d7c29b80572906083427896292011015e08394551ebe26840e9822725164024072944f04122d2a02ac055074a015c64a846b1f4d015e08390cb2a36087c4458409081e015c41a904280af4c6c12a93da80ab01547d394551f3d015614381072196546c10f94832636014e8048f5f009f08442784035806a369c027805500523a4c9728e9708961af402980571d31014e0148e930cae009474e404f806a369c0278e6708963a6c0088e9900a6390411785db02f2) (ReplayFast.packedGroup 6 0x28424180f389960d82050c36107b62a8c1ed803f09064dfc1e085a30afa56ea02bd1cd00ad01be3b28edd01f23b2a02bc05700660b14079806f0cae028471f8709120a013c4368e39216a573472385030232273a050c019014103ce02b8033058a03cc07d8e490cda112c00c80c91c9903ee02283dd0032044c3368583022a11645f28e6d22c6059c07d878c822b160c5fa834d1cc9044e75891630f16208caf38bb081e7015c01980f30226083c10587650b063b4a089c083225a209491a937f1e4903ce2f082451152083c9bf876480df0f14037405780ae00cc16283c500de00640508e470cae2ec4412883d0eea083471d853108ea076c72640a18cae458c3c588230182114a037c6570baa084c8af89c12c2a1e1c3bf912d0e0e1bfc4ce887b0ed62094aa38cfd08a62ec41a3800b07520e9c0ff8c6f0fee206412088b110c21c942c8863480af00cc162801900ae01ba00cc3dd087a223424c8541170e017c00c815728461522037c07b00de3924758948d22c501be03d806f1e3e0454835406f97622094411912d0f16020c8b1820b08163b7202bc07b2bce1964329807b00ae081c1058fc50a6215f40f182cd2c3242040f3405781061dfc3c591631e4900ce8e6803280832e4c50680f28067010402b82c500de00cc05083a50cae1754a99867b08e60844b0a8eb48143010402b82c500de00cc1d285d50cae54cc33d80971cb6133406095048083015c162803300de010432b80a081e710bc32b85d50896181c1ac963481435a34217803b011a04648618223040e0fcc33d82ed2c4e0802020c2c50cf63a841f9865700823a1c3848905009e0844433886d1cae42e485a8149034a01e423a92c3022501061f98c050142044c020857d03c608741df9081049637c497540a1812e395c33d8ea11d4e05e410684c70a6e1c04ae4871f10ce21b485c881f216a4e3428980f30a0501be01980a100dd043e26c8b6d217a16ea050c0a107e619ec087842f0076503450d968d011a34143b2811908ea04fc7de80f91ee904fe29b84c7063a13dc313883a821f48e41a540aba46a292c3fe40a1a57619ec03d8eb1074a1784af3953280df00cc225867b00de0284751866d01923a9a050d40d14365a347d7876501f23d9a037d2bb00f63a8a019c06f0cf600a4019963880f3178486295f1047a0bcc05080a7003657fa02bc0ab021e00a403c8e432d1a4aec02b8ec480f300a403c811313f604e675381158c82458a089ce6921865a3495d82070117022c797410f81562a9410980292c2a3c52055c06f005202ac50d866d0b0605147218e6903ae3a1a055d1cd1d4501ee336814480df00a401f9239090641648dd853d0cb203347b34065805a019416280a500de01ec0558361239a50ac72f804f1d1e0a8409882f9018a129404740ab815647340c540aba39a3a941d285db038e54ca03dc06f00f647349bf8eb680f701bc0148ea51436415a037c07b021e01bc972937313420d84a15823d026e044c7bb8ee3042602ac23941138a6e131c2be83dd2586092c23a8f5304264eea037c029022600a429b84c70302404c10e806f1ed204743ef8519247e1dfc30085f724c501be03780be821f01ec087937306c250ac11e8c330afa3dec1258ee30ec9043e014858320ad01ee03d810f25ca4dcca15823d022e1e1c896876b104a46dca328fbe80f701ec08a805b08824b944d083dd07a204dc24481170efe207c09c937f20d104e629b87f2822f1f7c041820b1e6d045601480db81b6044e33d905280f700a403d942b0292415c21680db20a6111433c90f70392136400d82512a85036e01483cd1f61035e4828e52814b0b143114065805a473408b80a518b2035c0898e7100ca011416280291d4a309429884751d7614f432d8453104a208c41e878b03b6026406d8eb28227035c03280291d4a345475985371d761c0432d8453104a240c0c940d7a86a0194087804501ae00fc68a84832376044a06bc53d0cb61a3c0ce811d01ad044e836829d1efd043e0148fb10432570482d406580ca3adc0148ea5089619b4958800f249e032475d4065a86a019206dc1370031019606d937f00c903de22580c90bf1019606d8fc30416363c02282c501061dfc3c58099026e0064834806520dd006621e8541111a12648ba800f00322644b4840658a7a5374329804501061dfc3c5809922060db411e8d8d00c9036e014923920ad02968e680a5286a036c2258011005201140658d551aae3ebc82c86672132020c3bf878b2206026411e836d01ee4144032c1af027e1d941cd8179047e46c403240f7889600a400880cb2132020c3c290b520b214f4a6e8541060e150429e8029073603dc1b98f6681ef0e6c2a0817080cb020c3c1877b0f0e1efc032819105aa442a06dd435014a4734065844b00220b1407b8029008a426406d80832b820a7414687870efe3ecc6b28f6b0bf21dac3c58179024e02649c6813705e6044c087840d09ba004c96440f78886032c22580110052011416290990106570433383f30f0e1dfc7d98d651abe358c3b5878b0bb605e4a328099271a08f409b82f3084604547b581cf099a04e41cd80f7233104562a084d91602533411c945881ef275416c891081cb0474a1340dbaba64152052c44b002200a48e682c5014a039406d82c5018200a42ed80bb1cd2))) (q (ReplayFast.packedGroup 6 0x112c0088db9006637ec6fc8bb320fa522a02ec62500520b4c6fa4041889600446d193131bf601e46fc4015800e00b46f991cd002900ce1628029003237d200ac007005a37f46f98da3006601746fd80151b9a047401481131bea14dc04c4015806600a46fa8441002a016c020405d800e00b402e8df28133537c6fc405d80524dfc6fa40339b4637f46dc8033154a37ea019c0291bea00cc68a8df8806710b426380291bea36e46fe825f048a233490182cd1bbd00b6003802d0066042c02e844b0022453202ec0291cf2112c0088fe70172112c0088fe726263f945d9812b051100ce01680070216001c016803300ba00a40838f3d23263f9c95d90c300d6081c278405d805239e47f48d1100b900ce01680070066042c04c844b002200a466682c5237a00a47f38fe517662ec441283f313f6240c83d8f850aa62d7a04cc033005a001c0148ee71fd201148c98fe713f6014c7c24033800e00b4225810b005239e401980111fce026498980b981723cf204cc0291fca34440664033805239e47738fe900664c4c02ec1151e7900ce0148e79008a3f9414e8d111e7900b601694f5006500b6019802d000e01749728fdb098e14dc7ef844100b6112c04c83171fba17548c0871f08b902660838f3b1b06432c03580f91f0501760168007006601749728fda80bb00b400380330a6e39dc7ef805d1e7604745ca923e80bb110402d9279029214dc73b8cc5058a0e34059805d06f61424a558f82806700b4003816529ee3b940b6844b00223f7421f80451fb62ecc2638bb110461e2c04c813727b204942cb83e725ce47fc00d84890222107c019416d9cee112c0088fdd29ee01e47ed4165805a001c7ef8cc5058a2bf40038fdb1dca117407d863c822b153c3ef40bf82464764161816d02d61054139927d018a003c254402d800e00b44d581f480bf11743808b77023a3d0a020c38d03c2070ca29402d800e473401640338a6e2ec40208822805b112c019805f0022033401682c50032112c00880be805b112c008802d019b14dc03281151dda3afc5d980cc822b0194022829d00f23d0a032ce3d1ca239fc9f98bb32919017e019937f00ca017c1628019017f3fd47a080b9823a225a032c02d00bf14dc02f937f0ff62ec491f8823023a1e2c75f91631e89017e71e8e5127e61e2c4118bb126fe1fea019c44b0066004402f802d1a2a0c247fa405f887e112c00882c50a6e131c03280b9008a20041ee899f0b2e017c5c38489077a01040d18823091d02e6776807997660452032c4c70a6e10fc2258011058a2fb471e8e7f008a2ecc5d88823133e165c1de848900831e2c40f809b0a1e08f4a844033858a4dfc019802d00323fd47758aa51fed00ce1628537098e0f7401987fb08a648fc4128119225a020c12f90ed059a09c4204840d170e08b2019c44b1d0239fc32b95050ce623d2016c2c5003239f2003c02d0066019402080790052286c70f90c30446001c103968d09e2374a03cc02900f102166d28d9f009e36ba03cc041058a188c03c40518e0e014203ccda90082388403c8dd300820b14042839b0172387c05f8de5043a059429b867b1c39059610985d50cae0c3408e818912c624644b889c702ca1c044968999121106262669504817f175432b811d0432501c4e340b9810a17842c1811d1bca082c04387870ed6431411e9670810b06c47014079812e38846d48e0300f202e470f40799b52380c0908e210292083c04287870ed601e42c18de4808302fc02080292d1a374c0c492bb1c0506262258011009e387a020c029017e38846df8a1b281a430c70f8de5040e088c1228040817f00a40e8844b017e004470f81710312196c71141898896004417e8e1e817f05c40c49239005202fc6df4189805238820bdc2e904164b4a0b8c0291b51032e122916e817f2a9470f4065805a473403240a1842646a48e74069995a01a2032c2c5005a00cc050806480d336bc3b28dd90522178410782f5255e4ab2032c2c500ca01a405d80cb257602fc70540cb9c0e38ca05fd68d009e376a034c2c500ca02fc05d806911fa38ca05fc2c500ca032c05d80be822b4ec45d840bf82e201a46e38e33022a2f345d88825104644b403b92771bb602fc6f640cb80ca032c6d8417182f60064034817082f702ec7054171817605c202bce2d00ae37620b8cdb11c660a3c7174069889600446e3807b089600446d880690ca600642258011019238da034c44b0022382c09080691bb6015c08a406988960044705812100d2045600c8e2e80d30c7409180b308ea272a032c065257601941628e0700325a340348dbb1b8636d46e28709023e195c42f4069ad1a32b401d842f2186081c10f808d0232045429b80690cae1d946ec80f91bd504562398e2d09e2375a034c45304b220942a987cb2bd637ac08a8069063904562df847280cb019408a416782f61872032c06507b64a1420582bf0a6a059c6e282cb1b6d059e55281458ed237aa09fc5d5048a08340bc91db000a406208ac2c500ca367403d8daf0cae045400c8dac822b2ec441180fb8f160914a5382b280cb019468880fb01720a4408985371a2a11ca089c657247d03ee32b8da51b3e1c2408f885f1a2a36b2032cd1126fe37146d787651bb2532c02b8d151c59015ea0488ca806700b48e6802d00ca015c01982c50143) (q (ReplayFast.packedGroup 6 0x1a54150870d06b6443a02fc01500be2fb4162802915fa39e2039c91301a651c202fc541002a117400383b3089614f4039843311ce022c20d854101624c4c09882a914da1c4402f8ae881631174378806a8117112c3398b0315c901ce29e80070a8200542278825225a201404083b70772046409084750aa601ac56e8a8728be0a92033c137017d0156268939c802b015400383a3089600a404580150022462ca2a919b1aaa355c09b8043263a414429b84c7236e20944118827100a057c3f2881f0ef60edc2f1851100ce11e423b881d01aa20dc2484015858a001c00a8055011619ec03980b10052348482b40b19a4200a4704905080e7005469082c5002a0154045962906c20e7402d89a126e6110408383030eca4e3c097826b02ea1c6403983010556047c7be40af8cda347a045c055058a188c00a9629002a34241628007002a015433d8107074604bcaac847301163ddca9b8f32811700a41d18573023e414c1f38a6880df165c03081aa80ab01bc00382c5011602bc22580290c4a015400880b129ee3c7a058c44b002200a431280550b2e199c21f8c57074646dc41293b708aa174c1f840af811601bc00a8007058a00dc8688d0928c200a4057840f0812199c18740af9dae100c77a4097881e1024333859713c2191c13481750a3e05aa045c06f002a001c0458037089600448688d09025e51842048097076e11d405780c3018a006c05887190a0a29ac29a84ab24c2167c09b8e7502d502be04b83b708ea00a46aa8d571f5e061c82885410e3229aa045c00700de005401b802921a24e3c684812f28c2081c04b83b90fa2154c39e808b015e325c7d68c99102902be333840f0812165c4f0864704ce09a485e955b01de4acc191408b805202bca7b808a815f4d3409b91912cea1e3204bc807100a209c429406f802a001c04b806f015e34849c78d09040e03447048f1e81a354dc11a406f80de02be0578d211e4502be6849629105d01be1d18d21271e34249899629040e01bca8085731d79025e00a800701a2036c684809718b234846c69069030e3f0a04bcd09012e348402283a3194e3ef4655937b015e56541f2953281b7030462c8d0901b603047df8cb11029036e2af87d126f6226c11187c881a3036c0688d210052415c2a083e7037a41ba06dcd0901a2025c69080291f5e033432c8fc481a303040688d0900523ec43e280cc81a31f4440188070f16209c677919081830e8c2ea865726123d54aca8bbd297a209441584e7120621ecad1954721cd025e0228326802b001c1628097002a188c0234015800e025c00a931d29ea00a422580111d42131c8db88252aae3a8a00ac097000e005401482c50182390c6018bff1d42032e8db81871ab503062cb843f0cce0e8c01a83e702fe2e1c22a83f10182174c516844f0daa20940e28320802b00a422580970022001c33394f71c8600546018bff0a823a9c29e865b0e020c2c5de9471171639a42a981cd2b621c6204bc0d10196001c16280eb012e03cc0148c3301b630cc972942b00e2268408b8f53026e1e1c3bf912d0ed6422c41291b708e602a47bb40f38cda0ecc22580f30cf6008c06b802905da042c08e8f6a82170e8c68d40f38cda30cc1d9844b25ca50ac1b08071004630e410389490a6e11cc7bc802d1f81025e04b802920ae4b94a1590691ea23dea04bc02901e619ec82891b7104a44b404087df02423d9c04b876481e74b94a15810b104a44b44028081076e11d407994ca821746dc91a906a81d7034401480eb1d4a4b947598537098e46dc411881f2a7903ae0688007019603ac619800700520ecc22582c50cda19ec0118ea706c24dcc1f38c3903da1b6411e82070ba221a473940eb9d6e00a475192e51c123ac2068c007008e034462c80cb000e0b147258eb7022a39c472580291d4a112c085865301d6005a08ac0291d4a308c612818715fa3aca068c00701a2011c01481391c85034600380470196034400340eb8442078c1b4924e81a30ecc22582c502260344724866d00463932068c0450746003432c8eb5015f131c8db81411045003602283a308a22ef4aca9471122652f4412882308f211dc16f878b2466464404d800d06da034412380eb0f3e444405784b51825044e21e83e7170e2bf2066d59508ea2292065c0070196033402683a300523a942b98e5701af025c54440cd809a0e8c0148ea517fe300c721865726122ef4aca88251eaa439c48196248197032c00382c5019a035c02685db00b60e8c9278eb326ee46da06bc04d0746195c9848bbd104a154c481857328560d8412580d6819b001c02680cb019a392caf4810b9846307c0c28d5b08a10336003804d01960e8c2ea865726122ef4aca88251046209c2a9847512061dec2b9810b26920332085c6570baa081c10e96152bba1822066c3a3249e46bcad38e5a8197001c02680cb00523a94a9b8e688197001c065804d019a39c42af937b2ac903361d195370ae650ac72740cb800e01340658c1f1846392c1248e7081970e8ca9b85d50cae4c2471d8bdf17c62ef4aca882521ce240ca8a40b9a4323e0a04cc6d906e100b601695fa80f30514719405d8bc2032a020c74d0f1900ce3368022805b425cb05401580523a8a003c007005a37cc00a842f005228cc6fa4015805a001c00a8df300ba368c0208dcd023a) (ReplayFast.packedGroup 6 0x3460038fba819b001c6f340cb800e39aa061c0071f7103060038e94817f001c73d40bd800e3032058c0071e3502be0038f168157001c76c408b800e3132042c007189501e60038f0c80e7001c6e04071800e3912037c0071e31019e0038f1c80cb001c774405f8a824e7a02bd0b925e1001e225800700a345ac00140299c1a000a012d2770f0e1dac4ce877f0432176c0bc8735271a4664305824300a1005617a8abc801b028c0079582800f015c00a9629004a015c00a800d000e0b140b88047074619ec0148067098e14dc02f8ba11b5e04c4a828db12336022c807405f8a6e131c1cd804d0c4638cc098816b026e38d43b79234805308941cd813102d6053c0a98029177602ba012c057002a58a402b8015001a001c1628025006a01941d1806f1b6236bc02f85d50cae54cc033406fa85601346e293c300f101961d9844b00ca017c039406588960eccae6942b00de4f0c0198084804b00540068007004a53dca2a844b00220e8c03380651b3e36746d785db25ce010c99440658022019ca2a804d1b8a376427e829c804b015c00a800d000e0b14032802506c201c44ca821d03be0a7c52e4071a5ca01c4033409782620a8493d84a5018901c68db937b104a157c89682571b5d01961628007001a005402b807100c900961d18047004a36c42b98dae8117006c007939080cb112c0898064810b37bc3b48e3680df00cc6e440679b5a013471640658766011c03940178cda005a02bc015001a001c1d1844b00ce015c032876500de35f423980851b9e5a246f0855f2332219c6c38b5e810b1c4c1d1813d006e4e3c684812f040e37842af85db2332208443387bb10061ed430588af258e13cc95f406f801a019403793131b9d01be00a800d00ae019426680070746019c3b29199100634243e88de080cb015c0338015001a001c032808501161c240374093874602362ed9199114d01be08381252d1200dc9c790d1040e1024206840f18a20df4a2d82f3217a0c143458093012e01bc0468dec812f568c6868866812737a4046c55f033d022e0839689074638b46f58dc5098e039c7199689020e049401b90d1081210342078c5106fa516c85e83050d1601be33380e30c8e060c0374085810a1c2465683a3271e3424103804f1b96176c8cc855f114d02166568e2d1bb214dc08f8bc717924e3c097820705ea4b542bd847908ee17942f188890f3e1c6471a80e90e0a2bfa032c05700ca04940a68a9515a6004c04690bd0a8229fa032c01500ae019c006800700ca0214384938f1a12434409782070c52022c971804f1b95022e32d809704c102169c78d09040e585404540659bb2047c09782f50a8243ec1818a6480af019c00a800d000e0b14034805700ca02146d68537098e36bc1d180292a0a36a401a8db0810b01347168537098e02f471a405f8052017a034cb831b49015e003800d002a019c162809300d2021402694cb00ae3712034c00d00ce0214003800d002a019c1628093009a01a43118e3280d300340038015009a01a2049c67b008e0212033cd2100cd022e6ee80f91bdd019e00382c5001a0054049808b008e019a045ca890115024e0458065821e0192045c44b0022022c0498da51b62367c6d6811f015636ca049c08b012611cc22580111c160e8c2f095330ca603da049c08b089600440498e2f041e2c2471b4093874606c4ae88dd68117112c008808b1b4a36c46cf811f099a29c46d9408b8cf6011a039c66d004636ca033cdad089600447048db080cb00a4023805fab9a36a2012c0471b3d005600680151bf600946fc8bb32ad6001a012c00d005237d401295cd1b99009600680291bea001c1d1857329ee37f200ac00d000e0e8c22580111bfa00546fc85e1172a54ca00ac00d005200946fa400d80be003400a800700e6024c5d98451104a201401b812f00ce022c99a80648127001c1d9844b05d63fd2032c0651e82318463280ca80cb011425a8cd719b601947fa408b8766112c03680291dce1cbc5d9959508ea402c973406780ce022c049932f08ea1fecaca40939e8603047a2408b874612d42668ff71eaa3fd2033c44b00da0ecc0338eef0e5e566499740739a42003202fc015000e112c014805f00da01cca7b8fe71dce00a40228cc719964c4c0328f3c80e7112c036802900e63f9c77380c11fd101ce3fd80cc80cf112c03683b307461cbc19985731d7d019622e865b0bae53fa02fc05f002a112c0088029004a3fa202fc015001a00a402f90cb1b064c4c7c2806b01f23cf202fc015000e2e540664025858a044a006c015000e112c22e805f0ab601cc73e800d00da019471e802924c2019c73c400d802a117400383b3089617cc00880231d02194c91a8e7d0052003473c80251c7901ce00a844b08ba017c2ad800700e6113c9c483b30746112c4a4844f104a208c413912d100a1e2c3bd8081077213a43f285fb0e5e338c66f8ec1272901ce0038029002a112c22e805f0ab60ecc1d180110046041432989492b2a024c2278391247e081c23a847908ee01ac41288230232047427984e9268a1e2c3f2808b01620f9c7738ccb00e502c62a585f315b62b6435f86e10e1e19f440c87ef10ae48f42b28ab9031e03fc557408b889600440458fe91a1a3f92045c2c5088248ec02d8281137a127424a859b0b2a0bc415480c52176)))) (q (q (ReplayFast.packedGroup 6 0x2344207802702a210e40188093299602043bf90031fcd024e09681510062084c2a280830efe06ac10980830efe0fe4468840f0872400a03bc3f90a8a2344207840d087204d44bc809318a1009e162812d07f215145d481510062009c05980df1fba5104041877f0f16038c7ab80772059038e04a93d92601037e03f83312022006c17f813101061dfc3c580e31fad009e09683f90a8a2344207806302a210e401880b3004e22ec3bf878b2006387c7b393f320a1009e018812d02a202cc1fc854511a2103c0318439012a009c0c180df0efe06ae79e80771fc9037e9e680de830700c402580df20061dfa06fd2771e520a747c4402787f21514468840f124e04c421c803d054e55a48088475004e037c8af8783100e0ed42a986310b1d038e9809093026e08f40b790db05e102ce1fc854511a2103c2068439016649bc09a960d0127024c4c580e282a352cc096c151036a00c403f81510306150436f9313025a001c040877f03560a140e141ab8e32022403f82130e1208da096c03100fe05d4098803d0ad62a7c096418382a206d4018815108ba060c0dd808904262c240b841838062054422e817d02eb05d40dd417d80624f0cab484751a0606fc0b2853910b905d644a80d282a300c404a80470336065c2ed915f0efe22b413881928063497401841358246516a049c3f917520b4436c92b7228900c6018809302a200440dd81352626523c089815b8112045c12d80f2826b06d400881bb026a000c98980e9008a0e8c08b80fd01a504d6097948f0a8251cc17f8135081a27a41fb81b682a3024c05f412d816a004409882a9054e1a5421991410835024e018854108860b14049812f271e434487d927b02ea103c4f481512a2e09d40f4409380624c4c00880c103ae073c04980cb0abe04b41438088825b024c06580bd0022075c06082c5006202d42218131055228b4089866701ee400c391409380624c4c0e780bd0022075c2a0823900c30b14098839b05fe05f40b78157259d00c60188061036a024c00881bb0746000c0748171008a09a2049c011265e11d40498089025a06fc26381bd0a721c14420412d81260e8c044932f08ea05c42ed8709098e0f1c9924093a65e11d400893c30376034c45788030746176c8d7817080c302fc018c0110062066c06081931a1200dc9c790d101b65184103840d0112064438485db02f2131c1328539265e314423a82f309ea33b41014031802202540188d09006e04bc9c79461040e022438c8061012606fc0b281bd027a047c17a8705160e0c0c58840938e1207f4140855f0125018601b9461025e43442068d09058a1234628837d28b60b0415e927b060a09fc3458183035600d4030403187460044096803103de01140e7801103ae06cc0d24031834a073c2688011006245f407b825500961e3490e412d834a02f4008812d03de00440eb815b01121c241d182c50512032c2af82170cce00d407b954b0fa2174c401878b200608c48c84289898e00440eb803d237611d42ed93250a7207220adc0b30022075c16290110196176c01a80f70fa222b4401412d8246056c09695751b09073613280888287154c0e68142850f1c24141c2f5033d0a06027815284ff519c997427b8746470a0f9c48903e509ceac4801084e353dc0cb83a50a82110c8cc84c5277d09be73b94b3018109b6a598e76849f0e94017422d8cd2117a114d4b3038d07563328d6080a3018c0284167885650ca03ec0b3024601f43378221007a093c116945b03aa059a086c20f0ffd040e0978229020620343be810d279509a60d9811682ef05dc0014267a8c208e2132c04f02d90986213965a846f08dc54d40a9826e02a212cc00301d1095e2ed963a82d3131c044800702d104ee3329651081e10e42cb813b296908ae1158cb684ab555c0eb42538ed23e22128d21901a9059e13e828306ea059a127c4db09ba15bc9a9424980060672123ce191c0222844218d4c845f157c45782172a91089e09b813e83df08bc0e841e988da07ba07ec20d01f902a608d80a8816f135405b4021804207a2084c2270211090e330801084830fcc42c422d824608b211fcee3011108e60278088846b04840444233823a021a117c1c7009a0672113c4290021087e21c8010842b0fbc2ba8b3c800f001c1c2402b800e00aa0fec00703f9082600382c68403001c1ec41ff800e4f520fcc00718e907de0038c7083eb001c6bc41f1800e2efa0f6c00720c5079e0038bc283c3001c63b4089800e02220efc007181107760038eac83af001c75541d3800e35da0e8c0071b55073e0038e588393001c75741c7800e389a0e2c0071f6d070e003904a837f001c82e41bd800e41920ddc0071fdd06d60038fd8835f001c7f841ad800e334a0d4c007199d06960038ea88347001c83041a1800e38920cec0071c21066e0039036832f001c8154193800e40d20c8c0072075063e0038f028317001c81c4189800e417a0c3c0071c5105fe003906682e3001c7f6416d800e3d620b5c0071d8d05960038f6e82bf001c7b84153800e3cc20a7c0071ed905160038f728283001c6ea4139800e3d8a08bc0071e7d0456003904c821f001c824410b800e386a07fc0071f5503de0038e9e81e7001c7f140ef800e413a075c0071c5503a60038df681b7001c7d040d5800e3ed2069c0071f0d) (q (ReplayFast.packedGroup 6 0x302030c051291209b2028c0d900a201a45868051019e03740a081e7017201a40d880e9011204c41cd854102de018409b87ed0199033e06780e100a201a498981e10a8202e412292192b86054c10780610111033e06780b881c302e406e80cf022d0376028931300d1036606c80dd03760384071948703d5038e07080dd00a201a40be8fdc81c30a4c06e80511bf6037466f8ce300a201a498981131e8606047f340dd8172037455280510451037606c94b3017201440349313019e059206ccaa5017300840288069017210dc06c94870a7e385c6fe88ed009a38ca06cc0d9017252cca438fde81b303640288069017214fc1f1805100d202e41f091ab0a7e126426085a5071611d408985b11b164844a5b8cae81b302e4a598fe900a201a498981d919d606047a240bb804206ba05cc02100a2061c0ec81d303ea01a4989815f0302044c08a40b58362022204fc245013e0ba203ec213037501a606e8aa50176521c03e806901ba02d47fa812d1fb902d6a5980ba80fb02eca4380dd00fa02d406c80b901c2048423993c304a5038666d8105047601a206cc2b700f902e603e8069025a037205ac2b7016a036406e40b581c201a406e80b5025a3d0205ac225017619bc03480b5179e08f40b0407d81c202ec06e807d1e76471cb258f4880fb01a406e91a500d20374a56807d278602ec03480dd238e02e203ed5ed058a33ec10780bb01ba189404a807d00d502ee07d80bb00d20374071921902a5038ea0b80e281f7038c05d806901ba01fc07d8483295a55a400340fba82e04b40b640e38176053c070c06901ba033e8cf87de817701a406e80bb019e061412840cf8176033c04493c301a9033e03480cf01b902ee06e80bb0112048407d80808177037403493c31a22486409680da813b131c89e406980d2068406e809d027a05043b4964b02a2033204ecaa5038e1784122809d0fda1e54066858304f60672034c0691bf201a405d8e1d01c238b41f0809880d3038c1d180bb01ba15140348df505f2574470140698a8a038407183a301ba01fc8d68dfb05f2574403440e381ba2a9405d94871c2a383c1f080991be5038655280dc817702eca598dfb01ba52cc1d285d51bf2131c3f293568177050c3c6912d100a02eca59808101060464103854507f219ac22b8415248e23142a983b508ea03140708c5101c502eea4380ba82874bb406e412d8bc200c48b140dd825a008406e818b02ea050a0a8d3c30111050e0a881ec81bb04b406e8021031a060c0a181ab03523dec0268f4483530374010812d031a060c0a181ab035a15140d48081024206cc02692771f1906ce3b282f91ff506b606e8021025a06340c1814303564f0c0d4808102422e0c03541a9824606a20d5c4c720863d7c0d58fa7007a4f0c8dd900908ea048459b41ab824649dc0d4c77f0f16427c8c84143a35a00840a194b31fd1050e06e8045031a04b401081d9035206ac0d68c7f047604647a98425028608aa0d6c095008e0764675823b2786119a0d5c0951a7a34e47af807d1fbd06a60d494b31fbd06a604a81a9008e3d120d4c1d9035232c42a2823b02423e6c17c8f8c8353497c8c881370a8a048c1fc919d082a4d720c1c0210305063606e8021008a0a740c1d4b31fed06063ef87830ef61dfc3c58ffc825b03740108045025a0a74a438188825b3444a43815e81bb00840c38e2f0a8a131c6fe82f9025a037471b40fb81f61dfa0bec42707da19c20bbc65522dd05d60d781698cda008c0bf4151809a06ba013c027031504ee7ff8472826b025412f412d8042382a05dd4b31be502d6337966e813319bca6d4077834e21d2020c1ed02ca071426682f5144e582a01fc2e90385009608f81e48043009c010854504c100860138025002200840df812d002200840b2802702ee0fcc0e380452ca60a740eb4021804e0084012c4830a82063401f94d507e6026443f84bb0936120c01f94d50a82063405a844307e64a6450e84c3081a15e42da83f70e4e148a010c04100fe04b40138025000e01dc05d81fd0112060429a8483007e287401080990ce902ee0128041011204b413b8089043601fc19b816880ef50d40134025808204b401381fb004a084c03b81fd023a008600d848307e620040d180210e0212ec29a942680ef009409e82ef00810096013840b061a010409681f903ee054c0fe962f0049010602091cd004d010605f802704c601042a0844307e6199c36f803f09064a6450e887f081a130c14c8076811b08340464041804e098c05d83f302ee04b424196530a62073c0d281d101ee4f7c06593f3074a0102096cd11004d02ce2ed9304806b176c9aa40318f2a09ea013c02729ee0254018812d004d00c605981b50166064c018807f004e02cc0088135008a0b1401a829d02d904d606f82488167009ca7b802701660254096c3e10a8a08b409d40e39bf2505c6e640b3802202cc15b803081bf45fc0f74027804e199401380df0cce06d206fc0270cca037c01880270486194c0e180ef0e02095a06fc0270cca00c401382430cce037c98981ad035206ec12c8117112a220a06fc0270486199c059c031035a06a412c845d02ea08ec0be82348007018c0014093809e3742013c273025a075401340778db216948ad4027825a0fe42a288d1081a009c09181c100ed009e09683f90a8a) (ReplayFast.packedGroup 6 0x5ac1798075219d005e000801700e600840ce806d03de000400b81c700e600840ce806d004e157c06e40278002071c039819d00da07bc01b8d0928c2041c0668089050e050200bc00100e607c401380170341009e01080e901d613fc0194025aba20222010c0210002068407491cd03a20cac263807303e234440a08025021651540478361030e025c05a4025804a093c0e340258022160c9bf8187019a05ec0854021800207c403980178cf603a2005c43b02aa43dc58f825d2a9a017a002c55f2a9222ba001c5d50e120092000c017004e0004a59800308ba1c04215835d0ca6059c020802100523fdc7f28245000a13347a09007024a00ec01c80911fb63e241038c9c800b0e948028035001620ec103800480530004a5980210bb6000c22e87010a8a0d7432981670082131c0148fe9074a22b401a883b040e0844002402988ba14e426387010e3e00a40214027800600040b38041004252cc1ae8ffb1fea3f9c329845d098e0e940214017ad260002002c42b01220464099813a80070004031800500a2368c00b80511cee0114001805100c217540138e7d04f61e5488e4003800601440028e7e802f005c0008545000601441f694d91cfd005e00b805100420004b328e80802f009c000894d00a2001473c8005002e131c00083a50dba1f4c02891292d2a398a014ca2f0e2e28a200bc00100a252cc73e4003804200140288003002e39f2001c0010a8a0014001802b09fe00a402880951b46117438f853907f24d7420a80ed1ca209140a5825f0e662d8a015c00508ba14e426380050002014403585450e0a521c73b802b09ea13e423a8119148e2a02015c24d005300140288e80802f2c340004005a9660006000805100d2009c0d28005027a131c00b809f01ed005e0288001017e01a40288001002e009c0d28005027a00a43c8884b013a0722014d3f3243a00a406f401780a2000401381a5000a01a412285e126fe02e406040058002014401381a500d20014065802b047a005c0eb804f018214c423a81c903b6211c018404f80d2175411e80510002009c0d284c707461f8c43d81c9006317540bb400b8e120844482803510ce002c02b4017804e025400b803080871784ab6805c806300ac0108134805701a4015824500a200040eb80bf006245ac88181d0806301a42ea80510002009c0d2879310f6072412281768057014400080bf03c60884336827c800b000402881cf00a2000401381a5098e01a412285e102f200ac0448127000a081c10680bf03ae0724018805d10ea21dc3e5884b040a02741798137299d00c605e81df0ca648ac01140058bc209148ed8005006100a60288043008a00a40e840318bc20914460402b80d216fc3b58793000209140288027034a131ca5380e68003013c1d18031005600040348d212c52009c0448159037d013e0158d21239a066a018c02b0002348468481c48057000407080410e12013c018802b00d217549c7820700a6131c8d7802510ce57240684053a4160352027c0310056000403491cd2c52036c044804101ce131c0c940319a120002015c00107464734015951b2d120732015c3a300d200048e680410802025406d802b044604cca30809100261034018816d03fe04fa018c227022100ae03491cd0746036c200808921a210341328227268d00961d191e501b1000603480950412013c0dd80271b0605c40448031022e00ac08f802500022372018c0690bc202541048030809f01a42f080950412013c018d31304b234440b88045036a00c404d404f80d2045c027808904b20104022817100a609a406983a308c206d205cc031251101a60108069017207b2034c02100d2062426380e30186033c0af805103ba176c0bc820d017603c4479822303160e8c2af91db016608f432993a481e3176c01080e30186033c0af805103ba0224384968d03164cbc23a822e81c702ec01080cf02be0144b4481dc819f008402881dd006e033c0f682670175033e01080b980a234840ee40698042014406781dc809757240e44027808201a402880272626073a013c05100d2010401380e303a24bbc07b804b0171038e0348041004e011405cc02100a207741d182450bc24c7c8f640419a42010403480b92626045a05cc069008206ec013800301d203c405c82930226040c0ad40b9819e01a402081bb0baa009c1d180d32626045c26694a28083033c03480270a82008405c80411a123484b14815302ca589c905404180d20104070d629011101062a0804106d5036610b95528083047c18680210a8202e4067802700d20e7406c84751a1204bc9c78d2121f60314a23813725ea13b4020855f0501036608f84cd074603641db40dd9a12033206cc80310121f8485a85d509f61c1469081bc819f01a401080cf035d02e60a68125152a02e41bf8a7e819f4c4c690962902be08e40f640699366009c2a08051296601a458683f91cfe17540678e792ae20e8c266931f102e204440393a303e60eda067c0270526044a034d4b300c301440108e80804f009cb4e8027239a01440309435019501868e6805103be006407b802103ba2ad48e680512472075a013c0610a82009c02890fb0181009e0308069058a15044f4813702ae05340b68027032e12641f394232b55009e266809f004d02e609293a7025101a6028806121a2))) (q (ReplayFast.packedGroup 6 0x6e69081c90cda002c06440198c9a062200bc00109625a0a009c0d700010016000820f00410006000925d0056009c002801323ae006a009c12f000b0014037800b00ae14e4000801100661c0400c4005800a344403940058016015c00080110066001440490b503b611d49978039009a009a002c005083a013a002c00100221f440194001802e001401c80010026007c01494b300e60204090811d011204ac03740298072004c00f8787133a52ccb0f802a803f009ca43805e802701340098026800300a4000923900e60004014801f0cda009a00fc001076600a401a84ff004600aa000c02907f2510c01483f90132005c0028039005200d4263803b0cd600049238577010a10d426380830efe1e2468680448003131c0208475086a10541fc80010cd6081c041877f0f0a42d4023801f0df613e495e8d0d0242046402840478f06201c3c48553008d01460388063018a0cec62840478772131c0224041886a105c1fc80010cd610a45858041040e020c3c187850f12201c85a84f50df618642a983b5008b0ba40284041882e491c30f85530df613d441f8807076a017a01dc3f9000219ac01c8575042a11d4a74801f248e1bec103831109e9000629a800126b900d6014800b00ae0fe404c805c805301e4a598032800b005ca448004802f019ca598064801f010400b8035001e00a4006c43b008a22ac0a48123001a403a014c0351755003e01a80291bf6005ca43800f0522002c656803b074600ba022c43b071a0a540a49268808300d403a400f801e368c01ad4b3002d00a600b94b300ea276c0744021810e3b8c3c3877f047a1dac84580a9014d003ea4480168017002c586800e8017002c0078021291200e2010c0210016003c0098078804352cc0074019899a039401c400f8016009c005800f262601ba007c021099a002c0078039023a011400c92390082093c01940218016003c01c80730016011a007c00b001e473400dc07300d200cc6849629009e02242af8020801f009c005c48b0036003c005401b801e0554222801b09162c7c88c90f6803b1c0401a401b801e05542a0852d0932057424589f5002e122408b81af01e6133415c85d8801f0b142a0801b0e4e0554abe800f267a02dc00e401b82aa55f4007933d2462135c26a801c801f4c7400780110051003e007840d0a8619945b2400fa67a003c00d815522c20184049854302e655ec063409382124c7401440618a82042498e8155088a14ac253802902aa2274a81401d803a003c2bc887f231a0902029cb390345010e0d1842923a6014a01dc0430076385c0ce8061176e2ed4048c091201d010e700819d008610a470a80930076385c0308149231637ca021c061033a010c8bd409187324c82021c03b1c2e19940ce403b9be6018401d8bb50cf500ee030819d08761e9c0ce8545033a10a470a8e13098e10ac6d385d50076383c802883b034e212470c8247013a3fe41cd83ea807701844d0942b026e374414880a0802752cc92e845d0e02024403340018026000459c40138026000401d81c8805301b40da401380521024009804300660104013804d146601ca021c0130002110407740138052004c00085350812010c2238033004e013494c807280870e941e284090892010c0d1817f2ba2022463482a4808701b494c81b48053000422e821f0026000429a802902fe06441d18d2103460724ae882f90bf100a60148441043e004c0008d2102fe068c07781c9074a574403d85f88053000401540138002111421b802a800314d40148043088a10dc21e844300ca01040028039000200cc00985d50e021954ae489c710ce139480240138886111421b8065000a084c01c4001886e11142218095004e111421b844300ca001401c843d00820114abe841708120fcca7385830aea19b403d8481077e59740448001242e004c30784e30dda566c037409580ca001401c8073008e009a021c539008602540c9803b034a025c011866d02e1025e02b91f7037d02562049298808714e404a4029805214e40218095887652cc02e40438a7200a404a805703120524220814f03fa043c01d81a52d3e0ba201dc40921a100a609b8539088a10dc21e844300ca0104002814d007201bc04b86fb0fbe001401c811d099a00a401d8049074a010c204877f0f0a422c40787e1216a04042ee85df09f602b494c807303720f2204bc445086e110c032800500720534037811d0a4e025c0b18a770e7629e204bc527012e1cec3aa8acc812f2b2c3a48afa812b111c21c805681170bd4045406980d25224008806480d35a4c002c0051a4200ca002d489000a013c6849489004d0016a448027006e0014a308088800b1754a4491cd00e61c2406c886b0f7a085c002847510ce157c0bc8279032a426c0374039807252cc03440918caa095a047c20f017d022e2ed8905099a21c2004c00908020402000c0011d9d0216000833480f300047764075800236e2039c001031d01c60008ec280df00040b54069800238f2033c0011ddd019600080b080c700047794061800236f202fc0011dc901760008eea80af0004057405380023c82028c0011e01013e00080aa808b0004045404380020212020c00100f100ee0008072807300040384033800201ba015c00100cd00a6000916b00c9009e0008064804300043848283033e) (q (ReplayFast.packedGroup 6 0x4c415280772a760164593800e8023131c001854500fe00541628011023201b408e951d00920e4c007807700de14e401a80550baa195438f805c8023001c00883b708ea004c03482131612003a009c0030a8a04c415280c5068a0fe458c4011901a1e24a52400582360012006d693000500269f694bf0051001e00394870005001e005804d0a8a0024009805f05365274003863f007d0026006826f009a010c0008039023a01042638031074a00240178052801b52240264009ad260132003c00b008201340358039004a08f400a8027026e131c2a2943302ce0a6ca4e842904de16243298053023a46d42ea80090f6618da001c003005a018400383e700ce1224031800f001600ec263804b0b12004c00b85390e3e21e411e805a800f001c02680650ca6002c011800e800f4dfc03880510096195400740038022000c00385830099001e0018019000e01348e6801a800f000c039800700190066a1a8190801b000ca1a800c800f01fc00587010076013426385391a22102c00385fc8023000c00580650022348416b8089003600ac00c817e8057000c0328d2100360b5c0448075000600f400583a502425744271810d2b5e053a001c003074a00ac02680651a42006c005803b002211fc025400d80ca066a001d1cd0036000c91c8050800700ac00592770f0a42d4007803b1a221c0429c92bd006500060008003001901de048800080eb000c0474073800601f2038c9ab000101be5c7800080db000c540406b852a0002034c00300d5019ea00800080cb0004001806c80c726f40004061a9ea000202fd373000101768c0800080b742ec000405980063fea02bc0031e81015602c800080a7000c7ee4051800606ea027c0031fe9013600181b48097000c0d740498006319a023c00319c901160018cdc8087000c662404180063f6a01fc0031fbd00ee00181708073000c79d403780063d0a01ac0031e8900ce00181168063000c7eb402d800603ca015c00301a500a60538000804f028c0004025a0fe0002010c1490001007e0018e7c803b000c740401b800602fa00bc4410001005621d80008027016c000400f88ba000ea598001014a000400782c5002a00040448017001e4dcc11e800b000601fc00980070006004c2f0820f1dc6021c0a787872ba21dac8f540178002003c9b9823d0006004c0af823f0002003c162801586c20e7415281310542005c062400f8002002c007801f002a30cc91c802301a1005600f800f003a006c001801302ca07b40e284d103c6562c04482010bc2046c00a803e803f003c00e801b0006004c329866d02ca07b40e181c5037a13440f185e1007e381443a916f047a274c044820102360052007c01b003a007c1d2800f0042000c0098027004a0592013c0030416006c00e801f074a003c01084d1004e000cac7803e804f000c012c07b0049008691c81ec801f0074005800f02d207b2007c01d0016004c00781650cda008c0a2400fa2d6003c00f8049074a007400d800309a2008401680888043000c1058179004200fc3c487d30eda021c07a95f08043000c33681472cdd007e00e800b038619b491c802301dd0076001801d074a045400f80ff0432004c09c811d010e1e1c4ce95c901dd007e001804d286a065a00ec003009a006c009801d003e05b4a1a8152803f1a4c001401d8006006c0098219003a04e408a85d50d21007600182190036004c00f815f09a205fc08e85390039007e0018219009a004c2ea8021003e05b2010c5d50026008450e8553028a22b443396088043000c00fd41f0efe08ca00dc01b0006002c0df809703260624029801f286a035200fc0030426002c009814f005a02241cd82a50a6a0474266801d8e0217f200dc00b0cda48e40118042800752cc01080290036000c01380e0800700a401080030ca6004c00e801f02a500760108003003a0834015800b0ca6004c0fe803102da0e8c2af80b28063194c00fc0e1023e007a015c0010ca6004c8eb90c325760464103826b01124dcc0458138803b008400580030ca6004c1d285db041a454c00e92bb00660224018870903fa00aa00ec6530026064c0b684d1003a0642019d1d72576046400f8088806346240b640218016069401080010006072400d8031001606940eb81dd0baa00a4065865326e608f43d794648063199c00140299a12002c0d280210002006c0018d090052022400981cf03ae002c0d282f50422176c4d09373060608f4135895d00a900a600080031a1202f4162821d006200a407b83610332092a018d31b000100a600d8d0903ba075c00981cf0016069426881e313a608f40e480770061007e108808a8007007c68480010036007c00582c5002600dca308089004e00a40a78153098e188c0af8003239a05b2015c553011900a600d801f271e081c01b94610112009c0008709023e434420482f503961fc441d832d07560e2429a836a804f0004162801302ca071431180f903d9007e00f800b034a008607b8013039e1344010801b03ae176c01380cb115a000400d81d7041a0b14433862300960772013c40b047100861d2801b03ae03048cc9215000245ac00780c10036075c02483a50026073c16280fd2332032c4338803076e078c311847505c2077404496050391007e00094551342006c00581a503ba075c0e493ed1735) (ReplayFast.packedGroup 2 0x6522400880010016007c0018015003a0fe4007800928f9000600380030746002c00280450002015c266811d001a00bc0274011a4ba000a002c0032d26000c2a2800500422f12002c003002a004401b811d002600140344013808e000c2a2800b058a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43008 : (runProg 6 (evenMask 217) (s43008,get4 s43008 0) p43008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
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
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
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
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h10 h21 h24 h36 h38 h39 h46 h52 h72 h74 h80 h85 h108 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u108 (R u80 (R u74 Z604 74) 80) 108)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s43008 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z7688,(R u1 Z9 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4576 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1882 37),Z6066,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2768,Z6829,Z2768,Z2768⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3828,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z1252 u72 72),(R (R Z4783 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2157 108),(R Z6353 u24 24),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2931 121),(R Z6980 u24 24),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4044 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1489,(R Z4922 u76 76),Z1489,Z1489⟩,⟨Z2383,Z6502,Z2383,Z2383⟩,⟨(R u46 Z3172 46),Z7128,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R u65 Z866 65),Z4366,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),(R Z5785 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,(R Z6627 u128 128),Z2585,Z2585⟩,⟨Z3373,(R Z7501 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7725,(R u65 Z28 65)⟩,⟨Z1134,Z4660,Z1134,Z1134⟩,⟨(R u101 Z1902 101),Z6094,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2804,Z6854,Z2804,Z2804⟩⟩,⟨⟨(R Z347 u72 72),Z3863,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u74 Z1345 74),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2214,Z6371,Z2214,Z2214⟩,⟨(R u57 Z2951 57),Z7004,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u46 Z691 46),Z4144,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1512,Z5172,Z1512,Z1512⟩,⟨Z2420,(R Z6532 u128 128),Z2420,Z2420⟩,⟨Z3221,(R Z7166 u128 128),Z3221,Z3221⟩⟩,⟨⟨Z920,Z4418,Z920,Z920⟩,⟨Z1659,Z5956,Z1659,Z1659⟩,⟨Z2646,Z6717,Z2646,Z2646⟩,⟨Z3433,Z7523,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R Z7762 u128 128),(R u65 Z71 65)⟩,⟨(R u21 Z1161 21),Z4708,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1997 101),Z6126,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2841,Z6891,Z2841,Z2841⟩⟩,⟨⟨(R (R u74 Z506 74) u76 76),(R (R Z3986 u8 8) u72 72),(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨(R u91 Z1382 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 (R Z2274 u76 76) 108),(R Z6452 u24 24),(R u108 (R Z2274 u76 76) 108),(R u108 (R Z2274 u76 76) 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7057,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z744,Z4264,Z744,Z744⟩,⟨Z1537,Z5428,Z1537,Z1537⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6566 u128 128),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3270,(R Z7338 u24 24),Z3270,Z3270⟩⟩,⟨⟨(R u91 Z971 91),Z4486,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1762,Z5999,Z1762,Z1762⟩,⟨(R u116 Z2691 116),Z6740,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3508,(R Z7560 u128 128),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z139,Z3789,(R Z7811 u128 128),Z139⟩,⟨(R Z1198 u85 85),(R (R Z4754 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2063 u72 72),(R Z6245 u24 24),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2888,(R Z6931 u128 128),Z2888,Z2888⟩⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1403 27),(R (R Z4876 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2330 46),(R Z6482 u24 24),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u57 Z3116 57),(R Z7094 u128 128),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z776,Z4326,Z776,Z776⟩,⟨(R u27 Z1554 27),Z5540,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2561,(R Z6598 u128 128),Z2561,Z2561⟩,⟨Z3288,(R Z7361 u128 128),Z3288,Z3288⟩⟩,⟨⟨Z1027,Z4530,Z1027,Z1027⟩,⟨(R u108 Z1849 108),Z6046,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6795,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3574,(R (R Z7651 u24 24) u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,Z7695,(R u1 Z16 1)⟩,⟨(R u21 Z1100 21),(R Z4588 u36 36),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1889 101),Z6070,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2777 u38 38),Z6836,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z292,Z3833,Z292,Z292⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4799 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z6358,Z2170,Z2170⟩,⟨(R u121 Z2935 121),Z6984,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z645,(R Z4063 u76 76),Z645,Z645⟩,⟨(R Z1498 u85 85),Z5090,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2394,Z6514,Z2394,Z2394⟩,⟨(R u46 Z3178 46),Z7135,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z894,Z4376,Z894,Z894⟩,⟨Z1606,Z5841,Z1606,Z1606⟩,⟨Z2594,Z6701,Z2594,Z2594⟩,⟨Z3380,(R Z7507 u24 24),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R Z7732 u128 128),(R u65 Z32 65)⟩,⟨Z1138,Z4667,Z1138,Z1138⟩,⟨(R u101 Z1934 101),(R Z6098 u128 128),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2810,Z6861,Z2810,Z2810⟩⟩,⟨⟨Z352,Z3875,Z352,Z352⟩,⟨(R u74 Z1352 74),(R (R Z4825 u8 8) u72 72),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2252 108),Z6390,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2973 121),Z7011,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4184,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1520,Z5181,Z1520,Z1520⟩,⟨Z2429,Z6540,Z2429,Z2429⟩,⟨Z3252,(R Z7308 u24 24),Z3252,Z3252⟩⟩,⟨⟨Z926,Z4428,Z926,Z926⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5982 u24 24),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2678 116),Z6722,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3439,(R Z7530 u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3752,Z7771,(R u1 Z92 1)⟩,⟨Z1168,Z4716,Z1168,Z1168⟩,⟨Z2009,Z6135,Z2009,Z2009⟩,⟨Z2854,Z6898,Z2854,Z2854⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z3992 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1387 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z6458 u24 24),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7063,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4286,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1541,(R Z5444 u36 36),Z1541,Z1541⟩,⟨(R u57 Z2490 57),Z6570,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3274,Z7343,Z3274,Z3274⟩⟩,⟨⟨(R u91 Z980 91),Z4504,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6019,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u116 Z2695 116),(R Z6747 u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3517,(R Z7633 u24 24),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3811,Z7846,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1229,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1229,Z1229⟩,⟨(R u57 Z2076 57),Z6249,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2895,Z6950,Z2895,Z2895⟩⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),(R (R Z4023 u8 8) u72 72),(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1424 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2336 46),(R Z6486 u24 24),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R u121 Z3136 121),(R Z7110 u24 24),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z819 80),Z4334,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u27 Z1565 27),Z5601,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2570 116),Z6610,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3322,Z7368,Z3322,Z3322⟩⟩,⟨⟨(R u116 Z1031 116),Z4538,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u108 Z1853 108),(R Z6054 u24 24),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2732 101),Z6801,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3589,(R Z7658 u24 24),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7702,(R u65 Z20 65)⟩,⟨(R u21 Z1104 21),Z4618,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1893 101),Z6082,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2792,Z6840,Z2792,Z2792⟩⟩,⟨⟨(R Z297 u72 72),Z3840,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2194 u44 44),Z6362,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2943 121),(R Z6991 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z666,(R Z4106 u76 76),Z666,Z666⟩,⟨Z1502,Z5136,Z1502,Z1502⟩,⟨(R Z2404 u39 39),Z6522,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7142,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R Z904 u2 2),Z4394,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R Z1632 u16 16) u24 24),Z5890,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R Z2618 u52 52),(R Z6706 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3386,Z7512,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3718,Z7739,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1142 u85 85),Z4672,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1941 101),Z6106,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2819,(R Z6877 u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3883,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1367 27),(R (R Z4831 u8 8) u72 72),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2260 108),Z6395,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2977 121),Z7028,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z4210,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1526,Z5210,Z1526,Z1526⟩,⟨Z2433,Z6558,Z2433,Z2433⟩,⟨(R Z3260 u128 128),Z7312,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z932,Z4456,Z932,Z932⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5987,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2682 116),Z6729,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3446,Z7537,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7788,(R u65 Z116 65)⟩,⟨Z1182,Z4724,Z1182,Z1182⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z6151,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2858,(R Z6920 u24 24),Z2858,Z2858⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3998 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),(R Z6462 u24 24),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3074 u52 52),(R Z7083 u24 24),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u80 Z757 80),Z4304,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1545,(R Z5469 u36 36),Z1545,Z1545⟩,⟨Z2537,Z6583,Z2537,Z2537⟩,⟨Z3278,Z7350,Z3278,Z3278⟩⟩,⟨⟨Z1003,Z4512,Z1003,Z1003⟩,⟨Z1813,(R Z6026 u128 128),Z1813,Z1813⟩,⟨(R u116 Z2699 116),Z6769,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3524,(R Z7640 u24 24),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3817,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1236,(R (R Z4763 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u121 Z2106 121),Z6261,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u116 Z2904 116),Z6957,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z618,(R (R Z4032 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1446 u76 76),(R (R Z4898 u8 8) u72 72),(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R u46 Z2345 46),(R (R Z6491 u24 24) u128 128),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u121 Z3143 121),(R (R Z7117 u24 24) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4343,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u27 Z1572 27),(R Z5710 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2577,Z6618,Z2577,Z2577⟩,⟨Z3333,Z7375,Z3333,Z3333⟩⟩,⟨⟨(R u116 Z1035 116),Z4546,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1857,Z6058,Z1857,Z1857⟩,⟨(R Z2748 u85 85),(R Z6818 u24 24),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3598,(R Z7665 u24 24),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,Z7709,(R u65 Z24 65)⟩,⟨Z1114,Z4648,Z1114,Z1114⟩,⟨(R u101 Z1897 101),Z6090,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2800,(R Z6847 u128 128),Z2800,Z2800⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3859,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1329,(R (R Z4810 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u108 Z2201 108),Z6367,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2947 57),Z6998,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,⟨Z1508,(R Z5148 u36 36),Z1508,Z1508⟩,⟨Z2412,Z6526,Z2412,Z2412⟩,⟨(R (R Z3210 u110 110) u128 128),Z7149,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z910,Z4410,Z910,Z910⟩,⟨(R u80 Z1644 80),Z5922,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2627 116),(R Z6710 u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3403,Z7519,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,Z7746,(R u65 Z67 65)⟩,⟨(R Z1146 u85 85),Z4684,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1987 101),(R Z6121 u24 24),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2830 u39 39),Z6885,(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3979 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1378 91),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2270 108),(R Z6400 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2982 121),(R Z7035 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z735,Z4244,Z735,Z735⟩,⟨Z1530,Z5418,Z1530,Z1530⟩,⟨(R u46 Z2438 46),Z6562,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3266,(R Z7332 u24 24),Z3266,Z3266⟩⟩,⟨⟨(R u27 Z941 27),Z4464,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z5993,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R u116 Z2686 116),(R Z6736 u24 24),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3465,Z7544,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R Z7795 u128 128),(R u65 Z126 65)⟩,⟨Z1194,Z4732,Z1194,Z1194⟩,⟨(R Z2059 u72 72),Z6161,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2867,Z6924,Z2867,Z2867⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4006 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1399 27),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),(R Z6474 u24 24),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7087,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z761,Z4316,Z761,Z761⟩,⟨Z1549,Z5500,Z1549,Z1549⟩,⟨Z2551,Z6593,Z2551,Z2551⟩,⟨Z3282,Z7354,Z3282,Z3282⟩⟩,⟨⟨Z1021,Z4518,Z1021,Z1021⟩,⟨Z1845,Z6032,Z1845,Z1845⟩,⟨(R u37 Z2708 37),Z6776,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3563,(R Z7644 u24 24),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3823,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1248 u72 72),(R (R Z4767 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u46 Z2134 46),Z6282,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u57 Z2927 57),(R Z6973 u24 24),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z631,(R (R Z4038 u8 8) u72 72),Z631,Z631⟩,⟨(R u21 Z1467 21),(R (R Z4902 u8 8) u72 72),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6495,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3155,Z7123,Z3155,Z3155⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4354,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1586 91),(R Z5770 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2581 116),Z6623,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3352,(R Z7391 u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u21 Z1049 21),(R Z4556 u36 36),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6062,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2758,(R Z6824 u24 24),Z2758,Z2758⟩,⟨Z3614,(R (R Z7681 u24 24) u128 128),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3632,Z7689,(R u1 Z10 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4580 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1883 37),Z6067,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2771,Z6830,Z2771,Z2771⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3829,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z1253 u72 72),(R (R Z4784 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6354 u24 24),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2932 121),(R (R Z6981 u24 24) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4046 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1494 u85 85),(R Z4953 u76 76),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2388,Z6503,Z2388,Z2388⟩,⟨Z3173,Z7129,Z3173,Z3173⟩⟩,⟨⟨(R Z878 u85 85),Z4367,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1597 91),(R Z5788 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2586,Z6678,Z2586,Z2586⟩,⟨Z3375,(R Z7502 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R Z7726 u128 128),(R u65 Z29 65)⟩,⟨Z1135,Z4662,Z1135,Z1135⟩,⟨(R u101 Z1903 101),Z6095,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2805,(R Z6855 u128 128),Z2805,Z2805⟩⟩,⟨⟨(R Z348 u72 72),Z3864,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u74 Z1347 74),(R (R Z4818 u8 8) u72 72),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2222,Z6372,Z2222,Z2222⟩,⟨(R u57 Z2954 57),Z7006,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4160,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1513,Z5174,Z1513,Z1513⟩,⟨Z2424,Z6535,Z2424,Z2424⟩,⟨Z3233,Z7170,Z3233,Z3233⟩⟩,⟨⟨Z921,Z4420,Z921,Z921⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5965,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2674 116),(R Z6719 u24 24),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3434,Z7526,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3747,Z7766,Z88⟩,⟨(R u21 Z1162 21),Z4710,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1998 101),Z6127,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2850,Z6892,Z2850,Z2850⟩⟩,⟨⟨(R (R u74 Z507 74) u76 76),(R (R Z3988 u8 8) u72 72),(R (R u74 Z507 74) u76 76),(R (R u74 Z507 74) u76 76)⟩,⟨(R u91 Z1383 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 (R Z2275 u76 76) 108),(R Z6454 u24 24),(R u108 (R Z2275 u76 76) 108),(R u108 (R Z2275 u76 76) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7058,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4270,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1538,Z5430,Z1538,Z1538⟩,⟨(R u80 Z2470 80),(R Z6567 u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3271,(R Z7340 u24 24),Z3271,Z3271⟩⟩,⟨⟨(R u91 Z973 91),Z4498,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1763,Z6000,Z1763,Z1763⟩,⟨(R u116 Z2692 116),Z6743,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3509,Z7564,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z141,Z3791,Z7815,Z141⟩,⟨Z1199,(R (R Z4755 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u57 Z2067 57),(R Z6246 u24 24),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2889,(R Z6947 u24 24),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4016 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2332 46),(R Z6483 u24 24),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u57 Z3118 57),(R Z7107 u24 24),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z806 80),Z4327,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u27 Z1558 27),Z5571,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2562 u52 52),(R Z6599 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3317,Z7362,Z3317,Z3317⟩⟩,⟨⟨(R u116 Z1028 116),Z4532,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1850 116),Z6047,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6796,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3575,(R Z7652 u24 24),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3639,(R Z7696 u128 128),(R u1 Z17 1)⟩,⟨(R u21 Z1101 21),Z4608,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1890 101),Z6071,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2778 u38 38),Z6837,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z294 u72 72),Z3835,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4800 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2181,Z6359,Z2181,Z2181⟩,⟨(R u121 Z2939 121),Z6987,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z647,(R Z4064 u76 76),Z647,Z647⟩,⟨(R Z1499 u85 85),Z5091,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2395,Z6515,Z2395,Z2395⟩,⟨Z3180,(R Z7136 u128 128),Z3180,Z3180⟩⟩,⟨⟨Z896,Z4378,Z896,Z896⟩,⟨(R (R Z1627 u16 16) u24 24),Z5848,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2606,Z6702,Z2606,Z2606⟩,⟨Z3382,(R Z7509 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,Z7733,(R u65 Z33 65)⟩,⟨Z1139,Z4668,Z1139,Z1139⟩,⟨(R u101 Z1935 101),(R Z6099 u128 128),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2811,(R Z6862 u128 128),Z2811,Z2811⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨Z1355,(R (R Z4826 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u108 Z2254 108),Z6391,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2974 121),Z7013,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4186,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1522,Z5187,Z1522,Z1522⟩,⟨Z2430,Z6550,Z2430,Z2430⟩,⟨Z3257,Z7309,Z3257,Z3257⟩⟩,⟨⟨Z927,Z4442,Z927,Z927⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5984 u24 24),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2679 116),Z6723,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3441,Z7531,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3754,Z7773,(R u1 Z101 1)⟩,⟨(R Z1173 u24 24),Z4718,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2011,Z6137,Z2011,Z2011⟩,⟨Z2855,Z6899,Z2855,Z2855⟩⟩,⟨⟨(R (R u74 Z511 74) u76 76),(R (R Z3994 u8 8) u72 72),(R (R u74 Z511 74) u76 76),(R (R u74 Z511 74) u76 76)⟩,⟨(R u91 Z1388 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z6459 u24 24),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7065,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4288,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1542,Z5447,Z1542,Z1542⟩,⟨(R u57 Z2493 57),Z6571,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3275,Z7344,Z3275,Z3275⟩⟩,⟨⟨Z985,Z4506,Z985,Z985⟩,⟨(R (R Z1788 u36 36) u39 39),Z6021,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u116 Z2696 116),Z6765,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3519,(R Z7634 u24 24),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z177,Z3813,(R Z7847 u128 128),Z177⟩,⟨Z1231,(R (R Z4759 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u57 Z2080 57),Z6254,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u116 Z2897 116),Z6951,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),(R (R Z4024 u8 8) u72 72),(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1425 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2339 46),(R Z6487 u24 24),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u121 Z3137 121),(R Z7113 u24 24),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4336,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u27 Z1566 27),Z5636,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2571 116),Z6611,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3326,(R Z7369 u128 128),Z3326,Z3326⟩⟩,⟨⟨Z1032,Z4540,Z1032,Z1032⟩,⟨(R u116 Z1854 116),(R Z6055 u24 24),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2734 101),Z6803,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3593,(R (R Z7659 u24 24) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z7703,(R u65 Z21 65)⟩,⟨(R u21 Z1105 21),Z4636,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1894 101),Z6083,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2794,Z6843,Z2794,Z2794⟩⟩,⟨⟨Z298,Z3841,Z298,Z298⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4807 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2197 108),Z6363,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2944 121),Z6992,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z668,(R Z4110 u76 76),Z668,Z668⟩,⟨Z1504,Z5141,Z1504,Z1504⟩,⟨(R Z2406 u39 39),Z6523,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨(R Z3206 u128 128),Z7143,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z906 u2 2),Z4400,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u80 Z1635 80),(R Z5906 u24 24),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2621 116),(R Z6707 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3388,Z7513,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R Z7740 u128 128),(R u65 Z64 65)⟩,⟨(R Z1143 u85 85),Z4678,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1957 u110 110),Z6113,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨Z2824,Z6881,Z2824,Z2824⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3888,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1368 27),(R (R Z4834 u8 8) u72 72),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2261 108),(R Z6397 u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2978 121),Z7029,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4238,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1527,Z5216,Z1527,Z1527⟩,⟨Z2434,Z6559,Z2434,Z2434⟩,⟨(R Z3262 u128 128),Z7315,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z933,Z4458,Z933,Z933⟩,⟨Z1712,Z5988,Z1712,Z1712⟩,⟨(R u116 Z2683 116),(R Z6730 u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3447,(R Z7538 u128 128),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3775,Z7789,(R u65 Z117 65)⟩,⟨Z1183,Z4726,Z1183,Z1183⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z6157,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨Z2859,Z6921,Z2859,Z2859⟩⟩,⟨⟨(R u27 Z520 27),(R (R Z4000 u8 8) u72 72),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1395 27),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2296 37),(R Z6463 u24 24),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7084,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z758 80),Z4306,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1546,(R Z5472 u36 36),Z1546,Z1546⟩,⟨Z2541,Z6584,Z2541,Z2541⟩,⟨Z3279,Z7351,Z3279,Z3279⟩⟩,⟨⟨(R (R Z1011 u24 24) u52 52),(R Z4514 u36 36),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1814,Z6029,Z1814,Z1814⟩,⟨Z2700,Z6770,Z2700,Z2700⟩,⟨Z3525,(R Z7641 u24 24),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3818,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1238,(R (R Z4764 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2112,Z6262,Z2112,Z2112⟩,⟨(R Z2909 u128 128),(R Z6958 u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z621,(R (R Z4034 u8 8) u72 72),Z621,Z621⟩,⟨Z1447,(R (R Z4899 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u46 Z2348 46),(R (R Z6492 u24 24) u128 128),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u121 Z3144 121),Z7118,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4344,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u91 Z1580 91),Z5736,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2578 116),Z6619,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3337,(R Z7376 u128 128),Z3337,Z3337⟩⟩,⟨⟨Z1036,Z4548,Z1036,Z1036⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6059,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2753,(R Z6819 u24 24),Z2753,Z2753⟩,⟨Z3602,(R (R Z7666 u24 24) u128 128),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,Z7710,(R u65 Z25 65)⟩,⟨Z1115,Z4650,Z1115,Z1115⟩,⟨(R u101 Z1898 101),Z6091,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2801,Z6848,Z2801,Z2801⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3860,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1330 u10 10),(R (R Z4811 u8 8) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2203 108),Z6368,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2948 57),Z6999,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z679,Z4132,Z679,Z679⟩,⟨Z1509,(R Z5150 u36 36),Z1509,Z1509⟩,⟨Z2414,(R Z6529 u128 128),Z2414,Z2414⟩,⟨Z3211,Z7150,Z3211,Z3211⟩⟩,⟨⟨Z911,Z4412,Z911,Z911⟩,⟨(R u80 Z1646 80),Z5946,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2630 116),(R Z6712 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3405,Z7520,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R Z7747 u128 128),(R u65 Z68 65)⟩,⟨Z1147,Z4688,Z1147,Z1147⟩,⟨(R u101 Z1988 101),(R Z6122 u24 24),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2831 u39 39),Z6887,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3980 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),(R (R Z4842 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R Z2271 u76 76) 108),(R Z6449 u24 24),(R u108 (R Z2271 u76 76) 108),(R u108 (R Z2271 u76 76) 108)⟩,⟨Z2998,(R Z7036 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z738,Z4252,Z738,Z738⟩,⟨Z1531,(R Z5421 u36 36),Z1531,Z1531⟩,⟨Z2443,Z6563,Z2443,Z2443⟩,⟨Z3267,(R Z7333 u24 24),Z3267,Z3267⟩⟩,⟨⟨(R u27 Z945 27),Z4468,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1759,Z5996,Z1759,Z1759⟩,⟨(R u116 Z2687 116),Z6737,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3488,(R Z7545 u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3784,(R Z7796 u128 128),(R u65 Z127 65)⟩,⟨(R Z1195 u85 85),(R (R (R Z4736 u8 8) u72 72) u76 76),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2060 u72 72),(R Z6166 u128 128),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2873,Z6927,Z2873,Z2873⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4008 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1400 27),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),(R Z6475 u24 24),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3105,Z7090,Z3105,Z3105⟩⟩,⟨⟨Z764,Z4320,Z764,Z764⟩,⟨Z1550,Z5505,Z1550,Z1550⟩,⟨Z2558,Z6595,Z2558,Z2558⟩,⟨Z3283,Z7357,Z3283,Z3283⟩⟩,⟨⟨(R u116 Z1022 116),Z4522,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u108 Z1846 108),Z6038,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6777,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3564,(R Z7647 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3824,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1249,(R (R (R Z4774 u8 8) u36 36) u72 72),Z1249,Z1249⟩,⟨(R u108 Z2145 108),Z6285,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2928 57),(R Z6974 u24 24),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z634,(R (R Z4040 u8 8) u72 72),Z634,Z634⟩,⟨Z1470,(R (R Z4903 u8 8) u72 72),Z1470,Z1470⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6496,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3158,Z7125,Z3158,Z3158⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4356,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1590 91),(R Z5772 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2582 116),Z6624,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3353,Z7395,Z3353,Z3353⟩⟩,⟨⟨(R u21 Z1057 21),(R Z4562 u36 36),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u108 Z1862 108),Z6063,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2760,(R Z6826 u24 24),Z2760,Z2760⟩,⟨Z3615,(R Z7685 u24 24),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,Z7692,(R u1 Z11 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4584 u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1885 37),Z6068,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2774 u38 38),Z6831,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3830,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1254,(R (R Z4787 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6355 u24 24),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2933 121),Z6982,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4047 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1495 u85 85),(R (R Z4956 u36 36) u76 76),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2389,Z6504,Z2389,Z2389⟩,⟨(R u46 Z3174 46),Z7132,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z883,Z4368,Z883,Z883⟩,⟨(R u91 Z1598 91),Z5796,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2587,Z6681,Z2587,Z2587⟩,⟨Z3376,(R Z7503 u24 24),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7730,(R u65 Z30 65)⟩,⟨Z1136,Z4664,Z1136,Z1136⟩,⟨(R u101 Z1904 101),Z6096,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2806,Z6858,Z2806,Z2806⟩⟩,⟨⟨(R Z349 u72 72),Z3866,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1348,(R (R Z4820 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u108 Z2250 108),Z6384,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2955 57),Z7007,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4164,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1514,Z5175,Z1514,Z1514⟩,⟨Z2427,Z6536,Z2427,Z2427⟩,⟨Z3234,(R Z7171 u128 128),Z3234,Z3234⟩⟩,⟨⟨Z924,Z4424,Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5973,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2675 116),Z6720,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3436,Z7528,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3749,(R Z7767 u128 128),(R u1 Z89 1)⟩,⟨(R u21 Z1164 21),Z4712,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1999 101),Z6132,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2851,Z6893,Z2851,Z2851⟩⟩,⟨⟨(R (R u74 Z508 74) u76 76),(R (R Z3990 u8 8) u72 72),(R (R u74 Z508 74) u76 76),(R (R u74 Z508 74) u76 76)⟩,⟨(R u91 Z1384 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,(R Z6456 u24 24),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7059,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4272,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1539,Z5431,Z1539,Z1539⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6568 u128 128),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3272,(R Z7341 u24 24),Z3272,Z3272⟩⟩,⟨⟨(R u91 Z977 91),Z4500,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,Z6009,Z1765,Z1765⟩,⟨(R u116 Z2693 116),Z6745,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3512,(R Z7565 u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3792,(R Z7816 u128 128),(R (R Z162 u2 2) u8 8)⟩,⟨(R Z1200 u85 85),(R (R Z4756 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2070 57),(R Z6247 u24 24),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u116 Z2891 116),Z6948,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4020 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2333 46),(R Z6484 u24 24),(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨(R u57 Z3124 57),(R Z7108 u24 24),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u80 Z807 80),Z4328,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u27 Z1559 27),Z5591,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2563 u52 52),(R Z6600 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3319,Z7365,Z3319,Z3319⟩⟩,⟨⟨Z1029,Z4534,Z1029,Z1029⟩,⟨Z1851,Z6048,Z1851,Z1851⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6797,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3577,(R Z7655 u24 24),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3641,Z7697,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u21 Z1102 21),Z4610,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1891 101),Z6072,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2779 u38 38),(R Z6838 u128 128),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z295 u72 72),Z3837,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4801 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2188,Z6360,Z2188,Z2188⟩,⟨(R u121 Z2940 121),Z6989,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z648,(R Z4078 u76 76),Z648,Z648⟩,⟨Z1500,(R Z5092 u36 36),Z1500,Z1500⟩,⟨Z2401,Z6516,Z2401,Z2401⟩,⟨Z3193,Z7137,Z3193,Z3193⟩⟩,⟨⟨Z898,Z4380,Z898,Z898⟩,⟨(R Z1629 u16 16),Z5849,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2613,Z6703,Z2613,Z2613⟩,⟨Z3384,(R Z7510 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,Z7736,(R u65 Z34 65)⟩,⟨Z1140,Z4670,Z1140,Z1140⟩,⟨(R u101 Z1937 101),(R Z6100 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2813,Z6875,Z2813,Z2813⟩⟩,⟨⟨(R u1 Z417 1),Z3881,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1362 27),(R (R Z4827 u8 8) u72 72),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2255 108),Z6393,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2975 121),Z7014,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z705,Z4195,Z705,Z705⟩,⟨Z1524,Z5208,Z1524,Z1524⟩,⟨Z2431,Z6552,Z2431,Z2431⟩,⟨(R Z3258 u128 128),Z7310,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z930,Z4444,Z930,Z930⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5985,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2680 116),Z6726,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3443,Z7534,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,Z7774,(R u1 Z104 1)⟩,⟨Z1180,Z4720,Z1180,Z1180⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z6138,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨Z2856,(R Z6900 u128 128),Z2856,Z2856⟩⟩,⟨⟨Z512,(R (R Z3995 u8 8) u72 72),Z512,Z512⟩,⟨(R u91 Z1389 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z6460 u24 24),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3052,Z7066,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z754 80),Z4298,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1543,(R Z5454 u36 36),Z1543,Z1543⟩,⟨(R u57 Z2499 57),Z6572,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3276,Z7345,Z3276,Z3276⟩⟩,⟨⟨Z989,Z4508,Z989,Z989⟩,⟨(R Z1791 u39 39),Z6024,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u116 Z2697 116),(R Z6767 u24 24),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3521,(R Z7635 u24 24),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3814,(R Z7848 u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨Z1232,(R (R Z4761 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u57 Z2083 57),Z6255,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u116 Z2898 116),Z6954,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4026 u8 8) u72 72),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 Z2341 46),(R (R Z6489 u24 24) u128 128),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u121 Z3138 121),(R Z7115 u24 24),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4340,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u27 Z1570 27),Z5656,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2573,Z6612,Z2573,Z2573⟩,⟨Z3327,Z7372,Z3327,Z3327⟩⟩,⟨⟨(R u116 Z1033 116),Z4542,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1855 108),(R Z6056 u24 24),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u101 Z2738 101),Z6804,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3595,(R Z7662 u24 24),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z7704 u128 128),(R u65 Z22 65)⟩,⟨Z1112,Z4638,Z1112,Z1112⟩,⟨(R u101 Z1895 101),Z6084,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2797,Z6845,Z2797,Z2797⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4808 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2198 108),Z6364,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2945 121),Z6993,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z669,(R Z4112 u76 76),Z669,Z669⟩,⟨Z1505,Z5144,Z1505,Z1505⟩,⟨(R Z2407 u39 39),Z6524,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7144 u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R Z908 u2 2),Z4406,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u80 Z1640 80),(R Z5907 u24 24),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2623 116),(R Z6708 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3390,Z7514,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,Z7743,(R u65 Z65 65)⟩,⟨(R Z1144 u85 85),Z4680,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1985 101),Z6114,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2827 u39 39),(R Z6882 u128 128),(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3891,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1376 27),(R (R Z4836 u8 8) u72 72),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2263 108),(R Z6398 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2979 121),(R Z7030 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4240,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1528,Z5217,Z1528,Z1528⟩,⟨Z2435,Z6560,Z2435,Z2435⟩,⟨Z3263,Z7317,Z3263,Z3263⟩⟩,⟨⟨Z934,Z4460,Z934,Z934⟩,⟨(R (R Z1733 u36 36) u38 38),Z5990,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 Z2684 116),Z6732,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3449,Z7541,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3776,(R Z7790 u128 128),(R u65 Z118 65)⟩,⟨Z1184,Z4728,Z1184,Z1184⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6159,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2861,Z6922,Z2861,Z2861⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4002 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R Z6464 u24 24),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7085,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u80 Z759 80),Z4308,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1547,Z5492,Z1547,Z1547⟩,⟨Z2547,Z6589,Z2547,Z2547⟩,⟨Z3280,(R Z7352 u128 128),Z3280,Z3280⟩⟩,⟨⟨Z1016,(R Z4515 u36 36),Z1016,Z1016⟩,⟨Z1815,Z6030,Z1815,Z1815⟩,⟨(R u37 Z2703 37),Z6771,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3539,(R (R Z7642 u24 24) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3820,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1242,(R (R Z4765 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2117,Z6263,Z2117,Z2117⟩,⟨(R u57 Z2918 57),(R Z6971 u24 24),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z624,(R (R Z4035 u8 8) u72 72),Z624,Z624⟩,⟨(R u21 Z1455 21),(R (R Z4900 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6493,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u121 Z3149 121),Z7119,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4348,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u91 Z1584 91),(R Z5754 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2579 116),Z6621,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3341,Z7389,Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1044 21),Z4550,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z1859 108),Z6060,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2754,(R Z6820 u24 24),Z2754,Z2754⟩,⟨Z3603,(R Z7679 u24 24),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R Z7711 u128 128),(R u65 Z26 65)⟩,⟨Z1132,Z4658,Z1132,Z1132⟩,⟨(R u101 Z1899 101),Z6092,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2802,Z6851,Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3861,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1331 u10 10),(R (R Z4812 u8 8) u72 72),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2205 108),Z6369,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2949 57),(R Z7000 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4136,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1510,(R Z5155 u36 36),Z1510,Z1510⟩,⟨Z2416,(R Z6530 u128 128),Z2416,Z2416⟩,⟨Z3215,(R Z7151 u128 128),Z3215,Z3215⟩⟩,⟨⟨Z913,Z4414,Z913,Z913⟩,⟨(R u80 Z1649 80),(R Z5951 u128 128),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2632,Z6713,Z2632,Z2632⟩,⟨Z3408,(R Z7521 u128 128),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3743,Z7760,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1148,Z4692,Z1148,Z1148⟩,⟨(R u101 Z1995 101),(R Z6124 u24 24),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2837,(R Z6889 u24 24),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z3983 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1380 91),(R (R Z4843 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R Z2272 u76 76) 108),(R Z6450 u24 24),(R u108 (R Z2272 u76 76) 108),(R u108 (R Z2272 u76 76) 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7054,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z739,Z4256,Z739,Z739⟩,⟨Z1533,Z5423,Z1533,Z1533⟩,⟨(R u46 Z2449 46),Z6564,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3268,(R Z7334 u24 24),Z3268,Z3268⟩⟩,⟨⟨(R u27 Z954 27),Z4470,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1760,Z5997,Z1760,Z1760⟩,⟨(R u116 Z2688 116),Z6738,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3491,Z7558,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3786,Z7809,(R u65 Z129 65)⟩,⟨(R Z1196 u85 85),(R (R Z4752 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2061 u72 72),(R Z6167 u128 128),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6929,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),(R Z6476 u24 24),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3111 57),Z7092,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z765,Z4323,Z765,Z765⟩,⟨Z1552,Z5519,Z1552,Z1552⟩,⟨Z2559,Z6596,Z2559,Z2559⟩,⟨Z3284,Z7359,Z3284,Z3284⟩⟩,⟨⟨(R u116 Z1025 116),Z4526,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1847 116),Z6040,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 Z2712 37),(R Z6778 u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3568,(R Z7649 u24 24),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3825,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1250 u72 72),(R (R Z4776 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6286,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2929 57),(R Z6977 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z637,(R (R Z4042 u8 8) u72 72),Z637,Z637⟩,⟨Z1476,(R Z4906 u76 76),Z1476,Z1476⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6497,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u46 Z3161 46),Z7126,(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4358,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1591 91),(R Z5773 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2583 116),(R Z6625 u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3359,(R Z7396 u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z4564 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u116 Z1863 116),Z6064,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2764,(R Z6827 u24 24),Z2764,Z2764⟩,⟨Z3616,(R (R Z7686 u24 24) u128 128),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7694,(R u1 Z15 1)⟩,⟨Z1095,(R Z4586 u36 36),Z1095,Z1095⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6069,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R Z2776 u38 38),Z6834,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3832,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4797 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2163 74),Z6357,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2934 121),Z6983,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4048 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1496,Z5071,Z1496,Z1496⟩,⟨Z2392,Z6513,Z2392,Z2392⟩,⟨(R u46 Z3175 46),Z7134,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z887,Z4372,Z887,Z887⟩,⟨Z1603,Z5805,Z1603,Z1603⟩,⟨Z2592,(R Z6686 u128 128),Z2592,Z2592⟩,⟨Z3378,(R Z7504 u24 24),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R Z7731 u128 128),(R u65 Z31 65)⟩,⟨Z1137,Z4666,Z1137,Z1137⟩,⟨(R u101 Z1932 101),(R Z6097 u128 128),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2807,Z6860,Z2807,Z2807⟩⟩,⟨⟨(R Z350 u72 72),Z3868,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u74 Z1350 74),(R (R Z4822 u8 8) u72 72),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2251 108),Z6389,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2956 57),(R Z7008 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4178,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1519,Z5177,Z1519,Z1519⟩,⟨Z2428,Z6538,Z2428,Z2428⟩,⟨Z3251,(R Z7172 u128 128),Z3251,Z3251⟩⟩,⟨⟨Z925,Z4426,Z925,Z925⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5976,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2677 116),Z6721,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3437,Z7529,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3750,(R Z7768 u128 128),(R u1 Z90 1)⟩,⟨Z1167,Z4714,Z1167,Z1167⟩,⟨(R u101 Z2000 101),Z6134,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2853,Z6896,Z2853,Z2853⟩⟩,⟨⟨(R (R u74 Z509 74) u76 76),(R (R Z3991 u8 8) u72 72),(R (R u74 Z509 74) u76 76),(R (R u74 Z509 74) u76 76)⟩,⟨(R u91 Z1385 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z6457 u24 24),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7060,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4276 u36 36),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1540,Z5440,Z1540,Z1540⟩,⟨Z2488,Z6569,Z2488,Z2488⟩,⟨Z3273,(R (R Z7342 u24 24) u128 128),Z3273,Z3273⟩⟩,⟨⟨(R u91 Z979 91),Z4502,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6017,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u116 Z2694 116),Z6746,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3515,(R Z7566 u128 128),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3810,(R Z7817 u128 128),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1228,(R (R Z4757 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u57 Z2074 57),(R Z6248 u24 24),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u116 Z2892 116),Z6949,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4022 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u91 Z1422 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2335 46),(R Z6485 u24 24),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u121 Z3132 121),(R Z7109 u24 24),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4332 u36 36),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u27 Z1564 27),Z5594,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2568 116),Z6609,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3321,Z7367,Z3321,Z3321⟩⟩,⟨⟨(R u116 Z1030 116),Z4536,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6053 u24 24),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u101 Z2729 101),Z6798,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3579,(R Z7657 u24 24),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7700,(R u65 Z19 65)⟩,⟨(R u21 Z1103 21),Z4612,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1892 101),Z6081,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2790,Z6839,Z2790,Z2790⟩⟩,⟨⟨(R Z296 u72 72),Z3839,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4802 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2193 u44 44),Z6361,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2941 121),Z6990,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z665,(R Z4080 u76 76),Z665,Z665⟩,⟨Z1501,Z5098,Z1501,Z1501⟩,⟨(R Z2403 u39 39),Z6521,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3202,Z7140,Z3202,Z3202⟩⟩,⟨⟨Z901,(R Z4384 u36 36),Z901,Z901⟩,⟨(R (R Z1631 u16 16) u24 24),Z5879,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R Z2616 u52 52),Z6704,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3385,(R (R Z7511 u24 24) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,Z7738,(R u65 Z62 65)⟩,⟨Z1141,Z4671,Z1141,Z1141⟩,⟨(R u101 Z1938 101),Z6105,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2815,Z6876,Z2815,Z2815⟩⟩,⟨⟨(R Z429 u10 10),Z3882,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1365 27),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2257 108),Z6394,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2976 121),(R Z7015 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z4196,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1525,Z5209,Z1525,Z1525⟩,⟨Z2432,Z6557,Z2432,Z2432⟩,⟨(R Z3259 u128 128),Z7311,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z931,Z4448,Z931,Z931⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5986,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2681 116),Z6728,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3445,Z7536,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3757,(R Z7775 u128 128),(R u65 Z115 65)⟩,⟨Z1181,Z4722,Z1181,Z1181⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6139,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2857,Z6918,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z3996 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1391 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2290 37),(R Z6461 u24 24),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7067 u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z755 80),Z4300,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1544,(R Z5466 u36 36),Z1544,Z1544⟩,⟨(R u121 Z2529 121),Z6581,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3277,Z7348,Z3277,Z3277⟩⟩,⟨⟨Z992,Z4510,Z992,Z992⟩,⟨Z1812,(R Z6025 u128 128),Z1812,Z1812⟩,⟨(R u116 Z2698 116),Z6768,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3522,(R Z7638 u24 24),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3816,(R Z7852 u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1234,(R (R Z4762 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u121 Z2093 121),Z6257,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2901,Z6956,Z2901,Z2901⟩⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),(R (R Z4028 u8 8) u72 72),(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1429 91),(R (R Z4893 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2342 46),(R (R Z6490 u24 24) u128 128),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u121 Z3142 121),(R Z7116 u24 24),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4342,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u27 Z1571 27),Z5691,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,Z6617,Z2574,Z2574⟩,⟨Z3331,Z7374,Z3331,Z3331⟩⟩,⟨⟨(R u116 Z1034 116),Z4544,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1856 116),Z6057,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u101 Z2740 101),(R Z6805 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3596,(R Z7664 u24 24),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,Z7707,(R u65 Z23 65)⟩,⟨Z1113,Z4640,Z1113,Z1113⟩,⟨(R u101 Z1896 101),Z6089,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2799,Z6846,Z2799,Z2799⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3858,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1307,(R (R Z4809 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2200 108),Z6365,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2946,Z6996,Z2946,Z2946⟩⟩,⟨⟨Z670,Z4130,Z670,Z670⟩,⟨Z1507,Z5145,Z1507,Z1507⟩,⟨Z2411,Z6525,Z2411,Z2411⟩,⟨(R (R Z3208 u110 110) u128 128),Z7147,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R Z909 u2 2),Z4408,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1643,Z5918,Z1643,Z1643⟩,⟨(R u116 Z2626 116),(R Z6709 u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3401,Z7517,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3722,Z7745,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1145 u85 85),Z4682,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1986 101),Z6116,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2829 u39 39),(R Z6883 u128 128),(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z3976 u8 8) u72 72) u76 76),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2266 108),(R Z6399 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2981 121),Z7034,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z724,Z4242,Z724,Z724⟩,⟨Z1529,Z5221,Z1529,Z1529⟩,⟨(R u46 Z2437 46),Z6561,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3265,Z7318,Z3265,Z3265⟩⟩,⟨⟨Z935,Z4462,Z935,Z935⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z5992,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u116 Z2685 116),Z6734,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3463,Z7543,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3780,Z7794,(R u65 Z125 65)⟩,⟨Z1193,Z4730,Z1193,Z1193⟩,⟨Z2058,Z6160,Z2058,Z2058⟩,⟨Z2862,Z6923,Z2862,Z2862⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4004 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1398 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R Z6473 u24 24),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u116 Z3093 116),Z7086,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u80 Z760 80),Z4312,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1548,Z5497,Z1548,Z1548⟩,⟨Z2548,Z6591,Z2548,Z2548⟩,⟨Z3281,Z7353,Z3281,Z3281⟩⟩,⟨⟨(R u116 Z1019 116),(R Z4516 u36 36),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1817,Z6031,Z1817,Z1817⟩,⟨(R u37 Z2706 37),Z6774,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3543,(R Z7643 u24 24),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3822,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1245,(R (R Z4766 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u46 Z2122 46),Z6264,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 Z2926 57),(R Z6972 u24 24),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z630,(R (R Z4036 u8 8) u72 72),Z630,Z630⟩,⟨(R u21 Z1461 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6494,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u121 Z3150 121),Z7120,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z830,Z4352,Z830,Z830⟩,⟨(R u91 Z1585 91),(R Z5759 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2580 116),Z6622,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3351,Z7390,Z3351,Z3351⟩⟩,⟨⟨(R u21 Z1046 21),Z4552,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u116 Z1860 116),Z6061,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2755,(R Z6821 u24 24),Z2755,Z2755⟩,⟨Z3613,(R Z7680 u24 24),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,Z7724,(R u65 Z27 65)⟩,⟨Z1133,Z4659,Z1133,Z1133⟩,⟨(R u101 Z1901 101),Z6093,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2803,Z6853,Z2803,Z2803⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3862,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1344,(R (R Z4814 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2209,Z6370,Z2209,Z2209⟩,⟨(R u57 Z2950 57),Z7001,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4139,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1511,Z5159,Z1511,Z1511⟩,⟨Z2418,(R Z6531 u128 128),Z2418,Z2418⟩,⟨Z3219,Z7164,Z3219,Z3219⟩⟩,⟨⟨Z914,Z4416,Z914,Z914⟩,⟨(R Z1654 u128 128),Z5954,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2639,Z6715,Z2639,Z2639⟩,⟨Z3432,Z7522,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3745,Z7761,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1160 21),Z4700,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1996 101),Z6125,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2839,Z6890,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z3984 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1381 91),(R (R Z4845 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R Z2273 u76 76) 108),(R Z6451 u24 24),(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7056 u24 24),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z742,Z4260,Z742,Z742⟩,⟨Z1535,Z5425,Z1535,Z1535⟩,⟨(R u108 Z2466 108),(R Z6565 u128 128),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3269,(R Z7335 u24 24),Z3269,Z3269⟩⟩,⟨⟨(R u91 Z967 91),(R Z4476 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1761,Z5998,Z1761,Z1761⟩,⟨(R u116 Z2690 116),Z6739,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3495,Z7559,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3787,Z7810,(R u65 Z130 65)⟩,⟨(R Z1197 u85 85),(R (R Z4753 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2062 u72 72),(R Z6168 u128 128),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u116 Z2886 116),Z6930,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4011 u8 8) u36 36) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2325 u110 110),(R Z6481 u24 24),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 Z3112 57),Z7093,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,Z4324,Z768,Z768⟩,⟨Z1553,Z5530,Z1553,Z1553⟩,⟨Z2560,(R Z6597 u128 128),Z2560,Z2560⟩,⟨Z3285,Z7360,Z3285,Z3285⟩⟩,⟨⟨Z1026,Z4528,Z1026,Z1026⟩,⟨Z1848,Z6045,Z1848,Z1848⟩,⟨(R u37 Z2714 37),(R Z6794 u24 24),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3572,(R Z7650 u24 24),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z247,Z3826,Z247,Z247⟩,⟨(R Z1251 u72 72),(R (R Z4777 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u74 Z2152 74),Z6287,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2930 121),(R Z6979 u24 24),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4043 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1483,(R Z4919 u76 76),Z1483,Z1483⟩,⟨Z2382,Z6501,Z2382,Z2382⟩,⟨(R u46 Z3166 46),(R Z7127 u128 128),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u65 Z859 65),Z4360,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1592 91),(R Z5784 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2584,(R Z6626 u128 128),Z2584,Z2584⟩,⟨Z3372,(R Z7397 u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z4574 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6065,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2766,(R (R Z6828 u24 24) u128 128),Z2766,Z2766⟩,⟨Z3619,(R (R Z7687 u24 24) u128 128),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43008 ok43008)
