import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s33957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 57349) (lf 57349)) (node (lf 2751782947) (lf 123158187999296) (lf 2751782947) (lf 2751782947)) (node (lf 15369674953) (lf 9372063007504822370404) (lf 15369674953) (lf 15369674953)) (node (lf 140203907735783) (lf 6493992588950267789338) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 147337511141389) (lf 3309935) (lf 147337511141389) (lf 147337511141389)) (node (lf 130304812884133) (lf 9150359763266782461976) (lf 130304812884133) (lf 130304812884133)) (node (lf 135254830145746) (lf 936847139521822752) (lf 135254830145746) (lf 135254830145746)) (node (lf 1859795) (lf 9445723845626832846880) (lf 1859795) (lf 1859795))) (node (node (lf 10404369013426501148690) (lf 109961767116830) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1098981675520925874) (lf 8486285987109820284958) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 140202833862875) (lf 1062971569863491678) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224653533) (lf 130856648556636) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581619609754) (lf 123155772080156) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139100906021037) (lf 8264979113515059462196) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547813) (lf 8707863076682223829000) (lf 16443547813) (lf 16443547813)) (lf 141304224751809))) (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 131955757547606) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486246157188972610) (lf 16577003528) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 70926084202605) (lf 103364428267546) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 221203) (lf 3441023) (lf 221203) (lf 221203)) (node (lf 131403519221927) (lf 7896161310237346398232) (lf 131403519221927) (lf 131403519221927)) (node (lf 1549304248956256280) (lf 1071955128611618852) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16443416757) (lf 130852890460196) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241361947) (lf 1116991672963498036) (lf 6241361947) (lf 6241361947)) (node (lf 2023591) (lf 1035937876733116456) (lf 2023591) (lf 2023591)) (node (lf 53332690051105) (lf 6493947543058389352456) (lf 53332690051105) (lf 53332690051105)) (node (lf 115457138711704186634747966) (lf 9445795929609149972560) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10625756967207516225560) (lf 98967321215016) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808193998979228) (lf 9298167921729048674362) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8120999977) (lf 6051252709085342334988) (lf 8120999977) (lf 8120999977)) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3293515) (lf 11074117765) (lf 11074117765)) (node (lf 1342130966160048162) (lf 139654889193596) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16040730831) (lf 9395658764) (lf 16040730831) (lf 16040730831)) (node (lf 8657969201) (lf 8781641055673546145818) (lf 8657969201) (lf 8657969201))) (node (node (lf 10268893331) (lf 12886040640) (lf 10268893331) (lf 10268893331)) (node (lf 11215908654132681343016) (lf 8264852999531353325596) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16846119067) (lf 12616958003) (lf 16846119067) (lf 16846119067)) (node (lf 8523849851) (lf 120958090969136) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506840682651) (lf 1117024657037197379) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 963880282963492908) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212113) (lf 6936714436824497684488) (lf 123710025212113) (lf 123710025212113)) (lf 2105473)) (node (node (lf 1335331) (lf 117659287601196) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 1117010368754810966) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 96766418878476) (lf 1941613) (lf 1941613)) (lf 3211535))) (node (node (node (lf 92919001325703) (lf 3342685) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 7084261376612771282968) (lf 26941055082509) (lf 26941055082509)) (node (lf 131955422773448) (lf 806241100657721370) (lf 131955422773448) (lf 131955422773448)) (node (lf 9445818464107209818288) (lf 103364830920736) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 101715631349897) (lf 783709902542848024) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564880044) (lf 1035937875927810076) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103322218653) (lf 15838666860) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727731888189) (lf 9445732861622180626480) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 52229017165851) (lf 123155503644696) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311931) (lf 8855301942174068244526) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772459235) (lf 8781496930589865377800) (lf 15772459235) (lf 15772459235)) (lf 70926621089889)) (node (node (lf 99517413499043) (lf 136351119769646) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744801) (lf 9150593983432754987092) (lf 141300197744801) (lf 141300197744801)) (node (lf 139104396091565) (lf 8707800028486463782924) (lf 139104396091565) (lf 139104396091565)) (lf 3326235)))) (node (node (node (node (lf 155655) (lf 3211569) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 138551351017536) (lf 15503532199) (lf 15503532199)) (node (lf 14228717700) (lf 9372081028500401651824) (lf 14228717700) (lf 14228717700)) (node (lf 140203907735727) (lf 8191093043734633545754) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 94567463469188) (lf 3539315) (lf 94567463469188) (lf 94567463469188)) (node (lf 1062952877965025444) (lf 6862999526919656341528) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6510272597) (lf 1062947929088426016) (lf 6510272597) (lf 6510272597)) (node (lf 8389599349) (lf 7674638258362913259556) (lf 8389599349) (lf 8389599349))) (node (node (lf 6862900449933387776138) (lf 1134993976845107230) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515699) (lf 9150593953745941037086) (lf 1515699) (lf 1515699)) (node (lf 140202833862815) (lf 5682227753418909384712) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527037) (lf 140752387571806) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 18144022470681) (lf 139648446742556) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557073053) (lf 8855301945472603127860) (lf 106115557073053) (lf 106115557073053)) (node (lf 135255904018658) (lf 9445795890026731372552) (lf 135255904018658) (lf 135255904018658)) (lf 141303956250849))) (node (node (node (lf 1335443) (lf 3178813) (lf 1335443) (lf 1335443)) (node (lf 101716705222793) (lf 136354475212896) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925339) (lf 999897532694511624) (lf 1925339) (lf 1925339)) (node (lf 7584211025) (lf 120956614574106) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161207443) (lf 3309953) (lf 14161207443) (lf 14161207443)) (node (lf 130853696299174) (lf 9298113859841822457880) (lf 130853696299174) (lf 130853696299174)) (node (lf 8255152219) (lf 16577331248) (lf 8255152219) (lf 8255152219)) (node (lf 2089207) (lf 8707800041680603316260) (lf 2089207) (lf 2089207))) (node (node (lf 2214830093) (lf 1080969473014235200) (lf 2214830093) (lf 2214830093)) (node (lf 3825639449) (lf 8855464068462118993960) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329681) (lf 8117261021547782684680) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358985951) (lf 9445732885811436437596) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123705863954589) (lf 117659019165736) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341807) (lf 1117002671636545600) (lf 4228341807) (lf 4228341807)) (node (lf 7449976939) (lf 7674566187574735667212) (lf 7449976939) (lf 7449976939)) (lf 3211529))) (node (node (node (lf 73735) (lf 3244369) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 6641530511643681980440) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756686) (lf 936847138179645452) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192107217) (lf 9445732849527552720922) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546515) (lf 15033524320) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783085) (lf 8486258964412544385052) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839366271999406669852) (lf 999902483382517820) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114833147) (lf 140749300564016) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914654638221) (lf 1144050653250650179) (lf 103914654638221) (lf 103914654638221)) (node (lf 4094124059) (lf 8265096202707324796972) (lf 4094124059) (lf 4094124059)) (node (lf 123710025113761) (lf 8191093033839028895752) (lf 123710025113761) (lf 123710025113761)) (lf 70927023808625)) (node (node (lf 1017911383462019235) (lf 131952938975276) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 35738356162593) (lf 1035953272043389028) (lf 35738356162593) (lf 35738356162593)) (node (lf 13429788193594314408036) (lf 8707655913298387664908) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326223))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416781) (lf 9150296712871999160344) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 936847139119169562) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 114359947362336) (lf 2023669) (lf 2023669))) (node (node (lf 101165338640520) (lf 1134990678310223896) (lf 101165338640520) (lf 101165338640520)) (node (lf 483379) (lf 9298167905236374257692) (lf 483379) (lf 483379)) (node (lf 1135030266232520860) (lf 17181335680) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889361469) (lf 122058407919676) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 2080595991) (lf 138548666662936) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860061) (lf 1026930677881012270) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772442787) (lf 129751499767816) (lf 15772442787) (lf 15772442787)) (lf 116061638510497148659695712)) (node (node (lf 125905692598437) (lf 105565196386356) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728433) (lf 9150593984532266614870) (lf 141300197728433) (lf 141300197728433)) (node (lf 1135039063399415980) (lf 8781641047976964751372) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3244321)))) (node (node (node (node (lf 548883) (lf 3326257) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 15302459492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399305) (lf 1112473779482869768) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762366017742) (lf 6936768489915630878746) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5301854215) (lf 3219847) (lf 5301854215) (lf 5301854215)) (node (lf 8707709976289488437388) (lf 9297969744653746339864) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510272537) (lf 806241101328810020) (lf 6510272537) (lf 6510272537)) (node (lf 16712114405) (lf 8781442902787499622436) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618172539877081226) (lf 1035922481624170540) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023609) (lf 8412499016312405999656) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161194654) (lf 76974940848136) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131196) (lf 8191345275000580702288) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53328528793625) (lf 105563719991326) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905971885) (lf 9150593965840568942644) (lf 139100905971885) (lf 139100905971885)) (node (lf 7584145509) (lf 6936669403027247153164) (lf 7584145509) (lf 7584145509)) (lf 9482770506747171700928))) (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 828755251310133384) (lf 136354743648356) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 1153057303420731400) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 140747824168986) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3557007385) (lf 10470121500) (lf 3557007385) (lf 3557007385)) (node (lf 1450033) (lf 9298122867041077215256) (lf 1450033) (lf 1450033)) (node (lf 14967087323) (lf 1112503468981616688) (lf 14967087323) (lf 14967087323)) (node (lf 991349) (lf 8781641061171104284708) (lf 991349) (lf 991349))) (node (node (lf 51129505521677) (lf 136352864755832) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526453) (lf 9150666016837537234984) (lf 12953526453) (lf 12953526453)) (node (lf 6510321697) (lf 9445426594857286320136) (lf 6510321697) (lf 6510321697)) (node (lf 140204578824415) (lf 8781713150650979549278) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123705863938201) (lf 131952670539816) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341855) (lf 9371954901322555981888) (lf 8523341855) (lf 8523341855)) (node (lf 876643) (lf 9445453618654073847820) (lf 876643) (lf 876643)) (lf 3326217))) (node (node (node (lf 11208302727) (lf 3211609) (lf 11208302727) (lf 11208302727)) (node (lf 7315267629) (lf 7895909108658213191704) (lf 7315267629) (lf 7315267629)) (node (lf 1513271053890756686) (lf 999897532962947084) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507191877809) (lf 90170691190816) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429642887) (lf 16107266160) (lf 14429642887) (lf 14429642887)) (node (lf 132504104607919) (lf 8264916049926136627228) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441811996) (lf 13959618640) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816747) (lf 8781587024572645507120) (lf 17114816747) (lf 17114816747))) (node (node (lf 846764701413228684) (lf 92369177608216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138001394393243) (lf 9371954890327439704108) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345474209) (lf 96766150443016) (lf 141302345474209) (lf 141302345474209)) (lf 70927023743041)) (node (node (lf 55528894341157) (lf 98967723868206) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567457) (lf 1117019164847833190) (lf 70922862567457) (lf 70922862567457)) (node (lf 13429788193594314358828) (lf 8781496932788888633356) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3277077))) (node (node (node (lf 7379454317793297612932) (lf 3195245) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477723149) (lf 8486258962213521129496) (lf 59927477723149) (lf 59927477723149)) (node (lf 981902380739747986) (lf 1062947928685772826) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007219) (lf 130852622024736) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 954848892238331932) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466531) (lf 9150666010240467468316) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 1112511167710609488) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658288700) (lf 8781641074365243818044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521357615255) (lf 94568469331996) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899919622172) (lf 9150593962542034059310) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7852630117) (lf 8191291192222633558024) (lf 7852630117) (lf 7852630117)) (lf 141304359002337)) (node (node (lf 125906229502117) (lf 136351522422836) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695649) (lf 9298240000213807661152) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826572574823) (lf 9445732841830971326476) (lf 69826572574823) (lf 69826572574823)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 17047289982) (lf 2751766537) (lf 2751766537)) (node (lf 876623) (lf 806241099449761800) (lf 876623) (lf 876623)) (node (lf 9372026984762097385646) (lf 8191147086930162090010) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 148439304617990) (lf 3539325) (lf 148439304617990) (lf 148439304617990)) (node (lf 7449485359) (lf 963880281621315608) (lf 7449485359) (lf 7449485359)) (node (lf 8120868889) (lf 936847139790258212) (lf 8120868889) (lf 8120868889)) (node (lf 16980549845) (lf 114360215797796) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537319477275) (lf 1008901983371526190) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564839) (lf 8265006128515753967656) (lf 1564839) (lf 1564839)) (node (lf 1843297) (lf 8707493781512778776584) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 8707863116264642429008) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 53330676293657) (lf 138549069316126) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697964) (lf 9298276004821570879540) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7584145449) (lf 8191048000041778364428) (lf 7584145449) (lf 7584145449)) (lf 9482761497348356702400))) (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 7181131821) (lf 138554572243056) (lf 7181131821) (lf 7181131821)) (node (lf 7449862223) (lf 1112477078286237708) (lf 7449862223) (lf 7449862223)) (node (lf 70926084186193) (lf 8781587012478017601562) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10182981046451145162756) (lf 11678081070) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 62125695688745) (lf 9298239960631389061144) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967070931) (lf 1071955129416925232) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284664) (lf 103365904662576) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241624093) (lf 1117015862219309152) (lf 6241624093) (lf 6241624093)) (node (lf 12953526441) (lf 9371729710346070769708) (lf 12953526441) (lf 12953526441)) (node (lf 8657838161) (lf 7674566185375712411656) (lf 8657838161) (lf 8657838161)) (lf 9445881521099734106302)) (node (node (lf 1008894837821505688) (lf 98967589650476) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114341567) (lf 9372026958916594040896) (lf 17114341567) (lf 17114341567)) (node (lf 16846266603) (lf 8117306059743079727116) (lf 16846266603) (lf 16846266603)) (lf 3260685))) (node (node (node (lf 1188963496369373188) (lf 3195229) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4094009357) (lf 6346391613663047041048) (lf 4094009357) (lf 4094009357)) (node (lf 132506252353743) (lf 1153019920293822476) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419117745) (lf 7674638256163890004000) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 270361) (lf 17046790270) (lf 270361) (lf 270361)) (node (lf 132504104607913) (lf 9150395794262824747036) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103053766869) (lf 14899634270) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846119099) (lf 8781641067768174051376) (lf 16846119099) (lf 16846119099))) (node (node (lf 990895282651873420) (lf 102264782405656) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1126003273486450842) (lf 9297969756748374245422) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214564941984) (lf 8707655911099364409352) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889590849)) (node (node (lf 88255274414894044026257412) (lf 123156980039726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268019740704) (lf 1144050658216755320) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130307900350637) (lf 129751768203276) (lf 130307900350637) (lf 130307900350637)) (lf 3195163))) (node (node (node (lf 1269899) (lf 3342701) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 7822194189957278826520) (lf 103915728511117) (lf 103915728511117)) (node (lf 16443482325) (lf 846775146974248992) (lf 16443482325) (lf 16443482325)) (node (lf 2023603) (lf 9445669802431304302624) (lf 2023603) (lf 2023603))) (node (node (lf 10404224882845128286226) (lf 774706006654812190) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4094074917) (lf 9372062967922403770396) (lf 4094074917) (lf 4094074917)) (node (lf 69825364418591) (lf 1153035865829670992) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180221) (lf 130855843250256) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365609119) (lf 105563585773596) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187741) (lf 9371981913024715604014) (lf 106115557187741) (lf 106115557187741)) (node (lf 15369789605) (lf 8191345235418162102280) (lf 15369789605) (lf 15369789605)) (lf 141304358904001)) (node (node (lf 8412526037914533249156) (lf 131953878499386) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595545760) (lf 8855473108646722584676) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 110620845065368920025317422) (lf 6936696432321592819738) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3326245))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (node (lf 11342766243) (lf 125357211287616) (lf 11342766243) (lf 11342766243)) (node (lf 14295834757) (lf 9150666050922397696102) (lf 14295834757) (lf 14295834757)) (node (lf 132507192058063) (lf 90170288537626) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1206988891270258692) (lf 3342703) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130303739076749) (lf 9297933715856727310360) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553951382) (lf 990890335050367008) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859763) (lf 8781713116566119088160) (lf 1859763) (lf 1859763))) (node (node (lf 87421711769747) (lf 963857191004717086) (lf 87421711769747) (lf 87421711769747)) (node (lf 1098979476296319140) (lf 8855220868584682405918) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862871) (lf 1153043562411065438) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653501) (lf 140752253354076) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999903581619609750) (lf 131951865233436) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139100906021021) (lf 8855274923874838855732) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099008066820260004) (lf 8781650052977196253192) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224686305))) (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 101716705222821) (lf 125359358771296) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794255) (lf 936847137911209992) (lf 1794255) (lf 1794255)) (node (lf 62129856946257) (lf 8117414153830718210074) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (node (lf 131404458762415) (lf 8265096191712208519192) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794139) (lf 1153019921904435236) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 140748495257636) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025421) (lf 1080966174479351866) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023575) (lf 1080973873006903336) (lf 2023575) (lf 2023575)) (node (lf 6510338129) (lf 6936669400828223897608) (lf 6510338129) (lf 6510338129)) (node (lf 115457138711704186634616894) (lf 9445804936808404729936) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625756967207516209176) (lf 102265856147496) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592315) (lf 9298239979323086733370) (lf 4362592315) (lf 4362592315)) (node (lf 8121098281) (lf 6493974566855176880140) (lf 8121098281) (lf 8121098281)) (lf 3318163))) (node (node (node (lf 1155205) (lf 3342667) (lf 1155205) (lf 1155205)) (node (lf 1342130966965370924) (lf 5829873772398985314328) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16040845519) (lf 12013633548) (lf 16040845519) (lf 16040845519)) (node (lf 7583965233) (lf 9445723842328297963546) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671562903) (lf 1638539) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126824) (lf 6420223628153316507676) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9224371956933029675162) (lf 12617932860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 122057602613296) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 1135039056821846128) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622809) (lf 1008916279237279788) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490653) (lf 90169080578056) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841401)) (node (node (lf 303139) (lf 123156845821996) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 1117015866312949856) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930667) (lf 7674638245168773726220) (lf 68727060930667) (lf 68727060930667)) (lf 3244303))) (node (node (node (lf 110511187370119) (lf 3162463) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416805) (lf 7822131139562495524888) (lf 59926672416805) (lf 59926672416805)) (node (lf 131956429430990) (lf 1112485875318915098) (lf 131956429430990) (lf 131956429430990)) (node (lf 1153054011731607728) (lf 8117414157129253093408) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 828750302635278472) (lf 864774700667502616) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1080969475564880040) (lf 1117002669220626460) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 139103053717661) (lf 16577822828) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889558125) (lf 8781713125362212110384) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2214846487) (lf 125354526933016) (lf 2214846487) (lf 2214846487)) (node (lf 33539064504349) (lf 9298023799943902789678) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789603) (lf 114358336749576) (lf 15369789603) (lf 15369789603)) (lf 70926621089857)) (node (node (lf 125905692565667) (lf 138550143057966) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557171377) (lf 9150666041026793046100) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104127590573) (lf 8781587004781436207116) (lf 139104127590573) (lf 139104127590573)) (lf 3490079)))) (node (node (node (node (lf 286727) (lf 3244337) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 139650862661696) (lf 11745419427) (lf 11745419427)) (node (lf 15302459524) (lf 806221308240166920) (lf 15302459524) (lf 15302459524)) (node (lf 132507191861423) (lf 8707601877799440515098) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 94568470126730) (lf 3252619) (lf 94568470126730) (lf 94568470126730)) (node (lf 1062946280693858444) (lf 900818891721572376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120885333) (lf 1112518861070893088) (lf 8120885333) (lf 8120885333)) (node (lf 8121131061) (lf 8117360116132747804708) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043492070650799079562) (lf 1144001176099864606) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564857) (lf 7084324435803647606824) (lf 1564857) (lf 1564857)) (node (lf 140202699579551) (lf 5903588682303826657288) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664395965) (lf 130857722298476) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 35736342749213) (lf 94568603549726) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472877) (lf 1117002670831239220) (lf 139101174472877) (lf 139101174472877)) (node (lf 1108016365720846502) (lf 9445804897225986129928) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 141303956119745))) (node (node (node (lf 729663413244969092) (lf 3195197) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 6789194545579406164104) (lf 138553498501216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794187) (lf 1062947927477813256) (lf 1794187) (lf 1794187)) (node (lf 7584210993) (lf 122056126218266) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161240211) (lf 1138755) (lf 14161240211) (lf 14161240211)) (node (lf 130854635831471) (lf 9371900836136794882072) (lf 130854635831471) (lf 130854635831471)) (node (lf 6241869851) (lf 936845484885434416) (lf 6241869851) (lf 6241869851)) (node (lf 2023655) (lf 8781587017975575740452) (lf 2023655) (lf 2023655))) (node (node (lf 4093911069) (lf 1116998270033264704) (lf 4093911069) (lf 4093911069)) (node (lf 8120639541) (lf 9150611973642008690728) (lf 8120639541) (lf 8120639541)) (node (lf 53332689952801) (lf 8191047997842755108872) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358887647) (lf 8781713149551467921500) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677910169) (lf 123156577386536) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 8855446067257749012544) (lf 4228341791) (lf 4228341791)) (node (lf 8255283307) (lf 8117288045344570212364) (lf 8255283307) (lf 8255283307)) (lf 3227913))) (node (node (node (lf 188423) (lf 3260753) (lf 188423) (lf 188423)) (node (lf 3288703013) (lf 7084252369413516525592) (lf 3288703013) (lf 3288703013)) (node (lf 184724396580942) (lf 1112503466565697548) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107185) (lf 8781713113267584204826) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642899) (lf 15033172035) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849709) (lf 9150341751067296202780) (lf 132503030849709) (lf 132503030849709)) (node (lf 105181121531399715726983196) (lf 1062952878165819452) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980599019) (lf 8117504237917893689392) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682637) (lf 1144052853146370172) (lf 121506840682637) (lf 121506840682637)) (node (lf 8254873627) (lf 9150539918246993887276) (lf 8254873627) (lf 8254873627)) (node (lf 141302345490593) (lf 8707601867903835865096) (lf 141302345490593) (lf 141302345490593)) (lf 70927023808609)) (node (node (lf 1351717) (lf 136350985551916) (lf 1351717) (lf 1351717)) (node (lf 35738222010401) (lf 1080989268317175908) (lf 35738222010401) (lf 35738222010401)) (node (lf 13429734148749317144620) (lf 9445525676248111906828) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178773))) (node (node (node (lf 756688309476966532) (lf 3211625) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538124849165) (lf 9297870665461944008728) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916691) (lf 1112503467505221658) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 120957017227296) (lf 2056437) (lf 2056437))) (node (node (lf 828750302635278472) (lf 1134990677303123992) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417811) (lf 8486529180390187106332) (lf 417811) (lf 417811)) (node (lf 1135028616763703452) (lf 17181892736) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329366109) (lf 129754989428796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4228112411) (lf 139648178307096) (lf 4228112411) (lf 4228112411)) (node (lf 68723839311925) (lf 1035937877135769646) (lf 68723839311925) (lf 68723839311925)) (node (lf 1053968771944571042) (lf 130851011411976) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 116061638510494949099438144)) (node (node (lf 125906229469349) (lf 123157382692916) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728417) (lf 9150612004428334268512) (lf 141300197728417) (lf 141300197728417)) (node (lf 1135037413930598572) (lf 9445723834631716569100) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3277089)))) (node (node (node (node (lf 548899) (lf 3375413) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 15436677222) (lf 1384489) (lf 1384489)) (node (lf 13960290440) (lf 806232303356608520) (lf 13960290440) (lf 13960290440)) (node (lf 9372026984762366017710) (lf 96767358402586) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5301985311) (lf 3375485) (lf 5301985311) (lf 5301985311)) (node (lf 1433647) (lf 8265006119719660945432) (lf 1433647) (lf 1433647)) (node (lf 8120885273) (lf 846775147242684452) (lf 8120885273) (lf 8120885273)) (node (lf 16712114389) (lf 103365099356196) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286173) (lf 1080958477897957420) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 9150368779262130241576) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161129118) (lf 7674476113383164837896) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345000124) (lf 8707854109065387671632) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53330676293663) (lf 123155906297886) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905971869) (lf 9298167918430513791028) (lf 139100905971869) (lf 139100905971869)) (node (lf 8121016421) (lf 84671790792716) (lf 8121016421) (lf 8121016421)) (lf 9482770506747171569856))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 828759099802173576) (lf 138553766936676) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6376005711) (lf 806229005090111500) (lf 6376005711) (lf 6376005711)) (node (lf 8657969261) (lf 8117504225823265783834) (lf 8657969261) (lf 8657969261))) (node (node (lf 5704687641) (lf 10604339230) (lf 5704687641) (lf 5704687641)) (node (lf 26941189365801) (lf 9371909843336049639448) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853203) (lf 990890336124108848) (lf 14832853203) (lf 14832853203)) (node (lf 1056889) (lf 9445723847825856102436) (lf 1056889) (lf 1056889))) (node (node (lf 51131384602653) (lf 1008923973604081750) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622761) (lf 7084333445201925619756) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313297) (lf 6051252706886319079432) (lf 70925010313297) (lf 70925010313297)) (node (lf 140204578824383) (lf 9445795937305731367006) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123708011454621) (lf 136350717116456) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575611) (lf 9150611986836148224064) (lf 12953575611) (lf 12953575611)) (node (lf 1007723) (lf 6493992581253686394892) (lf 1007723) (lf 1007723)) (lf 3178765))) (node (node (node (lf 91269532549255) (lf 3227993) (lf 91269532549255) (lf 91269532549255)) (node (lf 4094009381) (lf 8264843990133075312664) (lf 4094009381) (lf 4094009381)) (node (lf 184725470445649) (lf 1062947927746248716) (lf 184725470445649) (lf 184725470445649)) (node (lf 141303419347153) (lf 8191093047033168429088) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7895918115861830975622) (lf 16107044931) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 6641611578635998052380) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709890978005) (lf 16577593424) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816731) (lf 9445669811227397324848) (lf 17114816731) (lf 17114816731))) (node (node (lf 990879889489084556) (lf 94568200896536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 855787295844221082) (lf 9150611975841031946284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345375905) (lf 7674638242969750470664) (lf 141302345375905) (lf 141302345375905)) (lf 70927023611969)) (node (node (lf 88253503491431971867082756) (lf 102266258800686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862469153) (lf 1117024662405972080) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507057873125) (lf 114358605185036) (lf 132507057873125) (lf 132507057873125)) (lf 3293461))) (node (node (node (lf 900812294652502150) (lf 3244397) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103915728511141) (lf 9150341748868272947224) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 1153019921233346586) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 140748226822176) (lf 2056439) (lf 2056439))) (node (node (lf 50029859676187) (lf 963856091493089308) (lf 50029859676187) (lf 50029859676187)) (node (lf 1466515) (lf 9298239962830412316700) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 1062963873282097232) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768221) (lf 120960238452816) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 105014166282395) (lf 95667980976156) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 8486529190285791756334) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7315693605) (lf 8707800026287440527368) (lf 7315693605) (lf 7315693605)) (lf 141304359002305)) (node (node (lf 6641602578041397330052) (lf 138550545711156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197630113) (lf 9372026976508780085344) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129856897071) (lf 8781713105571002810380) (lf 62129856897071) (lf 62129856897071)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 3288670217) (lf 123159530176596) (lf 3288670217) (lf 3288670217)) (node (lf 745539) (lf 1112485874110955528) (lf 745539) (lf 745539)) (node (lf 9372022478413690945710) (lf 8707655920994969059354) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 148439304618014) (lf 3359103) (lf 148439304618014) (lf 148439304618014)) (node (lf 385063) (lf 1008916277895102488) (lf 385063) (lf 385063)) (node (lf 8120967193) (lf 990890335318802468) (lf 8120967193) (lf 8120967193)) (node (lf 16980549813) (lf 120957285662756) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521691) (lf 1116988373153112110) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564823) (lf 8412580081105698816040) (lf 1564823) (lf 1564823)) (node (lf 6510338141) (lf 8781280757807751200776) (lf 6510338141) (lf 6510338141)) (node (lf 2089087) (lf 8781650092559614853200) (lf 2089087) (lf 2089087))) (node (node (lf 10625612834976808796184) (lf 139648580960286) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697948) (lf 8265006138411358617658) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8121016361) (lf 8707556834106585333772) (lf 8121016361) (lf 8121016361)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3162443) (lf 9463472261) (lf 9463472261)) (node (lf 7181131823) (lf 139654083887216) (lf 7181131823) (lf 7181131823)) (node (lf 778319) (lf 806234502648332300) (lf 778319) (lf 778319)) (node (lf 70926084186161) (lf 9445669799132769419290) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10182981059645553180690) (lf 12080734260) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 62126769446959) (lf 9298275989428408090648) (lf 62126769446959) (lf 62126769446959)) (node (lf 16846151899) (lf 1153018270220443696) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 8707709976285125509168) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569869) (lf 1135030260728823904) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526425) (lf 8264952087519248678956) (lf 12953526425) (lf 12953526425)) (node (lf 6510223393) (lf 8117288043145546956808) (lf 6510223393) (lf 6510223393)) (lf 9445881521099733975230)) (node (node (lf 1008911880453079196) (lf 105564659515436) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325103) (lf 9298276011418640646208) (lf 12819325103) (lf 12819325103)) (node (lf 16040943843) (lf 8191093036038052151308) (lf 16040943843) (lf 16040943843)) (lf 3293453))) (node (node (node (lf 1188972292462395396) (lf 3244381) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7315365933) (lf 6420178589958019465240) (lf 7315365933) (lf 7315365933)) (node (lf 132506252353737) (lf 1153057303689166860) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011731837136) (lf 8117360113933724549152) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 204809) (lf 702645114081869848) (lf 204809) (lf 204809)) (node (lf 864788446912544936) (lf 8265006121918684200988) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510733455517) (lf 16577708126) (lf 121510733455517) (lf 121510733455517)) (node (lf 9372081034554964132026) (lf 9445723854422925869104) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990895282853224588) (lf 105563317338136) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1126004372998078618) (lf 7084387489496965791790) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564843680) (lf 8781442887394336833544) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70926889525345)) (node (node (lf 88255274414894044227608580) (lf 125356003328046) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691421857) (lf 8265105231896812109908) (lf 106115691421857) (lf 106115691421857)) (node (lf 139104127639725) (lf 130851279847436) (lf 139104127639725) (lf 139104127639725)) (lf 3244315))) (node (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 8264916047727113371672) (lf 130304812916909) (lf 130304812916909)) (node (lf 134155184283858) (lf 10737836064) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056419) (lf 8191345248612301635616) (lf 2056419) (lf 2056419))) (node (node (lf 10404368998033204142098) (lf 783713205909569566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93091568025198314593337380) (lf 9372080982320913285148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 105784551419033653416149022) (lf 999920075568562268) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067049149) (lf 140751448047696) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 855771900802187414) (lf 13423050780) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139101174472891) (lf 9150666020136072118318) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443613413) (lf 8707854069482969071624) (lf 16443613413) (lf 16443613413)) (lf 141304358772929)) (node (node (lf 8412526040113556504708) (lf 136351925076026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595480224) (lf 9150621013826612281444) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 110621361578709332567638062) (lf 87971265249306) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3162411))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 286725) (lf 286725)) (node (lf 11745435815) (lf 131954281152576) (lf 11745435815) (lf 11745435815)) (node (lf 15369576581) (lf 9298276037806919712880) (lf 15369576581) (lf 15369576581)) (node (lf 132507192058031) (lf 7674584209669826576410) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 774704907278172292) (lf 3391859) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812884109) (lf 9371720692151699734552) (lf 130304812884109) (lf 130304812884109)) (node (lf 135254360342678) (lf 999897534305124384) (lf 135254360342678) (lf 135254360342678)) (node (lf 1728691) (lf 9445795903220870905888) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 1008893187278503966) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098981675319574692) (lf 9371729702649489375262) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123710025162911) (lf 1071986465699643500) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224522429) (lf 129757271130206) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999903581552459926) (lf 136349911810076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557138589) (lf 9297996781644673400884) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449927779) (lf 9445732839631948070920) (lf 7449927779) (lf 7449927779)) (lf 141304224686273))) (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (node (lf 97318121808009) (lf 126458870415456) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925327) (lf 1112503466297262088) (lf 1925327) (lf 1925327)) (node (lf 62129856946225) (lf 8781496940485470027802) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5570256915) (lf 3539327) (lf 5570256915) (lf 5570256915)) (node (lf 104465417232550) (lf 8855392002071987912728) (lf 104465417232550) (lf 104465417232550)) (node (lf 6376104027) (lf 846775148047990832) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 8117504231320823922724) (lf 974951) (lf 974951))) (node (node (lf 51129237069837) (lf 1116994971498381370) (lf 51129237069837) (lf 51129237069837)) (node (lf 9076653869361316282518) (lf 1117002670025932840) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838175) (lf 84671522357256) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711701987074490430) (lf 8707863122861712195676) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88521357631641) (lf 105564391079976) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592303) (lf 9298276008120105762874) (lf 4362592303) (lf 4362592303)) (node (lf 1621361844068057128) (lf 6936696424625011425292) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3547567))) (node (node (node (lf 1351813) (lf 3178833) (lf 1351813) (lf 1351813)) (node (lf 1342130966965354530) (lf 6346382606463792283672) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 130856783577295) (lf 9396215820) (lf 130856783577295) (lf 130856783577295)) (node (lf 70926083956785) (lf 8707863086577828479002) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10268893319) (lf 14228217940) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333678124) (lf 900812294920142876) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1810525) (lf 12617441340) (lf 1810525) (lf 1810525)) (node (lf 8523833435) (lf 129754184122416) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506572230797) (lf 1135043454868357240) (lf 121506572230797) (lf 121506572230797)) (node (lf 9150449853405299277976) (lf 1080973873275338796) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212065) (lf 7674584199774221926408) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841393)) (node (node (lf 11208532131) (lf 125355869110316) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 1135030264822464608) (lf 17114325151) (lf 17114325151)) (node (lf 68727060930661) (lf 8117360102938608271372) (lf 68727060930661) (lf 68727060930661)) (lf 3260687))) (node (node (node (lf 110512261111943) (lf 3318163) (lf 110512261111943) (lf 110512261111943)) (node (lf 33538393350157) (lf 7895918115857467949080) (lf 33538393350157) (lf 33538393350157)) (node (lf 131956429430984) (lf 846775146571595802) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153054011597390000) (lf 8707709967489032486944) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 87971199107208) (lf 109961364463640) (lf 87971199107208) (lf 87971199107208)) (node (lf 1080969475564863656) (lf 8855446047466539712540) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1135030266232520916) (lf 15973376110) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889492573) (lf 114361826410556) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4228128799) (lf 131951596797976) (lf 4228128799) (lf 4228128799)) (node (lf 68723570860085) (lf 963880283097710638) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772475619) (lf 120955406614536) (lf 15772475619) (lf 15772475619)) (lf 70926620958785)) (node (node (lf 99517413531813) (lf 139649654702126) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557171361) (lf 9298239993616737894484) (lf 106115557171361) (lf 106115557171361)) (node (lf 1135039063399416036) (lf 9445669791436188024844) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178785)))) (node (node (node (node (lf 548871) (lf 3260721) (lf 548871) (lf 548871)) (node (lf 15503515811) (lf 14362935382) (lf 15503515811) (lf 15503515811)) (node (lf 125358554284164) (lf 1112466082901360648) (lf 125358554284164) (lf 125358554284164)) (node (lf 140203773485231) (lf 8781388854094412939290) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 774704907278172292) (lf 3449251) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877965025420) (lf 7822230218754297856024) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5839167513) (lf 1071955128343183392) (lf 5839167513) (lf 5839167513)) (node (lf 8389566517) (lf 8191147092427720228900) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618172539944263818) (lf 783720902490964012) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515687) (lf 6641611585233067819048) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194702) (lf 6051162634893771505672) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104127525053) (lf 140753327095916) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 53328528793629) (lf 95668115193886) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472861) (lf 9298122882434240004148) (lf 139101174472861) (lf 139101174472861)) (node (lf 135255434215590) (lf 5903651734897633214476) (lf 135255434215590) (lf 135255434215590)) (lf 141303419248833))) (node (node (node (lf 1089541) (lf 3277117) (lf 1089541) (lf 1089541)) (node (lf 828759099802173604) (lf 139653010145376) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925259) (lf 1071955126732570632) (lf 1925259) (lf 1925259)) (node (lf 70926084202577) (lf 129752707727386) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 945853788618670227) (lf 10201686040) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1071961176731410598) (lf 8265105198911463276568) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376087579) (lf 936847140595564592) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 8191345250811324891172) (lf 2023639) (lf 2023639))) (node (node (lf 6241394717) (lf 1135012668542779456) (lf 6241394717) (lf 6241394717)) (node (lf 4362543145) (lf 8855473075661373751336) (lf 4362543145) (lf 4362543145)) (node (lf 6510321745) (lf 8707556831907562078216) (lf 6510321745) (lf 6510321745)) (node (lf 141304358887615) (lf 9445795936206219739228) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123708011454623) (lf 125355600674856) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 9150593972437638709312) (lf 8523341883) (lf 8523341883)) (node (lf 893035) (lf 8191075021639542636556) (lf 893035) (lf 893035)) (lf 3260681))) (node (node (node (lf 319495) (lf 3293521) (lf 319495) (lf 319495)) (node (lf 4094042157) (lf 900805697581842456) (lf 4094042157) (lf 4094042157)) (node (lf 184725470322766) (lf 990890333708189708) (lf 184725470322766) (lf 184725470322766)) (node (lf 141303419363537) (lf 9445795899922336022554) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671546503) (lf 15301959780) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783081) (lf 6641602571436743295004) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861148) (lf 13959299123) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599003) (lf 8191291214212866113584) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719763613) (lf 85772107743256) (lf 121508719763613) (lf 121508719763613)) (node (lf 94905178124558541550665754) (lf 8855446056262632734764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474257) (lf 8781388844198808289288) (lf 141302345474257) (lf 141302345474257)) (lf 70927023808577)) (node (node (lf 55528357437477) (lf 138550008840236) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221944865) (lf 1117018065336205412) (lf 35738221944865) (lf 35738221944865)) (node (lf 13429788193594314407980) (lf 103363488743436) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3195157))) (node (node (node (lf 900803497552822404) (lf 3309929) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59927477723173) (lf 6420223625954293252120) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698602707) (lf 990890334647713818) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 122056528871456) (lf 2007267) (lf 2007267))) (node (node (lf 101165808427144) (lf 864776899690758172) (lf 101165808427144) (lf 101165808427144)) (node (lf 1482931) (lf 9150611967044938924060) (lf 1482931) (lf 1482931)) (node (lf 1135030266232471708) (lf 990906279244038224) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68726792364093) (lf 130854501072956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375596059) (lf 86871887822876) (lf 6375596059) (lf 6375596059)) (node (lf 68723839311917) (lf 1117002670428586030) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 140746616209416) (lf 1876069) (lf 1876069)) (lf 141304359002361)) (node (node (lf 125905424130181) (lf 125356405981236) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115288670369) (lf 9298185957018279116896) (lf 106115288670369) (lf 106115288670369)) (node (lf 1135039063399366828) (lf 8707863078881247084556) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3326241)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786647049) (lf 16107765872) (lf 26940786647049) (lf 26940786647049)) (node (lf 647235) (lf 1112477078017802248) (lf 647235) (lf 647235)) (node (lf 8855513644349823500462) (lf 7674638252865355120666) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 148437157003270) (lf 3391869) (lf 148437157003270) (lf 148437157003270)) (node (lf 401455) (lf 9150449835259330035736) (lf 401455) (lf 401455)) (node (lf 8120967253) (lf 12013830180) (lf 8120967253) (lf 8120967253)) (node (lf 16712114357) (lf 8117414159328276348964) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214830107) (lf 1116987274916986924) (lf 2214830107) (lf 2214830107)) (node (lf 1466535) (lf 9297942731852075089960) (lf 1466535) (lf 1466535)) (node (lf 9371954918370892693662) (lf 8117197971152999383048) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513899808129212) (lf 8781641085360360095824) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 35736342732825) (lf 131951999451166) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905906333) (lf 9150666023434607001652) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913040425) (lf 7674539165976971395084) (lf 6913040425) (lf 6913040425)) (lf 9482770506746634698944))) (node (node (node (lf 106501) (lf 3408193) (lf 106501) (lf 106501)) (node (lf 828759099802157192) (lf 136354877866086) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7449747535) (lf 1112473779751305228) (lf 7449747535) (lf 7449747535)) (node (lf 7584194641) (lf 8191291202118238208026) (lf 7584194641) (lf 7584194641))) (node (node (lf 5704687645) (lf 11275427880) (lf 5704687645) (lf 5704687645)) (node (lf 35737416622125) (lf 9150593950447406153752) (lf 35737416622125) (lf 35737416622125)) (node (lf 16846135515) (lf 1112511165563125808) (lf 16846135515) (lf 16846135515)) (node (lf 991289) (lf 8781650068370359042084) (lf 991289) (lf 991289))) (node (node (lf 4093878285) (lf 1144031962425442390) (lf 4093878285) (lf 4093878285)) (node (lf 12416622745) (lf 900815594528817196) (lf 12416622745) (lf 12416622745)) (node (lf 53332555735073) (lf 6493974564656153624584) (lf 53332555735073) (lf 53332555735073)) (node (lf 140203773386943) (lf 9445804944504986124382) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454617) (lf 138549740404776) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575599) (lf 9150666030031676768320) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 90169349013516) (lf 16040960235) (lf 16040960235)) (lf 3195149))) (node (node (node (lf 1122313) (lf 3277145) (lf 1122313) (lf 1122313)) (node (lf 3020201997) (lf 9150287705672744402968) (lf 3020201997) (lf 3020201997)) (node (lf 123709085573321) (lf 1071955127001006092) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419347121) (lf 8707601881097975398432) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1253401) (lf 16644137080) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 7084333436405832597532) (lf 132503030833321) (lf 132503030833321)) (node (lf 139103322218715) (lf 14764703795) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816699) (lf 8191345257408394657840) (lf 17114816699) (lf 17114816699))) (node (node (lf 990895282853224602) (lf 95667712540696) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1126004373065261234) (lf 9150666019036560490540) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1153045214564942032) (lf 8117360100739585015816) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926889590897)) (node (node (lf 88255274414894044227608610) (lf 105564793733166) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268288241712) (lf 1144046260170244208) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507057873069) (lf 120955675049996) (lf 132507057873069) (lf 132507057873069)) (lf 3326229))) (node (node (node (lf 900812294652502148) (lf 3260781) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318390243469) (lf 9371702677753190219800) (lf 97318390243469) (lf 97318390243469)) (node (lf 761941) (lf 806234503990509600) (lf 761941) (lf 761941)) (node (lf 2023651) (lf 8117504229121800667168) (lf 2023651) (lf 2023651))) (node (node (lf 50031738724379) (lf 1116978478823964700) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 9372026939125384740892) (lf 1482805) (lf 1482805)) (node (lf 69825498701855) (lf 1071971072536854608) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768189) (lf 122059750096976) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606352326811) (lf 98966515908636) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187765) (lf 9150611976940543574062) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906676963) (lf 8781587002582412951560) (lf 15906676963) (lf 15906676963)) (lf 141304358969537)) (node (node (lf 8412526040113757855906) (lf 105565599039546) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7121298999747529801888) (lf 9298276029010826690656) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826438291503) (lf 9445795892225754628108) (lf 69826438291503) (lf 69826438291503)) (lf 3260709)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 131955623329876) (lf 97318121824421) (lf 97318121824421)) (node (lf 876611) (lf 846775145363636232) (lf 876611) (lf 876611)) (node (lf 1974385) (lf 8781442897289941483546) (lf 1974385) (lf 1974385))) (node (node (lf 1216014783430770694) (lf 3383707) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 516143) (lf 1117002668952191000) (lf 516143) (lf 516143)) (node (lf 1549291054145634328) (lf 999897534573559844) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443547861) (lf 122056797306916) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946378253) (lf 109963243511860) (lf 1946378253) (lf 1946378253)) (node (lf 2023615) (lf 8855301938875533361192) (lf 2023615) (lf 2023615)) (node (lf 53332690051153) (lf 9445363544462503018504) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023726687) (lf 9445732879214366670928) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10625756950164884652056) (lf 94569274638376) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401632412) (lf 8855301948771138011194) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121098341) (lf 8781343810401557757964) (lf 8121098341) (lf 8121098341)) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 7181131811) (lf 138555109113976) (lf 7181131811) (lf 7181131811)) (node (lf 909391) (lf 806241099718197260) (lf 909391) (lf 909391)) (node (lf 62129722499121) (lf 8191345245313766752282) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10182981059645553131524) (lf 12483387450) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 35737416605737) (lf 9372062965723380514840) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967070875) (lf 1153018270221000752) (lf 14967070875) (lf 14967070875)) (node (lf 136905708437688) (lf 9445579739234849751088) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88521223397517) (lf 1144037459983581280) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 8855247897879028072492) (lf 16711688377) (lf 16711688377)) (node (lf 8657838113) (lf 8707583853505326350344) (lf 8657838113) (lf 8657838113)) (lf 9445881518900173848766)) (node (node (lf 1008911880453079192) (lf 13423181868) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 9372062987713613070400) (lf 12819325087) (lf 12819325087)) (node (lf 16846282987) (lf 8707601870102859120652) (lf 16846282987) (lf 16846282987)) (lf 3326221))) (node (node (node (lf 9740061028098481635332) (lf 3277149) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315234829) (lf 6641539518842936737816) (lf 7315234829) (lf 7315234829)) (node (lf 1080987069898670280) (lf 806232304564568090) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1153054011731837104) (lf 8707655924293503942688) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214797321) (lf 711652313336627224) (lf 2214797321) (lf 2214797321)) (node (lf 8855301943827497320616) (lf 8855301932278463594524) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103322218709) (lf 15838576691) (lf 139103322218709) (lf 139103322218709)) (node (lf 2072701) (lf 8707863098672456384560) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 13423018008) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 9297996778346138517550) (lf 1548349) (lf 1548349)) (node (lf 1153045214430625952) (lf 103363220307976) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70926889525313)) (node (node (lf 95119098552483) (lf 126455514972206) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691323553) (lf 9150548947436481200212) (lf 106115691323553) (lf 106115691323553)) (node (lf 139104396091621) (lf 140746884644876) (lf 139104396091621) (lf 139104396091621)) (lf 3277083))) (node (node (node (lf 147336437276676) (lf 3211631) (lf 147336437276676) (lf 147336437276676)) (node (lf 130304007577741) (lf 8412490000317058220056) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 12013797408) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 8707854082677108604960) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501156891) (lf 837756401438113822) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916265447589) (lf 6420223629252828135454) (lf 103916265447589) (lf 103916265447589)) (node (lf 105785658228184424664121374) (lf 1062970470351863900) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719085) (lf 122060555403356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999887088878043286) (lf 116558702215196) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 139100906021045) (lf 9298239972726016966702) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081079461) (lf 8781641045777941495816) (lf 134706081079461) (lf 134706081079461)) (lf 141304224751857)) (node (node (lf 8412526040113757855876) (lf 138550948364346) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933327044768) (lf 9150666049822886068324) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203907735787) (lf 7674566195271317061658) (lf 140203907735787) (lf 140203907735787)) (lf 3195179))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 548869) (lf 548869)) (node (lf 11342766215) (lf 136352327729216) (lf 11342766215) (lf 11342766215)) (node (lf 15302557896) (lf 9372063014101892137072) (lf 15302557896) (lf 15302557896)) (node (lf 140203907735759) (lf 8117306067439661121562) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85771370446980) (lf 3424627) (lf 85771370446980) (lf 85771370446980)) (node (lf 846773498580074636) (lf 7084333434206809341976) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 135254830145686) (lf 1112511164489383968) (lf 135254830145686) (lf 135254830145686)) (node (lf 9224480056518695862450) (lf 96768029491236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120407060603027) (lf 1116979578335592478) (lf 120407060603027) (lf 120407060603027)) (node (lf 93696104730989123072213014) (lf 6862999530218191224862) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862863) (lf 1153051258992459884) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664527069) (lf 130856782774366) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1318945) (lf 138548935098396) (lf 1318945) (lf 1318945)) (node (lf 139101174472885) (lf 8265006135112823734324) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407143526567) (lf 8781713103371979554824) (lf 131407143526567) (lf 131407143526567)) (lf 141304224555201))) (node (node (node (lf 1335435) (lf 3522875) (lf 1335435) (lf 1335435)) (node (lf 101716168319113) (lf 131956428636256) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695883) (lf 990890333439754248) (lf 1695883) (lf 1695883)) (node (lf 8657969263) (lf 114359544709146) (lf 8657969263) (lf 8657969263))) (node (node (lf 10403111059) (lf 3211649) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176731410598) (lf 9150539907251877609496) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241869907) (lf 12013928496) (lf 6241869907) (lf 6241869907)) (node (lf 2040055) (lf 8191291207615796346916) (lf 2040055) (lf 2040055))) (node (node (lf 51131384569883) (lf 1008911878976176192) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543157) (lf 8486529186987256873000) (lf 4362543157) (lf 4362543157)) (node (lf 6510338081) (lf 7674539163777948139528) (lf 6510338081) (lf 6510338081)) (node (lf 141304358985967) (lf 8781650099156684619868) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 106113677910173) (lf 13423149096) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523358271) (lf 1080973874617516096) (lf 8523358271) (lf 8523358271)) (node (lf 1925227) (lf 87970325725196) (lf 1925227) (lf 1925227)) (lf 3178761))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 1342130966965370914) (lf 6420169582758764707864) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1712209) (lf 16577036300) (lf 1712209) (lf 1712209)) (node (lf 141303419363565) (lf 8781650062872800903194) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429659287) (lf 14362435670) (lf 14429659287) (lf 14429659287)) (node (lf 11216124835161333661736) (lf 8412471988117571960860) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12839492374438441861204) (lf 16577429564) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 130853695766576) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730843) (lf 1144050654123114616) (lf 121508719730843) (lf 121508719730843)) (node (lf 1531963) (lf 1117002670294368300) (lf 1531963) (lf 1531963)) (node (lf 141302345490641) (lf 8117306057544056471560) (lf 141302345490641) (lf 141302345490641)) (lf 70927023841345)) (node (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 1144037464077221984) (lf 1581121) (lf 1581121)) (node (lf 68727060930605) (lf 8191147079233580695564) (lf 68727060930605) (lf 68727060930605)) (lf 3293455))) (node (node (node (lf 92919001325701) (lf 3342687) (lf 92919001325701) (lf 92919001325701)) (node (lf 59927477755949) (lf 8264852997332330070040) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 12013748250) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 8781496943784004911136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165808427158) (lf 1008889888743620632) (lf 101165808427158) (lf 101165808427158)) (node (lf 434227) (lf 9150593952646429409308) (lf 434227) (lf 434227)) (node (lf 1008927827197329564) (lf 16577839214) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889492541) (lf 120958896275516) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6375612447) (lf 136349643374616) (lf 6375612447) (lf 6375612447)) (node (lf 68723570860077) (lf 1008916279371497518) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504007331) (lf 122054918258696) (lf 15504007331) (lf 15504007331)) (lf 70926084087873)) (node (node (lf 95119098552453) (lf 102266661453876) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557105825) (lf 9298276022413756923988) (lf 106115557105825) (lf 106115557105825)) (node (lf 1080994218402152620) (lf 8707854071681992327180) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211553)))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 15034024032) (lf 15503581351) (lf 15503581351)) (node (lf 15302557828) (lf 806229004821676040) (lf 15302557828) (lf 15302557828)) (node (lf 140203773452495) (lf 9445471640749164757018) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3154370567) (lf 3187075) (lf 3154370567) (lf 3154370567)) (node (lf 1062952877763625100) (lf 8855247886883911794712) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120967255) (lf 1153019921635999776) (lf 8120967255) (lf 8120967255)) (node (lf 16980582645) (lf 8707655926492527198244) (lf 16980582645) (lf 16980582645))) (node (node (lf 8043618171440365453450) (lf 109962706640940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515671) (lf 8264925063722461151272) (lf 1515671) (lf 1515671)) (node (lf 8265145767599913156766) (lf 6493884492663606050824) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513900345131228) (lf 140753461313646) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 35736342749209) (lf 102265185058846) (lf 35736342749209) (lf 35736342749209)) (node (lf 103915996946589) (lf 8855446060660679245876) (lf 103915996946589) (lf 103915996946589)) (node (lf 135255904018598) (lf 6493947545257412608012) (lf 135255904018598) (lf 135255904018598)) (lf 9482770506747171700960))) (node (node (node (lf 872488965) (lf 3309885) (lf 872488965) (lf 872488965)) (node (lf 792726454291169416) (lf 131956697071716) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128657491869834) (lf 1153019920025387016) (lf 128657491869834) (lf 128657491869834)) (node (lf 70926084202545) (lf 130852219371546) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 3556974611) (lf 10201096216) (lf 3556974611) (lf 3556974611)) (node (lf 130854635823270) (lf 9150548914451132366872) (lf 130854635823270) (lf 130854635823270)) (node (lf 6107586587) (lf 936845487502917680) (lf 6107586587) (lf 6107586587)) (node (lf 2039929) (lf 8707854084876131860516) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477261) (lf 1144019867797536832) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543129) (lf 9150620980841263448104) (lf 4362543129) (lf 4362543129)) (node (lf 8657838173) (lf 8781343808202534502408) (lf 8657838173) (lf 8657838173)) (node (lf 141304358756543) (lf 9445804943405474496604) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 106113677893785) (lf 126455112319016) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 9298167925027583557696) (lf 8523341871) (lf 8523341871)) (node (lf 909419) (lf 8707583855704349605900) (lf 909419) (lf 909419)) (lf 3293449))) (node (node (node (lf 10134560903) (lf 3342673) (lf 10134560903) (lf 10134560903)) (node (lf 3288702989) (lf 7822122132363240767512) (lf 3288702989) (lf 3288702989)) (node (lf 1513271053890756686) (lf 1112510063635562508) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419363505) (lf 9445804907121590779930) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429708439) (lf 15436177510) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849705) (lf 7084324429206577840156) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839492372788973043740) (lf 13960110160) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980598971) (lf 8707800048277673082928) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730829) (lf 86871619387416) (lf 121508719730829) (lf 121508719730829)) (node (lf 105016045559963) (lf 9150593961442522431532) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890896033) (lf 9445471630853560107016) (lf 123709890896033) (lf 123709890896033)) (lf 70927023743073)) (node (node (lf 55528894308389) (lf 139649520484396) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862567473) (lf 1080990367828803686) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429788191944845590572) (lf 8117414146134136815628) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227925))) (node (node (node (lf 900812293645844612) (lf 3178861) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926403915789) (lf 7084306412609045069848) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 1112511164086730778) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 129753110380576) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 109961632899100) (lf 1269787) (lf 1269787)) (node (lf 1532083) (lf 9150620974244193681436) (lf 1532083) (lf 1532083)) (node (lf 1826911) (lf 999913478498795600) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 140750105870396) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614550798358) (lf 92369446043676) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95507501207548606221221916) (lf 8855446057362144362542) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7315693667) (lf 8117504215927661133832) (lf 7315693667) (lf 7315693667)) (lf 141304359002353)) (node (node (lf 99517413499013) (lf 131953475846196) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197695665) (lf 9150666047623862812768) (lf 141300197695665) (lf 141300197695665)) (node (lf 1957999) (lf 8781650055176219508748) (lf 1957999) (lf 1957999)) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 3288670245) (lf 16644636792) (lf 3288670245) (lf 3288670245)) (node (lf 745551) (lf 806234502379896840) (lf 745551) (lf 745551)) (node (lf 9372026984762365821102) (lf 8117360110635189665818) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 148439304486918) (lf 3416479) (lf 148439304486918) (lf 148439304486918)) (node (lf 7449485359) (lf 9298023787849274884120) (lf 7449485359) (lf 7449485359)) (node (lf 6510256153) (lf 16577232932) (lf 6510256153) (lf 6510256153)) (node (lf 16980549861) (lf 8781496945983028166692) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888236557) (lf 963865987097739310) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466519) (lf 9297969753449839362088) (lf 1466519) (lf 1466519)) (node (lf 9371950412022486253726) (lf 8190984947447971807240) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9335178535360133824700) (lf 9445723872015111913552) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53330676293661) (lf 136350046027806) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084401006900703232156) (lf 9298239976024551850036) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8121098343) (lf 8117261023746805940236) (lf 8121098343) (lf 8121098343)) (lf 9482770504547611443392))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 3959808045) (lf 136355548954736) (lf 3959808045) (lf 3959808045)) (node (lf 663631) (lf 806232303625043980) (lf 663631) (lf 663631)) (node (lf 7584194609) (lf 8707800036183045177370) (lf 7584194609) (lf 7584194609))) (node (node (lf 10182836931263069306884) (lf 11543863340) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 35737416622121) (lf 9298185917435860516888) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853147) (lf 1062947930162167856) (lf 14832853147) (lf 14832853147)) (node (lf 140754200477940) (lf 9445804912619148918820) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6241361933) (lf 1080987065200279648) (lf 6241361933) (lf 6241361933)) (node (lf 16711622837) (lf 9150368781461153497132) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313249) (lf 87970057289736) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881521099734106334) (lf 9445804952201567518828) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 864779649745649816) (lf 95669054717996) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575583) (lf 9298239982621621616704) (lf 12953575583) (lf 12953575583)) (node (lf 15906726115) (lf 7674584201973245181964) (lf 15906726115) (lf 15906726115)) (lf 3244301))) (node (node (node (lf 9740061028098481635332) (lf 3178845) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315234853) (lf 9297861658262689251352) (lf 7315234853) (lf 7315234853)) (node (lf 132505178595529) (lf 1112519959240359948) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057660081) (lf 96767761055776) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214797321) (lf 16912572540) (lf 2214797321) (lf 2214797321)) (node (lf 132504104607917) (lf 7822203199355556839452) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709890977949) (lf 14765416540) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250171) (lf 8707854091473201627184) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939724) (lf 98966247473176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 7084360467899201519662) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976714698912) (lf 8191147077034557440008) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70926889590881)) (node (node (lf 88255274378863047984037892) (lf 13423198254) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288241696) (lf 1135043458961997944) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104127639781) (lf 122055186694156) (lf 139104127639781) (lf 139104127639781)) (lf 3162395))) (node (node (node (lf 1155211) (lf 3309933) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 6420241640352802766872) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804051) (lf 1112485875721568288) (lf 14832804051) (lf 14832804051)) (node (lf 2023635) (lf 8707800039481580060704) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 1134992877333479452) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825639461) (lf 9298275991627431346204) (lf 3825639461) (lf 3825639461)) (node (lf 69825364451359) (lf 1112519963803762768) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067180253) (lf 129756331606096) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606352326807) (lf 102265050841116) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187757) (lf 9150620984139798331438) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307497681061) (lf 9445669789237164769288) (lf 130307497681061) (lf 130307497681061)) (lf 141304358904033)) (node (node (lf 8412490009117514285188) (lf 125356808634426) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933595545776) (lf 9372063005305799114848) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110621361578709332567834702) (lf 9445804899425009385484) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3309861)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 123159664394326) (lf 92919941079177) (lf 92919941079177)) (node (lf 876635) (lf 9127780360) (lf 876635) (lf 876635)) (node (lf 7584211053) (lf 9445525683944693301274) (lf 7584211053) (lf 7584211053))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 909359) (lf 1135017067461705752) (lf 909359) (lf 909359)) (node (lf 1549304248956272664) (lf 1062947929356861476) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443547829) (lf 129753378816036) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093878299) (lf 1080962874132160564) (lf 4093878299) (lf 4093878299)) (node (lf 1368215) (lf 1026930677478359080) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 6051225685288554807304) (lf 70925010329693) (lf 70925010329693)) (node (lf 115457138711704186634747998) (lf 8781713142954398154832) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10625756967207516225564) (lf 95668786282536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298010295745849426076) (lf 9150593969139103825978) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7584129065) (lf 9445426597056309575692) (lf 7584129065) (lf 7584129065)) (lf 3260675))) (node (node (node (lf 1122437) (lf 3260747) (lf 1122437) (lf 1122437)) (node (lf 1342104577880981538) (lf 139654620758136) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14966989007) (lf 846775145632071692) (lf 14966989007) (lf 14966989007)) (node (lf 8657969233) (lf 8707854079378573721626) (lf 8657969233) (lf 8657969233))) (node (node (lf 10182981059645553180676) (lf 12482797626) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 62126769446953) (lf 900806797361922076) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698569883) (lf 1153057306105086000) (lf 14698569883) (lf 14698569883)) (node (lf 140754200477880) (lf 114361021104176) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 103914654638235) (lf 1117024658312331376) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416524441) (lf 8265006130714777223212) (lf 12416524441) (lf 12416524441)) (node (lf 70925010214945) (lf 6493992579054663139336) (lf 70925010214945) (lf 70925010214945)) (lf 9408965512754617893054)) (node (node (lf 1008911880453062808) (lf 116559775957036) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325179) (lf 1008923977697722454) (lf 17114325179) (lf 17114325179)) (node (lf 1126030764565946594) (lf 8781388846397831544844) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3162383))) (node (node (node (lf 1188972293469052932) (lf 3293533) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 33538393350181) (lf 6862900447727854010392) (lf 33538393350181) (lf 33538393350181)) (node (lf 123159329751240) (lf 806234503587856410) (lf 123159329751240) (lf 123159329751240)) (node (lf 1085498367919390896) (lf 9445525687243228184608) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88520954929289) (lf 783709907374686232) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080961229026328744) (lf 9150449837458353291292) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709890928797) (lf 15839158380) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727732019261) (lf 8781650074967428808752) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 2214846491) (lf 116558433779736) (lf 2214846491) (lf 2214846491)) (node (lf 35738222026805) (lf 8265006131814288850990) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 8117414143935113560072) (lf 15504023779) (lf 15504023779)) (lf 70926889394241)) (node (node (lf 125905424130211) (lf 131953073193006) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197744817) (lf 8855446078252865290324) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507057823917) (lf 8117504218126684389388) (lf 132507057823917) (lf 132507057823917)) (lf 3293467))) (node (node (node (lf 147337511018500) (lf 3285391) (lf 147337511018500) (lf 147337511018500)) (node (lf 103915460010125) (lf 8855211858086892765208) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609976631447) (lf 16577200160) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 8781641058972081029152) (lf 2056371) (lf 2056371))) (node (node (lf 10404369013426366930962) (lf 864777999202385950) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 846777897163571364) (lf 6862963501421172195358) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123710025195735) (lf 1153042462899437660) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224719037) (lf 129757136912476) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140627843104918) (lf 117658213859356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399599773) (lf 9298276001523035996206) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906676901) (lf 9445723832432693313544) (lf 15906676901) (lf 15906676901)) (lf 141304224751841)) (node (node (lf 1368103) (lf 13423345728) (lf 1368103) (lf 1368103)) (node (lf 9445602263833815416992) (lf 9298240002412830916708) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507192090799) (lf 8117288053041151606810) (lf 132507192090799) (lf 132507192090799)) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p33957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2c0bd432f80f20d2a0cac187032a03dc3a3832f1fba2362197ccbd116506563a08cbd0e4a061c03c807711663f740be84ef11b21a8c3608e5f074e1c8c456889b032a0cbc44e88b11066055c1ae83d49cbf01e40c38e1f818605ec6e5c30b01cd32fe08b811b1b8932f639283c7030e01e403b815d02a63f9265dc81507a922ae22d88c28e4b1c94455854301ee3fec3a3875911b223543548abc91571c9441bc8b3103301e40b3815f1c311c960c380791fba05f42a180f70e8e236238fc4ad02da03ea1ecc14d118222b419d8b2f071f0c6c1fe423b83660fea0ffc7b3111e1f5c0f3c0a101f503de03c807701ee22cc0f38fff116206a40a980f71166079c03c8fff116206a40be8505118e32fc26f88c50916123446a8abd115903de03c8e1f02da3b840af8e5f02d205ac65e80771b9632ec07b85451db6049445881b1036622b4460832f07b220dc419888d113a207c44d830703fe0a6c45c82a9054a17bc1e1872511b103de45580791c3e05b4770815f1cbe057403b8dcb0856109c7ff90030a26232440c88bd06923af40a68edb006a01f43de8831108603dc45c8fcf08c60e3a07bc09301ee08ea1c7c52d1da5079e03c900703ce23041a5c3b707fa0c3c0bd41e79ffe401c72f88b100f205f42778cbd1c3e10ac213850b11b214341d380cf02f60ef41e088bd11720d2c1a4829f046e1c7c75e88b711360e3c44e88bb1066079a803d003034a401a805c0fb20133d043d95007997e2324456849b092e235446286930d6d40160679000a0073ffc458500188ce12127ffc0791c3e01dc08e8dca847708ec210450b830e01e40138019003e109c7fe817d0a160f140bd8aad119206644564ffd9166064c4644ffb9166063c4564817911a205a46ec19311b93fe60c78199120923a649d819911d13fde10282a5061608b27fac3c105493fce2708fe591623f944594ff180f201dc6d6816d1b193fbe46088d50e9a23627f6c3b51fd93ef67de88b086831a9c1a086ba9fdb081416682a48d731a9c35c462f8c8a18ec3178f1e9fd71a9c35d4fd78d2e177438749398cfa1c4a49bc3c30c2924a649c8937127e1d94494493992723f5c3b089269faf1d8c3b289369f931a5c7e44fd186720ee416c83f69f133e247e88fd69fb704e46cb4819877e3f6a3d2c7a510313fa6460876311a13f9e35486c90e6d3f960c588c09f7b01e403b8fbd00f201dc7f24fb789c206cc7db4fe5825204540968d969fc70bb41c383310d360c027dbc07900ee3eda41ac6ab1069250e4a187590eaa24a24a1c9430ec624b27f0c8d70eb223027efc75511ad3f7603c850902f93f6e03c82ef0daa0d6a7ecc5e10e293f5e497876512793f5634b87129fa7064447f430585da0c127e8c74b0e9a249a7e7c60905510d4e03c82ef06a53f3636487109f970bb419883009f931774388418181860f140bd417d82fa0c6c0c04fbd9f7a04dc7e3c1211b193f160ce8fc38f6a3f0644887e69f7f1a6c3894fbd80f201dc6d5811d1bfd0d4e1d983529f771a9c34a83370d7120d62af858c902b20d444b88149f731b5439d4605841e18142c74fb7871a055a7dac6c90d0d3ece34f83029f6301e403b8152927324ac3b3893896630bbc598430385da0c0a6e4c25504ae37224a3c945128e1d1c4954b318daa2cc2747ce8f04ba36ca7d7c2951aa13eb612e85ad0b990aae364873885530aa418c82aa9f572a0424a8a788fa321fc3e84719896e042a17fc2ed05fd1c5638c866b0e293ea617786cf06b13e9e3538691155d3e9634b87171f4719ec2c14fa185de0d4a7cdc6a71f353e7e34c871690370c1c40d883295671a9c55943ff8d5608342b3858a81db19ac33e847a81cb03b418780e487f70ffc18583fa9f3b1c043cc84e51f370d0434986bc9f332ec45f9876317ed3e5e185831904613e565da8c050e8e301a5a8c14b0086021a59fcb3f0e9a2d427c9c77b07721cea436c0411ef503ae075817906491e8e3d1886c811301dc141804101113e4618c83f68d7f0cf435f4f8f8086102a7c5c6a71f153e3603b804301113e2e1a086be9f13251c49c8753125521ae2d28871112221aa7c3c27501112ad639585470c2e10a428642358412163a117c22f061a08d2557c3410d792ab606180c10a1e10ac0154aa7955a2a9c557848915692af61a186be95670d0c35e4aad95422ab42458aa29543123c24a8aa095572af4559848b15553e1634886b69f0700dc1308f8180fe3dfe1618f7d8f6a22444044f7b80ee02227bcc88f0ff53dde3dc8f7590fe21727b9c0330432016a401c7a310053dc632b84628fef21943fb4f6f89721a1a7b6c6490b6a179a7b5c8910ff93da614c80989ecf3d143f74f6581323cf679e87fc9ec712f42174f39806e3ce403f4f618b5e0a5c12046bb8d1e1aea7afc33f0459221644b88849ebb1fc47adc8910f513d6631285ca9eaf16b42e5481385f60c1c409881b913a206a7aac22500dd3d4e06b819c9ea31fec44787b29e9f19247a6c44108c13d2e04c8f49883209027a3c7b31e8b223c3df4f4381be0c927a0c88f0fad3cfe3ec8f3d91221f0279dc87710ca1eea79cc1d718071edc3f9c88b0fe52cc61df835a86af0efc36a835683db077c0f6802a965f0cec0d780e68b231644601859f165d16462c885951661079e193835f07a907760ee81e70055) (ReplayFast.packedGroup 6 0x4340a28eff099a14dc28c9042a08b10dc7348fff087a21c443a8e71112221fc404885d208a39cc1e79064a0734194024843b1cda10f473883cf1ce61cac2a3843b1cda10c414a901d012a37ec0ae84bd0a25251e81c9037128e0f3483188911012419614a82c4a0c7106443887b50b9a02046ec506188323c3480e905b0b99417e448882aa0bb0d2480e83710ff6223c414501d8832407282dcf7910dd416643a905790fe217482850558aa6239a829c55308c5414623a84cea09f09a401a8fe0a04b40946b6504d851a2722825c4191e16376c5568f00a0233c146eb90111acd408e8118d6aa093021c04580410511411e717864d1c61411621884170c9a118c28c854d099a39aa821c8e71e19252e20c8ef71296374a820c24904c621b4749503f842e15cc0eb503d88e6133a81dc86d1d3d40e609a812b1b4d20b643f882ca06f099c1328dd8928f3ffc4a38da6a06b20c43de41e7882e079a819c87f0fd540c63fd888f100d40be4488858a05b04b4266502b8a2212e4814c6ad0909409e1a489fca04b3c348088ddca0473c2c8088ddaa04314ec229501f90ea3dd4266501d8692090a80dc4b10a254066258872b0a86144a80bc53f08a5405634c8710a02704cc2665011805e3f82807c12f0101403625e810aa00f1ef4418884f08a53ff620c8f051ffa3ba2801c14b010d3ffe20c8e6f1cc23ff613385cc9ff71ed443884190b9a35a46ec8ff9805e01fa7f9c453058e3fa6496884c9fc3106472f4fdd8d5a1aa428b4fd38d5a1aa4286458b862a1a0c2c54fcf80fa1ecc3da888f11221f5c3d480fb0012016a7dcc14d037d3ede017805a83ff045c0ff89089f6321fc3ee4f818c9e185a770c72b0a253b6e01f80708deb1bd437f86869da70a9430d4ebd842e3e0a73dc2691cbf24fc03f4cbf84e60b6a556c6ed04e204ec4a5c5cd128f3cec04049458a2a217a4a1c2f305e200aa49fcf3b0b9924ee296853b1cf524be017821b1f0124b6432880e9257213c430844b082e1322493c9271256148c2968f289257249c78b851b1e39249e29285390a5e3c42046c02500360232484c035025201f247fc03f081523f629a845291f700d40418f3b0b95145643288768a231454211851091f31094214850e8bfb181c2fe842e91ef032c24148ed8d520efc7dc473b8d521cea474c2ed066a0c02473c64d08c5238e0a6847a91bb251c46e892d0e8624ba46ec74d0eb2252a46cc943125625143ae893e918f070c79c48c580b222ae3df888f0f4d2276187830b0309226e7f088d4912715142744843809220de03f87b511221ea402c483390861082410c07f1033112c3c5c7bd1062213a3bfc3b907ed0d4e1a988fa8edf0124392c07f0f6e016c35fc88b0f55142e46a875711910f6635386be869b1acc46a432f869222f207bc2a5041e1842059c0b311ae0cbc07b8187071a142c1fd432f869a03dc0c383d9065e142e28580f7030e1dcc1a1883287b3142c059842b07b223da285c0b311ae0d3407b81870f0e0cbe19788b286a723e411b88fc869b03dc0c3881906a622c40c68189069a23244568543067620821a9c81901ee02cc1a981870686235c1c6877307f50d4e07b80b31f6e235a1a1c42b084e144c41b850c83331f040c0c89110e103de0c0834301ee061c03c842b02fa109c28680cf0e4a2324460819901ce22b207bc0b311ae0d4c1a18079030e05f428287250302142c07b877f0d7723543c588ac8a171d047f58fee86a7397c1a1c1810166061c03c807706a61aec1a1892d0a1623fa1a1c0f7016610ac213876f1032145c46c874d0d5a3fec46a834311ad1dbe48589090e9a241c35383431ff51aee1a980f7030210ac21385131032241447f875312150d4e0c0842b084e224c0c3807900ee20cc7f2854302a5060644d80b3030e0d4c7ee818111ae1dc435d4181830e0d4c7ee80b303021dc42a388191211060605988d701ee1aa41a181811fd22352285c8190d7615041a6815311d90606059818700f2142c3b78777125a24ec0c988e90302242244dc353030e3f747fd88c08a17061c2858fdd0166235c45586bb830e3fcc2ae450b81ee14f4285892686870d0c35d48938a2620ca41bc079076e033c0bd45038a06249c7fc88e68a07140c46e88e28a0706647e943538a162302174c3b90ef20ff2059c0b311920ba41a9850311590d4e41982e90166061c1a94833830e01e40be88368a07061c03c819111660edc0bd80cf0922231a1a9c33b06a6039a1ecc4e906990d4e0138019003e109c0638aac85d302cc0c388c911823ff40cc8725115a065606180e6816702cc0ca88c081670d4c1748195030e140c41980b31f6222c2059c3fb07b222c41c284df117602cc4624833831222b2281c2e9030e140c410c3fd0636039a1ecc3d91161140e17480f7067a0cec1a9881911aa22b43a188d90a061e2e24988c686a720cc45942e9832a0ba4460434d80f201dc65f8d8f0262385a174c78b0f1a1dec3a08833030e01e403b88b311b2234446a816710321a8c1d886c10d12150c391889b113e227444b889310423af40ab8353116222f41b482e901e20d3275ec35d0de21bbc2e388b707120ddc45888bd023632f6174834c906706540c3807902fa141441988c711820edc3c5817b11aa030c24988ac9067061c0ca832f11811c9603c834b861e)) (q (ReplayFast.packedGroup 6 0x10ec77440918a9e33046628419082a09a421d8ee90962224c2728113028211cc0408e210f761ecc3db803511f60284432888f1116203c3cd87d70f9e079c05c80bd012602440b5816906520b0c00a81cf0402204a0d3c54f086210f421d8eed1dd2193439590191126069c3ca4cc7a05a121477587bf0dba0ac42188cc71dce1b94777843d08763bb4774864d0e56151c3ca878f067a3ffa823c4750991331e242902d1986331c77587bf0dba10c421e843b1dda3ba42a084b1208e01dc770504788763ba42a086dd096213a40898e611b9a09a404087bb10ca203c8238eef07a64192823c43b1dd2150421e90471dd942162649061a05e211a824c56d08e6103a438c8711122211a816c485086e3b92803d00700fd12163df8431205a1214824843d0876418484286ed1e1a420c78550859e063c04841c54711cd3ffe1fa83b7076a144c2148ffea1030b1440488910f6a41fe09a8080a0f31ea43e6c8910f991eae44587ab208141de20888fea0e70c6c1fa405f843600c402f906d858e1eac445880a890b121481687bf20e61b9c836854d08763c22839c43b1e0941b6373843b20da10c44738f08a0db10ec21e8f06a0d711e423b904aa08f10c4473500d8f7240cc0d15005808a103a770c4e508f233ae23b904e890b40b43df86dd0a8212c4274811319d6052c0a284851cde38b40af83cd03ce1f5c44787e501b2066a242c5410dba12c427481450296139408984310dce3b841e684851c62057c83690391ad9121636e854109621394218848520321cac28685698d5a4012242c6dd0a8212c427284e902961b9c77083cd028a044c158843120f2010c23c847701b212140ae906a890b3f742878485018e032c2b44fcf81b202e2770c4b10a8210c47398c7f087a40347384ceb8f7e1b7481685410962139423984e9022640dc6758dd901021eec432880f1dc239bc1e690649dc33764089903701021ecc44787d70f76219440781411c5a00d405081e720ee3b82675c6dd0a8212c427284e9022610c43738fcf030e054403c847908ee10bc231904719d233ac21e904b1e1d411e32683cd208e403c06c87bb0f6a2194448880f0fce0b14049819aa0e3143435680cf0909411e21e8dda8ad3061c7ee850f0a261214394872f061e0c5c068868707ea140c217856900553f3e37386dd0a8212c4272847309d2044c218841720e2050423b907302ba3fec231841120fe17bc32690471bba35b483e821b1f9d41fe83c81e701421f5c44787b30f9641f404180b901b6344283ec03500623442839c54109620ac42188fdd0a1e1214187831b018e41cc1fb81bca0ef0d841b59077017a41ee44587cea0f310f47175077882e1edc3ed80811b2641d605080fea0e710c42a084b10a1e3f7436e84e508ce1214063851308c61de40de5071886231f463f8151087a11e423b8079209e39c2837c21b20cf036c820c03100bd0d561778354a05b1efc36e84371dee41043739067205941b606b906b83ce066c834c7d7111e1f92833cefb0962150c27285430962334c218843d1df2403680c872b2019418677e86ed1e09224e2588892a0bb114c0d19059909e1fb641887eca09f412c21750018d5a4002825c5bd0b761a1a824c6e70dd23bfa820cef70dda3bca81dc437205b10ec77a500da00a1432567c28d159d1fee3fd8ef908723bd23fdc43508663c1a3dfc2b10832105c3fd8eeb08763ba48278dcd0f7e398481d8ee708ea4034267885f10ca21dc82085cca01b01dc0898121010e388400d817520191efe3fd8eeb0f7e3b9c1288419082e173443a887f10ba14c481647bf886e1fec7728eeb209e373420c87bf111e21bc822c2510b991efe21d8ee90962150403b843d1dda10c43df87d7208a13a427386991f9a057414a8095009220ac6ae4fcd896240647e68512a08b044c0a28e2102be079a3fec079085d1fee3fe87faa07701dc8224ffd8a5e131a7fdc54f08bd1ff6124825f04ce40ec81b47fb8ff6105c3fe843b20923fec7fe904b1df93fee3fd8ffb0862152423187fb0ffa3fec824843d20b2193438a89cd00ee0ac420c82890082021c089813d20c217347168f0d052a0f3c82e5061887a21c44488809052a0b141e79061208d416620c84171e163c042e6904b82724162824c077056241160a590489eb7016c7ad88709ff71ff43fd84370832105c77b85cd10ea21fc42e8b511de604e48284b5180ee2d42770c0930589273e2a58ee08ffb1fec21b84310ffa3fec21e843b208a412c4e750638e6a144a812c03d01c2089c03a49cf85620a3481288b7139227344dd87410e2a153c4e183d913961d2c4e786c90bfa0ee4258873aa09710dc3fe843b08620f3c81250458862412c821c54f2073104422f502585620a3445b89c9139a408c3268f090e2a0a5425889b70bfe10ba811c2b10552404614a89b69ff73fec448880920ca10dc3fd87fd087640442a4843d204610c41e788e720493ffe326894b8e56185a4a3c68f0e2d1ff66e9813512951fee12687fd02561fea367c6cf06a91fee3fe8113128e01dc21b8e691ffe21bc438888f11221efc3fd8809207234dc415c03b010d1ff61268947208a0a541e68077086e10c420c8417058a417440488071122223c43887fd105621643df85cd06e23bdc7168347087a10ec1208f0b1ffa002c25e809502ba) (ReplayFast.packedGroup 6 0x1ebc496824f052e0b0a8b9c4bf0d0d45b6024802f087a45b28b8c3bb0d9d45be845807ca28716d413b9142a2db0a7c86380db118945ae0b68096a2d309547fc87b321973d1486550af808a42ba8b3c3190459459640187d2a2c73dfc0415161a112020a8afc7010bc922a63dd87b310063d14454515d86661a84180515b84fa3e328acc7b30105455e022857f081d45563cc879722a71b2439e5151877e1b5439e514f9e92431a865c43d2195453621285e6a2973d4412051498f6e451e35f9066a28b16d48a1c64b0bcd450601d8f7aa1ef10f487b513f9f62108289ec6a111d1437e86f8856a15f15fc857513b894a13227a1c0e11e85445e2529116a27340d403e51378d4223a403551358af617ac34c840e914712144518722a2671a6438951318bd6138c207512f80160252896c04104ea0212895c46b015944a6395850c819b0324066802aa24f3d1404b51258c3a084c17151238dba173a890c09d1e7a090288fc7f103ad4476372863b0ba1446e010806ca233070c12051178a36132288ac4431ec5444e20491118d3a160a887c42911114436056802aa21718742e551098dca18ec2e650d384a20a5486987c10131434e7b585ad052a434c41d5107852a3d9482a510590a6216a881c79f10dd440687e8240a1ff428c03550fd900a20ca87dc043010d43e61248f8ca1ef01247b450f58e7a1e42879c29f048143c61f9864f05c5229641388a4a1df1734876c41f099943ae2bc85810d0d43a625e8888a1cf1cac3ca50e581be2a8286fcf410956437c07d50e3826e0202870c3071141437e008879ea1bb11d426850db895641d286bc03d21ad43660248058a1af08940354ae98dca14bc57450a987ba42a286ac02f00f9434e0098240a1a3012404b50cf84d23fe2866c2692185432e02490c9853e0262863c0490131431684490c3806a01fa841c07f00020262831c295013541562d69019852a090a805c6d5077e0d527e6c16d0e3e3e1e0048096956b16a414c85fa954308841148324939f01140fb48a98132002c1204897852a026244ac4431f9903ae06180ea90d319cc4344891806a402a447c4431569223622090549117110c84148898886273a443c44320c521fe1258dc890f701dc7c3483d89362a82391c6a30e451c86351872085f70b9c17d46cf85de1b3a41cc4432031209e41c88269063223441e4307911a0c1a402c83110091fe641887f88fc320c43f047d590621f523e4c8310f9120ee448883a8fe322443f84865912e2252431c865115120be432882e90ab21fc42a479d91161e72429c88b10a51e7e447879e9083223c43d483f911e218a333c8890ccd20f64438666884320fc210483b907a108240fc84108411e7e41d8420860f207c18340158f3e00523d0c7a100291e763ce8014a18301e40be4fd1827a021a47bc46f11ed0aae35482aa8c0b1aac3024f938ef23f427c2c6a91f251c6603c8718957b1a9c55e4aaf8d4e3e1239fc6a7155d08d63558234821b01e4086410980f20422087c079021d044603c81108e6f1aa439b435b85de0d6a1acc2ef06b11cf6354873e8e731aa439c410b80f2042a045c0770115021603b80848d7b1a9c35e46b78d4e1ada33cc6a90e7902b617980ac86030bb4180458d8d5616322c4c6ab0b11163e355858e83930bc40e4408780ee021a240c6ad0901120e3568482890f1ab4243458b8cf2162a805c11d0142402c04150bf81b61ed6017804900b21ed43d450bd808a11e485dc581081d42e638e8c06a11f12d484750b78d6628da85ac229044205cc0b88324a1670384114806aa163108c273488190ca2202857c413081542b62d6825d11f542ae38e85fa8f6b22443da50a987da428a3dac7b5214d428e02790a2a14f097403f50a587ba0a8c17150a380a20c92801c077200542862d485faa13f09740414075806201d2415c077029620aa84ec0db109e01643d8c8310f61426e3598bc28f7b1ef4418884f089942660d78a06a12f00bc03e90958f6a22443d4807581b60162039c073002e01d2849c6970e2142462a68462910b1bb4266481d81ba14c40d141fd860e199c442881c83eb07f400e81f4a11f12cc3434fc1801e03fa6fec15712e10ca66fe812f065137f66d481231bf9251e40187de8fd71e544a387968fb322443ec416982d21faa42ccfc110b121760b4885c9bf337e46d28d910236373a6fccdf9022e04c47114df99cc604946fc508d84364102845c7a9211322443da508783d208ba816c03111cd407e022840a86af0bbc1ab4fff8962139a7bec497099d1b4e369873a9b1b1bb42e64cc7805e086c03f8f7d058d33162b681f8901f0edc407818299831ed444887a911cf037402c487790ee04bc08c81331b2d21de43b813b024e363243bcdab024637fa3cdc419082e1bb43cd48698cf616f42c6861a9027282c500874b140d204629b84cc901f0c3c1fa47e38dce1bb474047dd879a0b123ebc3cf06e11f3e41888108f7f119c343479ba03e173220ac41501fd1b8e01181f6890b21a43f14415801e0912194c1191b2908060ae829303ce1f7480e887f1001069e37385cd10ee21943dd907e812715b42e5409188621efc2428eeb205a331c0488ee70dca3bbc2a9809282d321fc3d64093887a239c7764091998e40b42428eeb0f7e1b740d38eef0dc602446e6814b1126))) (q (q (ReplayFast.packedGroup 6 0x165c59052fd84ee49da97dc049249a016a97cc43325ef148c22552f585f23242973c2ef05da4b9a979c14d07394bc6061818481830314060802aa5df10dc04c52ed886e231602488c501314bae0248c16a5d3053438284eca5cf05341f5870507354b96422844c9f9b3d047a2843b1f994b8e7d8884aa5c3085c17c81daa5bf191c93b52dd925a085c32182c2a5b746645e687c10006458296cc0491a212f06065802a977f166c50b4a9d8d420c0a4e0c9c31382123c4e54a9b8d8249ec378886590ca227a54cca99177e2a6c2478a9c977f124c2488bc295332efc54c849b17814b5e7a292d5886e026a969c3090d794b4629192cf88661142966c437089929f65418a7f0b8a29f244cc6470bc91e963d2889897a3168c2cc8bd0a59710a421192c98d561aa430852c780923542962c0332587012402d52c18c6e24ba79fc42b062e2fa6029894297bb02845e64bdb8142047c5e6d199154f3cfc38f483d954e20f45e68491091a2f825e6cbdd092e2fa241ec499107a124c5ed4bcba14601c258fcb1f179a2f2c2d08bd2979b167c2d18bcc963f2c8c592859d163d4afe220864d08b94af623a92b4a57716a421a879ea57318f422745c38b861e7a893c049224e1eca7c0c72b1f014ade13486250b994ad609b929125673ddc26452b1894a10cc41d52af8a5a112a897c251052a0b1440488071ed63d148979202a55b0b14404880721123d1403f80010129239e08a88e6a557045c1348080a53342247a2929900f94aa601d91f4a54f053c13c808a927f24fc04152a587ce0b82951c1410e314a8625e81750a1d4a7e851806ea53b11d488b529b8f16113a94cc001012d4a5e2d68244a52b112c949c84721124a4601a813700f946f606b8115014202e43e58f451e8246f2947c6790e6e0c2c33586b8a51b12f408646cd8d961b34217528b875e1c82944c017004607ea943c29704854a160a584e6881b3e9c7cd840ca5071e5c3ca868f0e7d4a0601b85731e7549fe2a78462a4fb1b1c65e527b8d821c825e4cbc9164a2c842c98b1e979349ec2d0859b179149ee5e88595179949e621b844d2472026293bc5b50bd149d6364873aa4e712c4938c443085d49be01b826f00fd49b621a8629089949ae31f844c9e7309bc2b98f38a4d30f1439e52678dba13928dad1b50215499621485e6a4c70504930c4b709cd497e2a19128a35b46b4423525d8226133292dd035125549660179257826201f292ac7b10895494e0a591a2a4a312ac42d84c8a49f1afc03a5129888644a2926d1270f4d03d67b590890b5a097441d808100fe03d40028244a4971084924cf75098d464e2f685e70d96464a923c27705c949160a09244a3db445c25291eca48b05d40dd524389ca49062dc85b708f248fe23b8686a13b00c484e523d81b602e291dc3f305c948d60af8437246a112a91cc7c9109d48de0ae8512a46b21147a290d0a45f095c917523382be025a918c535089548be31a85ad0ae6172c91587f98ff221e23d8c7b1109d231e12a88c6a2df00bc8b7522d8e0213928e8c57f23a148ae0e181d6a453418426852278302172a912c02f1e77172c79d807ea4471e2c03f5221895620ea8d5c0312355487e22690c5108d4876161809b24373d1440352198a8613a290bc2951e8a3de47b492158016480a909c02100e1484625e8182a41f16d430b513fa27e03fa906c4131f1d482e11181f2a413157c3435207897612e48f751038b5a094488185caa3cf03748f352058532026a901c5ad04a20902900c29523ff16b412051b3821e46cc08551fd807647e27b4c43d1ed147ee372853709a1475e05c800900b11b5605091d6877f1b541df8738a3f3051404351f790ca1bba8fac27d1ef547ce07685bea2430a7c89051c382ce14848e151f1898212fc8f7c5750af61a1a8f6cf75084147ae89d91b90f9221828f4c8810f8d46f602491bc91cf00c402488e70f521e9c3ec8f452379479e02491c4a3cb051487d40159f62005243dc04310f53d662d48f58a3c71a5c2c151e188721e7a8efc7d510c14776246819c88df11bc814513b8a4244ea8edc4b109c9209e3d4908921a9199e65e88270ccd47660e28324a3af05848eac4ad01f545be094916f11cd474e2d78240a3a309dc0fa51cfa32a10ba834c4ab02be03ec834819c9983012466051cd804607e28e5d04b22293f3e23a8fcea3933cf404d51c782ba025a8e2c1670a4e470e8dc819d238340cc3e251b9887646e28dfc0e5129946f60af81e7012d46ee05080b8a373059c04b4f47812e3d1c03e51b78b6a445603c9114a36b13ac08791b3877a1b3a8a1c57f228546c606e90d8a35f1ea48d6d089121146ae35f88e6a353147c2634f4b852a070c7a551a78076021a057c1c30496074c057879ca34b0a0c0208084a34709f404551a180fa467e3e887b8a33b098403f519b82da22428ccc43b02da026a8cbc55109d146562dc91938b6e1a1a85cc6b32171464634f8304a31f195438085e8a31b00fc2bf8277044a103c0fa81f70d42008c03580e10601462e03c84b7085d462612a90f38b5e070c879518786360aaa8c2c6b30ed145ae21d916aa30700a40fb51818afe407a8bfcff921163eda8bec24f00fd425684a8ff8a2f7002c79c5179849e020a8bac21b0c5645d28bbc5750af6100484784eb0bae10ba8bac0db2082) (ReplayFast.packedGroup 6 0x43a60ba90e8a1b7048486d4a9d8086102219ac33515395136063900091ef1ab447b544b884a17a2a24c5af0489290651f8a0b0eb22902a23c3e705c9511621f8f70a88710fc2a48f70a88312dc0a084e8a87f0f4c162543d876a0ab2a1dc847287314ec985542f8e1a50ba27dc4a509f550de0ae8110926f24dc308543582e60f740dd5433a14601b2a18c4b10a8a139a27ac63508990bae25a91ee85cf0bac173803509e950be25b814709d550b609f834f02e60422872d42d00da4394037542d80a2013c7a18aa100e550ae0ba84bd027e042aa14c2851ef5509e0ad897aa84b129495a5423a06a4a42a10c0090fce1f3405c541f8a82118a7aac03d1ea950769c7878b2755506e4239419886e4abaa0bc53b282b46b49a454138a76417aa08c53b26914c3e037821303ad4b8e98792e30da9503e1448f8ca42b21147a288471ed60a5490a8896a81b1fcc3ff44d589aa10baa05c4330a3a112a987c433261d502602491b88dab045436a5407850617aa8ddc115237548be019922ea80b126c4b1540392c2124c50f54018d261ada827c47709a6413a9ffc4350c4611329fec02f27f718d49fcc25d27ef01fc9fad089108e4b329f9c6511e993ce610c8f38a45f086491753f1a2661792927d24f0f6d212e26484331eea212a92dc52d252204dc23a925aa7df195c23053ed843200cc9b553eb842a092c024803327c6016a9f4c02f23614f9e21b9230a7cb10ec04b53e38f4e3d143d48f6b1e953d2614a8f49112d4f8621f8462a7bf04a48f353dd8a9e11929edc04927323da29ecc46709014e1e2d4861f0b953ce60e18f38a2e319442088f4c914b10fc9c34381870245c230cc8a50e41184e30c84250c2544fe1a485af227d4f5e33c88ed07720e72378c6c30de137e608e81211bcd21de43b8df88d171a2c17d53d58f020cf47f553d384ae36ba9e8c14d278d205634786b687af0bec40a83d6a79f0eec30b53cd804e00647dd8f8b03f14f2e21b9127a24e4352348c69115654f2608d80949f833de47a08243047e107c7e051c9887a4724879535998060762804c4ab26b2402404053c78e0a13a29e2c31f055d1c8e3638722904f00bc024882700b54bf632592fc83d70ccc34f81eb06054efe34a93bea7774eec07d43078096013418353c3876e0fe28a7c7b31e8a1eec401914ea183190c2264503830e430428153c181da3e7a9dfc3370d794ef6328927ea777105c04b4fcb8d423f2a216c42d2773195438185e8a76f095441053b5a33e020a8d0c70d0bd1240e04d8099001603c411f477f801a026227ad1a1016d13c627884f512051dd619e87750efd4ece3188452a7631a4c55953af8e5e05e428953ad942e219e55e8f8b00e51f263e48866a6bb12ac1a4935d128e4a1a90dc09b24360b129d5c13101014ea6161832d05894e9e12f87dca74b053c9c453a3828a02129d0c52d089d4e7e17c89eaa33b00dc8ce4fb7886e012410d8fb68e171c2c343539b896210fc9cd506f8f6e1afc837539d956606fa9cdc5410a254cf612f933ca72743dc14c9392a733493c3e1530788764c1a9cbc295272b225c9c9d21b05854e260209388a723412c939538f8a6a113a9c6c04104fe3dea9c5c3cd026620729c4c27f01093d4e0968f52a6cb0f3c9b252878b5e4a1a9c3c54908bd4e164969383852a0b0a82fc0d903390dbe05087cd0fb2417c05b80f9031e0dba9c0c0a126ff12ac9ae537da0c213329bdd1ad08a5058e0258163012d493692680589753012481646e38ea62ea200bc0170dc54de629e8a28a6ef1c745fb53758bf2220e4028882a6e7116c514455f8abe16229b8c25523123d448714bd98e3a1acc5ec536f80ba41e405b536d908e42249b4536b886e012422687b100b53ede22687b11f6d46ae8d58848a6d3095403f50c98f4e3d1486453679efe02029b2c6e906e13ee61f38fb88837106c008841d26ba0d249b1c7df26c3200c122535f829209e4042535d8692049c07f409582be067c3f387e50fb23d1404d8095082e002407d4171814e05c4085535b829202129acc12501f54d5e7bb80808afb089417245778afa15dc3435355a5364a42967c51d259d4d4e14f92eca6a30fac1f38662a69f1bb42d4893ea69b059c97d534b886a188c22753498c86114a9a3c53b01ba49529a2c43508994d0e2da92730da610ba9a0c8a10e4510862d6825b0692108440f8fb1100603fc0079296a67f0a14045533d879a0b1a99dc4ab023603ea99cc1330a4212944425337825e020a99ac2510c7a16b4999c44f10e2172a998c54108bd4cbe134807ea6370f4c98d532d8aea15ec995d08f09c94ca61348fe0a64f133489cd13910c111c60558470a64b1a6423d53238e0617b2990c3e304460b92916c4b10a8648b2959d2b301014c7e0179254a4c30514930516f809245ba228c53908a1399609a81291cc94c76021840e96932d3c24c8b48a63714f40d1484b9096112a40cc81900f94c663228452a62f012403a4a4985f229224bec98512fa122c4bf5255809210dc92a8058a39b005c8e65315886a18c42264837809200bc41b53138a76112a988c02903f14c3e295844a80d74734035530d807e103a985c43708954c2608f80a10e3d4c1e0b690d0a60b04d4981c26b01054c0626e86990e1d4bfe0a7808497a301a42094b25a1d64012590cbd1164a)) (q (ReplayFast.packedGroup 6 0x56a612b922aaaa7096caa955a7928e03e2ad2cf75253930d661a8c330649568e01e955eab43094c6e6559f84a630faacec7d10fe9566e21a84331bdd566608e8e22aa8718fcaa149398cde24e2662c3f30aa206fa0e0c1c11989565e12a8c9eab2b32246458324ab2309ecac8545181425142ac9c111021604fc1aa55918caa5582a82c70d2a0914162828482ab1f09bc2d4958d8c3e23eaac5c1292159562638295048e171bec3855587828e525aab3c25d2acd5616094811d1bf5560e59f8b4e8baf175c27255818676039aabfc89d036d326e63a813119352f3e5908bd3179e166c5914d23826a047469140fd81f203f4007841f04894cee99d9182aafb14e4a30553d8a5e518200bc225002e07d486b82f52a7955ee06180e8aaf310f4926533b844608741924f8782be3e1c99d55779ea243caabac14d07ce09ec38683a128e207aca23556f861a55baab9c15f013555c60928fccaadf0c2c15754458a825112991c27b264555b64239312aad710dc74c4cc1998201f2ab4c43b24993ffe2a08ffeaacf095474f556584aa3952a61c70d0bd51146a61887108a1558e1dc8616877b043c08583bd03055576150955ca8774224a1d556187d20b92aafc2ed05e207caaaec2a30649556e10c922a9fd73fac35c869309d5556635f91b0aaaf01fc84488470f663d1421b884321a20644985555584e6051c8c18718a3bb09748ee555386924a5c00780f8aaa346b49ff5399a732431aaa7c71b10261d343a98a28aa9b138c38b554b82b206faaa4c13b024638ca8aad15525061cfc335873caa8f0fcc32c82e0aa8b0534a9a54c38dce530aa2bc27328ad32fe1f38cbeaa8714a4224554188761e7aa9fc69f11d154f606a80beaa7728ac0d98a08aa7318d496655378b5218842e455358a9e13a2a99c5a90c3e1722a98c6e70ba154be09a8ee4a49b0124926552d8d52184a9dec441277954ae20f84c6aa5318842d486e71cbd530e31094c2aa4f422c86c55258a2a3eb2a91c84703025462a84c3e72a11548635386a90f2d030e0df80c30375547e357951d8dba1e62a8dc6592a2154662d486230b99545e2d486230b95545614f88a9915201faa89c4c1022154462a98464a9d701fc3dd87b310063d14a758098aa1f05740dd550d828206faa85cf4321fd542613982e4a69f04ec9a7550785461cb430951598692048c7e0915890230c3407446a58a9a4afa351c1310dca20422fbc6a30d4a17daa82c4b7028e13a2397c72f0f2d476e2a091daa8b3047403e51dd8c465162244c48923b9540e08b819caa030d247e054ff85ea07d2a44c14129111b3e0dd83b306f61b3aa7ec1370dca24faa7dc61d0ba153e61e981a2a87f18eca1f54f785fa0c92a7ac4b70221170e2e184cc9eff3dfc99754e5886a5392a79c361058953c60a684eca9df098474f54eda5963f729adc04126b553ae00591fea9d3036c09080b8a9cf15142588886a50f0d2494354e58b5217e2a71c87108914d6e13f935aa9c3099c37685d0a9bf0a5c2d781c3220153761a48ba0a9b71dcc15554d98e0a1e62a6bc3b507ed39e61e78e78a9ab1bb442c54d3879a524606c9490901b40cc40654d1877219e2a67c42f0dae0d62a33c1190692519aa66c1c329970be40e954c9838e15aa822c5ad2089531e1268f60a43312c490c4371868e0dc2a62c2670dda530e2d485cca983099c37690ef826643baa5fc4ab257552f642292d0a4073de4901513f895a44faa5dc72b0a861e5aa5cc0a7005552de17682f103f152d62198ec2a967000c99d54b1829e0a227f4cfe9058552be18f830d01cd52b6113821f064952ae2b68f56857b0af415a8b0ea953030c19247dd84ce1f72a53c5ad04ae4462210c4ab024e1082a52c52b12755236126948ca90f16bca4354a3805207caa50c2671b19527e37385cc9eaf09447ab549989565262a4ec5ad2456526e3fc85ce90b3068c42c84d0a933046c26454978186029c38c549590723772a49c145096e13aaa48c12b0345523e0c08808a91b0f3408c8349058a3f04403548b828a522625b810ca90f0a5c2fc5485876e0fd2a41c12f033d37fe08e8129026e37fa8c1c01b2305520617682f103f551fe2558125099951f66b685291acd51ee1f383a09cff10a42f44e67826e04d4731462d9cce04ec73f4451886a18b422854799c8e14a47274e9784aa096474b5477895612946955475886a35aaa39c4331acd51c613d870d0bd9488e911844ca8df09ec8d051d38386474a89dc131227551b62f2842909c9478625285af23c1515e1119456a8d710d478054698956129471a5467895a058407e53b585e60bbc0875173a76a02f2260c4c122e5519621485eaa8c7211c96754618d661282a2fc69b06015176402884ea8b74a6c03e545980fe10d43de545785fa07d2a2ad1ad24d9514e386814d1125514608e80f8a15710e4855534f84e24d3a970c03925c141a608d9068a20f094488353e384964f8a9ebcfe727ad420e21b9082a3930a7c8e4535d849a4d72804c12520114d3621d934ca33712b48cd528184de4a0255ac62515693ede3218fb6a79b2abc9e653af8a964eba20dc01308354cde0179336a37b00c48de4f3f862a3cfa82ac6592121223e12890548d171934447432b86561a2a391c3ad0e4510b613d842ca89f1a4c35e52e98aa24ba293ec3ad24f9) (q (ReplayFast.packedGroup 6 0x2112047c4cd011e170c9a38c0e8b87023c26684372422044c48487b30f7242247a290331eea211c632825d18e2321400685c302ba504a2e1c2ef05e6319c0888c27094614d42e1938e990b0bbc179960298e300bcaab4c65985601249e591b902ba23aa047c4cd011e1ecc6329211022601f404080370492568c64a4c6598e249bc62f95a304e609248078c6498cf0bbc17994f4811f023c7a2843705de0bcc6338079096e04440ae9623012d023e7a28437011e025c8dc815d11d632142668cc9886e09749d5898ba11257aa475c2ef05e631c4b008d00811f011c04788eb18e1023e023800b1ef2133418983172b8601e40bd825d23fe023c45948eb80f2570a266c4cd131601dc67e88eb2c463d1421b82ef05e6025c8dc815d18ce580466c4c6d84ea568a614c4730ada4c72475ccfd1e8a31b4266843711d6309c024961721a123ae4c58c6d21f633f403b84370cfe19c418482f1062e0bcc8d5814301c61c5c47580472c1523ae7a282ef05e6025c8dc815d0222128c25e8c29199234042d686ed01ae23ac3cf51ab899a303c02491ab27cd33f66368845086e4f9c27a8cfca76b070c67dc0392ad931b64c584cd2c0a319a4c5c4cd086e30ccb1380792422044c9da87e52825133621b84cd131631344c7cc6d108a4f9a4c5c313062e03bc0bd811502be03bc4b695e102a91336189831701de05ec62192a702be0bbc4c7834919850d4e3e29033046f0454a09409586d2329c189831705de0bb4b0a84cd01de05ec11b843702be33ec4c5827b0e1a0e7c1cc8113078e0fa462c853f012a067c14987e506a64ed67a29624931730fc1a4898a99f7057c0778c4d0236054c4b6498b85de263a11bc11706260c5c077817b046e0924a1d8080846f057c21b811712121ecc7a28f410136025c00480f9046e262a636cf451e823e1a266d615194e0da4b0f93b52c4e24248448847099a4f9c63644cd92121ee47ba815d05de0bcc908811102b612f413d84a3025210dc0b38cfb0a6a5774b1484ccac4f057417782f31866059c08884bd18a14ed69da8c33189a10dc03c9625025a589ab14c6dd0c3a39fab12d0d1012e302cb11c0472b854ed60949624a4230c4c18b82ef05e6042490893b4ac3f0da4b0a8313062e0bbc179961f00f257ec25b8113022205740c191b72c45589648496250f71588e21b962318aa0a7c04d96278f8a58968199412ac4710dc48493cb0f663d1404d8097008e570c14f8c2cac430964454561f862a0c4c18483172c3630d2b0ec2772b45586ea1d8908ac330bc4176857f03f54d1e0179346ac2b58546535617a37205746424aff86922bfab01d1b9012e580c6145615862a0c5c9549613808601dc5f44c8585de0bcc636960119f50da66538315062e0da403b8c8519124aa40218be8990b10dc6428515109a13d2642cf8d049209d463a85ad182715cc31a85ca86d3329c61b8c130ce20c2435e836919123214423884521123d14b094c85886e49b497c92cd261649ac6468c850c3a14642968c8f0b6a1cac3cb8c83068649cab09d61304920954ad18c74ac2701fc8418037053e31d48a18c8c86d300fc17882ed0c6a54e4423908903023dac9378c75044a568c0fc9615049209cc2b68005010231e42e88369252d304e61b8c13005e0124653961318ea1c9610c82550e49584e017961504264dac31486352c263232b0ac04505da557c8e88249191218d49fb55a3844a568a62ec113026e047464195fb18b9419e10c9066ac27450c64456118b06103ab07c41312b9583617c834913cd582e021802aac13035c4a75607a816211c817812d2539206601a8818ac0b0514afd560382ba580625e8110abff051cafd46f18d1a1bc2afec25d196d25de17782ed12ee25d41af8978810b0a1404255fb896e4ed2afcc70102b557de7a0937e8e0f464c38385eca577003495d51238ada448c27255f58fca0672ae6c1332b9957ce36e8e5eabe31b4434355ef8172003c8ff55ed8e32051c77255eb908e13d2af4c515109a4e827bbcf7709a1579e11a855f07fe07daa91c25b2a4557962b6920ca8c71fe40ec52b1a562518aaf1d5170a2a213493655e184f23e32a91c6230a6a1bb4a918448abbf104c80f55d78caa575a933d0bd008a103c2b685790b92423c93355dd8a6a4d528eec03523b9576e380946ca9b30fa4a6c42eb89660baaaecc0750f624ffaaebc7010bd95756847854309ca1e5423b87290d0d101e54583050af61a84203533789c61792845d337211640b2a24c2532891574e7f38bd4a8930d24a2455378dca54daae8c2790286022aae7c1392b9b1bb426855cb84b63732411c823197907060e091feab934654a6150e18f6e41ec00b43cb879643829b6c03726da4be2ae3c7f90b95571629d9332a2cb56bc8b29296a667095c2d685730c6a4cca871c13721c65696ad287b8ab8700fc4a155c18ae63a6aadfc123006e4c0aadec94720e956ee2b085bf0cd6160a5f0c47517c14dde3599376ab731e2c93655b79bba0be43598b90a6274c4c03f55b58ada4c329bac5af26ea474aad9c59f03a5463e212918eab6319f4388558f8ae6563aad7c03902560be405b40c7818e121aa24c1c3289156b6256811f2b570d249b1c1c30b5e094c9b19074aadb0be40ec5313a11255b28d6d1ad26254d6609a82f926b2020a438c8712a2d) (ReplayFast.packedGroup 6 0x4fda626d15b188530d60e58067062a0c241168b0b0e42085c4d34b1d8bbe26c2390cc3d234e50a409e872096172a2401b93f70c86329a546c683062a15fc8ab9181114201947cd858d2b862354467859311992a2612496190de125de10b8c1891430bc4176857f03f11c86652872118c11c9623d931c811f0c5418482f105da023a203c215133d08f61f38396805b00fc20388a1047a30ac0248045193e00b439248fd8f6e0e8e35f8f72847b011401f802d047a0a4c14a829f07451dbe13d92a487470e8c3788c19192208643b743a3862a0c24118806704f60f9c16e861d0c9630b49f68ca0847b0e8c21b8045007e00b418a831305de23f437882a513a601fc454823d229e305c8d58c1891fb00fc2da8437005a019c17782ed0c9609ec1f3946f24ee0e5c36e811300fa1ecc3dc8f451eea431c613852d21b90e8e21b8045007e00b4033831506120bbc1768231074609ec1f38397022601f43dd87b310063d148638817182d0e8e1898315055e00b4378899f115216bc1d18cb8914310dc2038045007e010c0338c53181601249cc886586120c54149829f052a315461e864b04f60f9c11882dc880f011401f8043005a019c18a831306120c5c17782ed05e621944508c53187630fc21b82f901b603a49268a89080e05742018a8d08ea0d2462692a3186922864328045007e22849758c93026a425a450c25510ca0124016909490cb011401f8043005a302c60b8c1d04d60be403f87bb0fee070c9ac81d30b3e4fda40bd18918591c8e7b0829720620b0a390c2ef05da5832378c24f04aa3242360c51d28490e8e0228b0a811f08cc0f94067811e0a54033432b908e21148448f452105064693c800127ed05860af962680cf019c0c8808f02c209440cbc24f18a5058604786430322023c1588067062a0c4c15289b7051a277c0b0892d109a065c3a0845307460d7404782b1136e0bbc4e982ed13a20c2429a852b065627541c582e913c6279437888650e450cae1d188071e8a064c96a419782c20e8c4049089011e0ac418a8313054a0c241fe89d5032e0caa1d1c8071e8a20248448191210630da0cbc191011e0f4c0cb808118b1058604782b1062a0c4c15289df02c2023c158844700ce1992195c067011e0e8c1e9832b19110e8e033808f1a0e0cae21b9215089d0586223808f0562019c0c8831506260a9417689d1136e0a341ae828b0396277c162865f0bde0bbc4e983a30e8231f40b089d90eee1e243c189e513c2278c36087210656205c45041618e8217bc04782ef13a60b141d1835d136e0bb44e88313062e065c29a88fd12e6060c1ca872b13c627943468a9a80cf023c64691ff201e019c0b087bb125a0a5416189df136e177c2c589db0b2a277247ec2c5032626320b0c16119fa32344bb808f056202048ce8c830226045caff8b1d0502317a033c08f23fe403c03386471865019e0b08cfd191a25dc04782b106260c2417782ed07fa019c38695ff0736044c04087b31e8a23f46398437052a55ca47ecc8d02c202048448847201e405c4bb406792ee403c6419089108e023c03388fd19fd019e84488470a7e4d22030c06700c200aa641c16119fa323464d808e82c3023c321816098a3163430d4161811e06440b0897718b20f4c29f926f01b241720b0c16123fe023c619c29513bd058667e8191191a25dc047864718aa10d414b8161189a4e3c4238f6b23a6320a0b0ccfd0322023c3238c55052e47fc4bb95ff0a7605842a189d882c330cc189831718a205fc0b0898ca4df06444bb811324de57ec08a8c32a4df06444bb812d1899326e1588081233a044c64d8281163947fe18a808f05620c4c15251ab8c863af267ec08f12ee330c1e682b119fa0c4c18483f513ea1784502900f8c86023a67ec08f191a0ac418a8313054a4042646c191011e3234127824d187d32360c8808f191a092c641cc8318753236127808e92ef06440478c37049e023c0c88c3712ee3234321819127ee30da641c04519053236016803718ea320e140961898f315fc143497798f2023c4bb83cf191e064461b826518ba02048448847262a323432385b50f761fdc92d8c830e0217942b6857f25c231d24bbc191186e31e462e808f04ca0ac4189830907ea27d44dd89770bc2281432295f9191d332e01d9428990b0854125899c963b0c4c18482ef05da0e5c1cf870307f906460c8938d011e0ac40c8831506260c5c1528c8502f62c7463a8c5f052a057c4c64b1d83223e341428b1d19bd32160a19210963b023c2e18047086e0a5444b8f3d294d28260a790fa839f0a544aa4191811e073c5048ccb0c7a170c023818d852a49e20c4c18d0322062456d418d952606345254b1b852a2752504c08f18fa0f340e782b106260c241fa867f0ce22c6c38b89f585de0bb44f4c9e913ea0d945044b1b811e0f341898309062e0bbc176960502f6039c87d89e913ea26444ad8365032228242708a00961730b410a8ca0839f023c63e82b106260c241fa8cc318e2023c1e68c95011e31c4158831506120bb41168b0b134a073c4f44b0b849a190c10b8b1d1616177c58d405b80b63d749154b8386d60d845c14c7180860a0cb0c4c65883e133a1b4c7f303a50256a3185ce811f329c1b48095011d170e03b8043128513361379596811f10dc266808f02be045ca1c88472532))))) (q (q (q (ReplayFast.packedGroup 6 0x21c49a54e8f8062556442d493d84ae43ca49ac16720bd24ce2a0843f08b9242e050811f0171241606c91ba821f11ac234810e8db7163c18f900089f30f0c8a944f38846109436d44f189e224f449984f9120913c6278893509e6242a6e4cdc91d1d586610d82171a813aee12c8eba8e8b1c6c3a253818e9a4e02450c0451141516601a9458a0bb110482e54a5830e5292990c27326410b9e08e82e6956b10f455a52858a8a4a1211ec149047931760948c5ca9db0114b0c541f887e507a991c6552645539e0bc94e688df110ca7640cb819611ba640c067190133ce0168cf29f3b54847ce436f82560dba9b7c03126dd475e01891d68f5f1b4421747a38f461ebab1bc0a102422f323d5c21b0f5558d606c91c4ac6714c495953ad8d664eb2b18c0d90941411e2969046ac5f04f487d562da112211c9a4562b8d3a11eab14c0310a5a036c92a52f78866211497b5627a0161442b12c049053e4bba942c4b125094f862a493e0ac4710ec7a2879f001a46e2a72c62329c9587e2a38ee89f03110c7c0541ba112506a75dc25d049e3aea7a4c001000a3d22b0bc44f08e64212b0ac29f065558360e182170e45582e8798f7910de15cca8b4f87908e3e1c42256038caa1c0473f9196a58b08549625601889a1ec486c55fb805e488a865d26d21962112afcd1a7228241dc34e8411007e01bc03681e90362570c23d95eb8d02160aaeec2830bcd1c8e3158722ab8711942ef8f8eab4b28dc7c589b0ab3f14bc5155597926e0a92ab9c611126e1b4aab6c3d31ddd556e0008f68a56f16a495b55578c560a6475e552780fa53e63dd880323113d7602e8f5d2ab553d6340866d08f553bea939290a11b22ac8465205887a4812a75c4df1539537e12e9514a99f17748f150838372420c0dd54c184d253baa31c30b0549446e00d911aa84b1acc5e953e584ba438a9e5c6b30c662f4a304c60907861ce29ccc01b004201ba011c3c125e10076011801d00dd3e561da83c10379302652087458e8a3e5460493988e8b1d243a88745177530263b1874d18114e663a48743176d30263ac8c08a7031d0c3a58bae859b0b3419c94d6a0bf149c82f5359825a470a998d291026e56928f5d13b026247ac4308001206a495a8cbc701232d4c56afb8856a5eb4c7404585e309d54bb601f88ff08121a742b08582a5bf09a414a94eaa5bb000409680091f9d4afe0ad928ca54b0a1497f4f878fb23d147c352a3a48210ba94cc411114949e6208920881eb03d4419526f8b521894a505209887e4cc28ffc0e5129d453e0ba92a2a2572acc3c950e78a96439a894c4b9097610a4221872b0c8e4b7c2f386110dfa482287ed2150899436e03b8a9d20d741ac93950c78a6a18f49c78847205e0604a6050c1850a1c0c96f46a384d24eac3dd87b90a2a3dd4884841f0d45425e2a392bea12b094414a9109291e50fa841c33b01d141763248462a02f10d4957500f850a3e326c8c3590db2533a5fbc02f0105159e0a19388841b08342b3858c977b43b42e74bb18496537a4e7c57f20ed1d3e4e7874f175a1d445fb474f8e9e1d9c5de49cf8ec61d843a48bb09023373c0908d908ad3553c5164103863e2042064c0c9020644aa283c4b1225215a441c45018a0e140421748058afe273a3f0c70125bd14de092807c882b14dca7c440780924f9215dc9b1134a0aec4cf40f58fc2201420a40f3806e4fda078c02d0b82019c33f867105de0bb41f3840704e605343878398812f10dc07a87c10b5a09748538081000a0004003809701e203cc87e929699fb33f44239089005a33fe12e90c281eb4224853800701e933f6a9c802c993702f424b80b6991b18d401b826f2502106491140fb8fb203ea00ac1c3069200e4050841b002a436a585c2151615320e98a8631108e488c7b58c7d800a3d82639c437218d30d6221894a961701249f192c2951b1c34a784a89909a4d124bbc21912ed28d610d936a9353052499f48fd85f227ba432c1412bf51aee2da9272885b092c879440785de0bb41f38273072d08f617782ed04f208f2179c2950062036c976422b827a469a016ccdf005a1aec21682f300920864115825522fd08ae21b82f3009210b47b987a71e8a02643d487f10432019c115915b0066072c43281c32b3e532c61f422b885a072c1798049062a0c2411589a9080e2a2447e8ff8880f0c5418982a5187a0a5420349a9885a0bcc019804900ce4fac7b982190f521f643f889a90116052c09e8149196631849c08ca49353070c0e58249050a074c97a8ca4902f225c7a28845218110b64508c9485e7228460b831505e20c5c17989a922b6302c01b825500fe1eec40188170c9610b4489c053005510b61778079181e10b41978c1c885b09ec21689130c7e30ba4d4c31506263064152829513520a544508c17049610dc023889725ba1f1a450c315061258644508277046526a645c89428d7700b435d8a8d19291c8612c90c28d7700b461a86bb16160c5418481cb045a019c39082170d0a0c5c814867106121af417882f3116a26a44d9802b00c6124c4a846bba2b6310c3388309186a1af434183150b1a10dc01b86bb04aa488c6398a350b3226ca639c5970b4626ba626c2af05b51aee34283172052019403486bb2b8530d601686830ce20c541848c35189a00dc2c68a130d7a285c2cb8c5f84aa) (ReplayFast.packedGroup 6 0x31844fa827f1dca0d7c1b289a50f0a26d24fac6830ce2160c4fa8c9898c3086c341867100ce061c6308583135a31d41444c6180ee010493d89430ada011c7ab80311eb526be33f867105de32b403390fb16a2052409e8cb30e2e329463089778dda409a475c18d01e21934184831504661a0c33888eb135e4e342c18c9112ee27d62b989ac935f3b2433f867106260c2417782ed07ee1c4465286e713e627d2475c3090ce21ae418a82330cfe0c4c17689af271a0fdc38888eb043626cc4d089a5136a0dac4fec7591ddd26be3418671062a4f4c2c1858d135d23ae61791f71839063607888eb031a27f40784c9580ce1a0c338858310561c924fed60119e600ec341867f0ce2329c667864f18da019c6748583192a20ac9af857319ae1c3c66186e914650636078861d13fa0632897c02d199d06362e18047031a333a72fc5830e4927f607888eb888219c43428411153a53ac23d40f191d603c44fe8ccf052a00b421b85ad25be0014000824118333cf497749fd989200b421b921509ea00b2078c8eb0c3a30640788cad13fa30f2078cc1911d65804679861d0c9e397c62c8c49181648bc21b85ad187603c42264e5f99e633f467c8c230b5a00bc7fc92812caa397a60cc8eb2c021874653864f183233cc6248437293d30664758cf30b5a0c24338864f0d7223ac679861d19fa4a04acc8c9891d718743288649183223ac61e8cb7006a01fc3dd85150b5a172c2b6907691d7306432686490882187447592ad2cba084c89782950586202440390891ed63d14b2f565d8c3a19243268c19255a110447582f105da597401e81f90ada5984897cc59186e05841e9912eacbb192460c965b8ce21a0c7f052ad88821a0c33892ad1fc3160c83b4ebd806a32267f092de91d7314c68382951d7a327c4758c89255b00f43388685082210247fd847a91d70a541e992ad02ba057c0b388ea98331924328861d1832596c62996592ac9596e18483150466596cb2e8c0b2cc33d5c43788791e8a3de481a965f9e924cbab2ec21b291d10669ca82c30832489c404548f852a3d5ca4782c2acb7596c60bc56d0ae657ec60b565b8ada15ccafd8c3b2cb30a544974c1986120c5432882330c92111c30e8cb7187a30647fc87bb0a2a16b494085cb192215b4afd56578866488ab2ac7bb19321b9c28a80451dca172c139856d290158062e0864b005a32b2afdc045296d26be4d989af0b2626b2accccf919e619fc33882ef05da568c13982d70e223b9437386b317322e941af8bbaa93f16b462c85392666112461d80f1908e03c40c0949f187d53ae8d39039082253aa392c6710d0a1c92ab2c02d184619246154c758ae631d4a6fc14921f54f4e10d8217182d49ee02094b69833308c3288c18a1fb10dc87e49fd983210dcafd49f393e60d7c4fe51f7879e27d28e7c57b239d467e5148a2b0e8628b284ac05100dd38fe6c782551c0137fe1dc873a9b2f37fc71f8d97022a36aa33bc67708f52fee01e8bfa9f8f16b484a4e3f825a3f1a6e4c2511b912b1e01a8ac69bf30974ab249cb9bf238fa4dfc4372c0112564e58495137d36869e98da0a2b31d0c54d4fdb849e37225fdc21f10212bb668782191b652bae2da85ea95c7048408e8dea8eaf1d5c4c24ac98a5e146c6f84ac7826e4a448cf80be8b332b1c2cc8aec958f2b8c563859315912b8e2cd85a115d51e1e3c383fa9313261c4c4874313091b0e3618ae292ff123c4bf493b8a4624ea57dc1c70d0d2bde14a948c95eb3ae409d81271b1d2bce7778ee90a523b92577c25922b105fe1db817e958b2b143aa874315e923c647888f5091623ca408c1c503ed168e2d18811026e5662408c5a310212b862d494de86530ca47724acb8d4e1aa43c74ac595e62bdc3a48afa913f13b47e484b509cd1b0e562859b15c1168e09a811f1fb516665778595159516462d1859117fa16645fd420787660d52101c20704050eb636183ad24f6227c12891f6a9d300c423a94e88f971f2c7a0871eaca7010404355f5822a23e60af8fcd2be918360b3852128121f148198f52878710a428b88f90c1a0f0c2a38738aca316f4217564f8a8e1972b26c0371041592e20b92bc9efb12ac7be947ea843427427a45d7a482175c98e51c582ce4714a10905eabe757cc8ed556982ce55a2347c6b7155e1a3c2f2500da4b204c48065649886e485495c54678b6a051425b827d0c9602348d985e8a59b059c9025231a59a33fe423908919fd080e101802aa453158c01551218da21cda7f5c64908b93e8e21a8629271d2c968758b250d0e1a840fd4bf98a6a48a491841db867a3faa0eac1db000a07525decbbd1d16086c6a34bbd842e08646aa4b938692519c0e18947252d2cb62d791209657059c722466b8cd63e8a594c56303912c9e5c9835f175d2c16340867b09852c0e817818117792ac655d8aa909162ac2580d28305c516662cc8b2a8be30a7c5828b010be22c0a2d1c5a3164e2ca42c98b2c964f16842cd8bf88b47168c2cb859d164d591e0b692faac8b56a43fc8f56a39f481c8e74169823641a40af8003033a05a48d8498f886e263ab21c1810ba159060bb8179295949c62da9270aab3556492c563f8c2e1844107858cac7b10447a7563b876e0fdaa77c0db006253bab1cc2f91ddd57deafb87caaab31edc35f93e8a2a721bc7bc90f290e3)) (q (ReplayFast.packedGroup 6 0x327c62981cd85e24504119418d82c206340718c3d011232420c6c161031a310c18486710ca61ae4189864901c6016c1248315054e450411980891942328c9e982970d662c4a0c6c5c1005a23ac624416181c6016c0b085c1005a07340c6824b19590736071805b0496094c652418d82c207344d4818c839b038c02d824b1879063618481610ca60c4c32480e300b6092418a82a70b16072c11682ef05da0ff41cc85dd13660bb427881cd03a22c320b0c0e300b60d8c1258cb681c7016c16886570816038c0b0825718a5058602d82d10cae038c0e584cc81c7102c16883090ce2196435c83130cfe194439c865700b6092418a831705de0bb40b08d07193e314cad182f118560b6412c8eeb031a0e641cb95950e1e138407189ac82c30b4432c86570cfe19c43c2870f0f0a102c02d8249134a568c17882cf05a20d34aff805b0492195c32c818d02c126b606b954f12d5058618b830901c6102c18982d10ca2016c12e8c55181630dc06b817b02c20a7c52d47858816016c12482ef05da26b417882d9073209743c242f185e20bb402281f2935b102c4d2805a881743e402d436384ae016a168c05b0cfe19c418a831306120c5c1b1840b0b82192c32a802d0b1633d439c86b919f2326412a825318923b94954823d184608c464080e30432035c5388a7514e617d43a68a6d05a229ba205c05b21f20d8c679805b0816269612e8c3a8817016c12b8cf2831b0f9c0c6436386c6102a3c2c25b187d102e2058cf300b60924ad1887b04ba302a205c40b00b6092430e80452abe084c018936a881733cc02d887b04ba31221b1c05b0492568c450434d8cfe19c432b86590e21063633f867105de0bb41cc8397029a1c3a02dc18d0d0619c402d834d0cae0d8cad18fe086c70d340c6865719be0d8c14f89ec86c727b42d4818d05aa0b5c165834d00b619fc32c86570c3a19c4176965b007a09cc4d287110ada104420485cb10de3de46748cc30dce090c205836289e30c2433886b916222dd42cd8b7288170d7c5ac434d8f0a333a02dc78513da26bc1a68c231892016c8b48c9880b706344f68785069a26bc6248c23005e102c02d831506260abc14f89b6881710f413b8cf30b5254521a6c9af13da063402d867f0ce20c4c18482ef05da195c32c87390d72102c022834d13ee15b44d684f1185e271416582d704e6307438886e7053e2d8c5ac835f16b927164f689c5031926b618486710d720c4c33f805b0e72162c4f6818d18b226b44e2d55f059e0b6414f8b3316721d3459b49ad93da10f462c83130cfe016c39c818d0c3a19c416582d504e61c4461f829f0dce26b45bf859b162913c60c6840b13ee15b44f6834d0b521874912434d881601140c683090ce2196435c86571a0e0c5418b8053069a250a205c315031a0c2411886570ce21a0c2c186590d720c4c33f805b0e72162c2058bc906121a1418b845b080640a44e2440b8ce21a0c2c1831506260c5c205840f08b6115c80080531e7e14344a18079119a06142788d010ae63272475c08919311e1647589ed005a019c0c6861d19fa27d42b687852a2d27d64fa8c3b13ef0114afd82d5290127d65a8872491d733f40e5802d0b82019c341867111d618744fa93ed181527d64fa8cfd188527d60c68c6d005a170464a49ed80b633924ebc52109f52716074883c935f0c5418b9612831b063465349ad8b5217e45bc8b7710fa1d0cb214419a44e21f20c6c05b031a106414a831506260ab420889d6883326b418a831300b60ab420c821b1366267a20cc419138a0c54189805b055a063433f8671061230b461582990ca61ce435c8c2f135e116c4f2c9d913c21d2c4f24419935a016c30e841913da30b460b8c0b0b52172c43788791e8a40d47b4800100fd27b610d80490d8a596462a441980b626b418a8313055a18744f6927b008215b44d9955f0b8609fc0238419185a307421e9217220e21bc40394f30ba1106610d841893db016c30e93d313da15cc65092eb0d8927b62e086710d06160c9e982951621271602d858a936b0a644eb43638cfe19c417782ed16ae2d6c1b2836316c6553456a49b3852a0a7c65c49af96d62cd45b685df0b262da24d6c05b06120c541168313055a26b465381e9202126b60c68309062a41dc11946c5853210f49ca418d999e016c0c645f7872a06fa1d3c4350b5221bc42085f710f21f3c7a28299156a3da404d82c527520e9c95d84f7060e1b149a049a5807a52da4d0c84726891e1628a8a88831b00b42e0865e81e30be458b405b80b619242e0802d01e206343258089193255940198b0b1959016e0c68671062a0c2402d8cf32aca194432682330d72341c65b821b0d6626ca02dc18d01e21e1432889a100ce308c43d85c3008e326401982190ae6016a4d0c3090ce21e1432786b9031a03c4341867f062a08f443d87110462160c4d285731342328c64986e71369269617782ed13da27dc4e28a3314620b5c1b289fd1405268617782ed0b4215cc4fd89f1147a0d9464941999eae066444b48eb8d0a160c98e8b5108f51e164758309062a063411980f10d0619c44d787851846305c03389a127a6160c4d649a18cfe19c417882ef05da01040f9827f2006307487d8c270e2e04f43769027181d1e1630e80f1031a23ac4d7866506120c5411982ef05da086c4ce89a11346) (q (ReplayFast.packedGroup 6 0x4fda37dc113023a04a46fd8b73006a1beca29870d16160924140807f0f7642243fb884716b615b497c8e09042e48aa5adc07f2112211c5ad851909d210a42f2861d089a10cc7154b5bac5a01fa585d453049e01fc844884716164be46374b0b8e1a17040168bc909d213ac28c92412342187421b844e8df704a408e8dfb16e6514c38681130b8200b401a807b18c638642198523104209245e484eb24822d7222ec13708ba0474714445d88ba04a408e8dfb1086044c5858d23006a1bec4498d2b08762d6c96f8d2096b7153c1f38fb90376030c44e80e88df7153c36e87050df634c45ad8d2f0b52188473d8d2107ce3ee40dd80c301d20c2c44e8739096210fc7ff944d0a192d6e9de8d2104d218ec6444b0b822604740948dfb08ba2d6c2f7854f026a41dc208856d08ca3fec58684232a6a2c2c5c28eb8961704740948dfb24f2153c208803f081211dc240951b10ce2a6406a8129023a37ec2a78b0a96b704a408e8dfb026a044c5ad93bd1c5d2d6e208854f08ca3fec21184412a6a2e14712445d825204746fd8135022611747168b5b0e1a388222ec129023a37ec2a788430226303c6918c111a5a1c34a29953529e234ac211842b085212d422e86530c9234c4a0087371a5e14949bb445d88ba45dc2f24b5baa6a108c821494b852a3e0a421cb7316b604a408e8dfb026a044c4a58c0b1c42036c01a8bc10e1a210ca9a84231ff5210e2a7870d2a6a53c42148401298609244214c0b981615fc710870d05025194a9a4c0ba17e38b25e4c2eb28c92f067018f391c592c2e4ae8a0f2a3622940638abd141a123c50b494b81b600d4772894b178238143da8e3704f62c2c70a4bc1849209cc1408e151c6e0a54960494b98d631a406d8bc10f6a252c71b4bc180aa38148b48e390f6a38dc3868b691c2a08bc6424b858e1a1c1432e4b7788e612825b9c11d026e38a25adc11d026e01ec5ad85a316e62ddc5bc827b0c5239042da93b90c7e390a5bcc0db006a26fa5bbc11d026e2d6c7db8e1696eb09849114b7396b604dc03d89cb0c6a2d6c09b803500f64fe44e54b698c9649da5adc129023a37ec09a811316b62da45b58b731c4a3874124803516ea09747254b7581b6514cb01947924a92dce06d803526a52dae06d883696d3036c01a824f00fe1eac3db4b5b81b600d45ad884296c7423c6754b5b81b6047401a813516b52d7671f857f29852d6e1248437263e26fc86c924d0a72148c30e87a902ba42245ad8b5d1072429c7224b5d84ba39325adc5b50fc246847774b59861e0c2c0c14b57a40e49c25a2c4b10a86141c2724b398492488a59bc5ad04ae172a59ac41f0b912cce25286e5235127d610a803313e920963669014895f0c641858232890b12bc83a43ab875632f40b7848510490ede1db8182962f129421c924a962b16d4324868e962712c49e84b11897a042a425c51d094a212a475c5a911d52c361348f5910de21e47a290351ed200049974b07aaae3ae256ac6430c6a3ae49548eea958b1ec49614a8984c63ae253acdf91b4129ce076931c94e3421495c44f389761ca4279851281f74c1c0b684ad014203ec3e04a6f8492093c7c68dae94db10fc25c842e94b718ac10d9392946718dca554a03968a421c59149fd8c92185a4fdd085089127de32190fc93eb012496188ab1ed1147e252911d0dca147c4f6d24910e90e9e14c863d10de21e428a83a710821f3c4268ab5058a1d4c9a549c58a5a4cca4d9c0c101cd26be2d6825b1b1926b602495d8934b137c26d84e31dc1252e2bf91572482530a4a1c5b50c9651ba48ac479209d23ae30f9280919f10449f747858d66245239ec24f18fa45f2392c0a726751ae6221864712951a5619e86b88d0b0ee436945c3878252a217dc68d06d60bea101c03f04063b6a2c5c4bb0a1913c61c98fbe866f1a5419b830281a303445e044e1a31e4152266d1a50afe455c92084e3280d102e7c694b121f510160a7933e873317bc3a086270e3a574a1cbc3f321cd0d8e0509068869b0a7c01b825511510586653816105df0d341778cce869b00fc04a805b22e210442308409084e10fc4a180470cfe0c4c39e805b08ca19c418486850d7a11ec2a7854d09be137462e805b130a2b1464796351a050bc613792b285df33f404a42ed8e561faa168c6dd20790a9e05094e8847b035c17c895684631a1423d4161862a0c5c02d80530d06163433883090d7a05844a188d1119e165c46a41618d060c542c6867106121af402d8045046205845e741cd8822058618a8309008a10141188160812b073462186710d0a010c2e1809522b621ec043823d054e137c23d42a780b60c5418b84650822014a11ec6830ce2584204ac0430cfe19c417782ed012a456c11e8b5110f6021c6798ee519da1c5c64c813d0dda0be463481d186922e1204ac5c3062a0c5c0298c6d255232647c68cf30386092413c85ad1dca0744b028ced0e4a1bb401c82f90ada02520e8cc8106260c5c17782ed18d205ec0af834905f22c1a0e6c6830ce2019c01685c118862d4443d8e5e832f1ea403a418d8ce24b4a0b0c05b0d0619c418a83090d7a038e2c6859080b7016c124818d01c60584a7686f0831b0584071805b2bfa058403d805b04d2065a0b0c161031a0744071805b04920c541848251187a073464841d181c6016c12483150612) (ReplayFast.packedGroup 6 0x39ac7288e6f1cc218d42b98c7b135d3f0621b8635209d31ee3fc93b48c7b3e3412490fb086e395c735863d050a4e340a18e6f1ca237ec0e185ad052a12ac880800d21a518f672b8c7b1cae18f47e08e6b1f1a092404491b71ca239b414a8643042e3fa4967463d9cae18f47388e571f1a092480a518f91fe34da8bbc145015646d28b3d23927fd41ce7308c7f00ee13347288643042e097c8398e710d7639b42918453270a2132839ce6118fe1334728825f042e190c362800b0e4504061a484ad02da46643e087d91ed641cc080441da9ea103a009c013083a571c0eb513f88ea27ea87cc847205e327a63dc9f71cdd18f631e8e6b18f639c473090f91cdd3d8642388451ed63d147b0800b1ed144ae42388451ed63d147b4800b298d4216296908528313f067e08e56a2273f344224fc19bf639ac7308643086e049c14a824d06923f0497250fd8dd214cc9be930aa1f3531413383a6a0e7003c11f50698226021a0eac573042e0752827d5e9135d40f621688011eea327a210c41b08414056044960d1ca14046a4d93b4a00f216c7f5d07b01753f863828b448d571aaca964fdb84f24bfa7e7c25327690ee61dc877324e93eae258925e94df09445374e838afe17b231ec63d0c623a0a7c8c7f72995221609d888498331bb42e6879b29c50b1e14f8c1921e507562e881d506d60b1a7c3c1c703f5394e8ee8e6e91ff015422380e501b6583a199c1f703ea071c350868684131a841994193841220d20c7c5190b8200b432a87010aea15ec565908f09ca11dc8f7818f248217a4124946f09d2044c2bf853b0ada02043dd87f70a463ba40c993b51ca5064e3dd87f707e61e5439395b9276a3ad20c7cacb2baa0fbc39486bd0f1d062e88988fe831306240c9818f0316294a3dfc69d0f7d1ebe25581fe817f4d5420b92b4817702fc00180ba87ab0a3453d432d874a0cb41ea46d38da61ebc39d4b1f963e20d45e74c61a0ee31845b94f8380a2084260bcc170f313dfe10d82191d191bbe1b586ee9eb70fac3cc4a8984da2a22674c13119d13d660b6924c9e7b0c3c83947a58a7214bc75246ef8d1a0bec3d286ee9db7050c0424ed38672314c0f491669cf70c44a2f4e5f8692385271fc3951fb1384674b82531b7d0c7e187831f0465069e13881a69933045c64c4e09849a4a1a37dc14d0df50e5e327839698e309ec9dc4b138a862c4a266cc710999363601a8d8c9bf311047f54b7388222dca6e7c3b929b5372603b887e815f1fcc0574439887244fa6dec03529f93696ae18f8c9b4304b47e745078a86141a6c6c2712a51348e12f92e09a0f05b46fd4d0388b61572680c14d09d133f61d9833106ea0fda199c333060533e61da956299e70ed415242ab878a0aaa676c30d1f210bee19382fa99d709540794ce982ce3d1a672c7d91ed6554a462c02f1189337e350830499af1aac18e83210d523b4a60ec5351839330e7c3938e997b05240434c99801e002c7a08f45193132e625d965083df095ca4e41e183c207bc015438f861e0e3a65bc29f25a932ce01f84b911fe58ac2044cad9b2a04846ef4ca585de2a825a3c46b08f52d0ea56929e96832d0c5a0848f168d328e8448c2c994319bcad8458b8b1605dc8004c9f895604848234c9d82ea4a324fec5b5088227f264cc15f27753256219954298df18fc764449b893604ac6374c93987620d43084c919dde0994764458f8632163449b45658b1a163c2b287350886185a647c39518f9322621d84a521a5321631282690d8a0a640008f7e99030d2c9e14205867e081263ec4e322650ba619c82d905d12d2e1e3861d057e0aea24dce6718de04e46d544979f56125c24d8b4a98eb097473b4c6f98de04a40968dce98df399c6d24c6d80f2013ca5c43d58eba0afc1ea4505819e1412635ca9d18c353d48884c5d89c63e7a62cc33905a60fda629c33905a60fd261fc4b109d11ef63de8080987b0d2ca424c3b8c22083c30b4c2f8afe179a616c037260930ae106802a983b10dc7c3844e981f19242c14bf184d20a5496f85ad000a00041208f3d112d21fe6e48fdb10fe36f25b9c03f08112d6e211845e8b871acc9bc4205840a170a421c2810bd9008e01181ba8eb30a04ae4445d97de2fc43ac8baa823b210c08e845d1a491bee2a893c689db1a4c9ce445d88ba13b408e8e2689db1bec094811d1bf610dc276813516e6044c01a8c0f183a38c4716853916b530763828e2089db044c09a811d025237ec5b986fb185a30742a881bb09da331423c889325e20f148954c1d823a38c40898135023a04a46fd8b730df6303c616803518563072616c3e71c4130ae0898135023a04a46fd8b730df6303c01a8539185618fc8034c2b9f760924a3d825d1dd5307651e8539184e151460e4c27945628a43ac8a00983b14e4476863f08a6211c844807f04924bcc8538eea981f388438694532aea0f9c13d8b6907424bcc32a9151277e38c451ec6b3148228f43a38a0696bb4a6c8ce46fb96ba1bec5b9845d025204746fd8035026a044c60785511c4238b4589863d04d2595c7154c178c021e4a607c665181d304629c9348981f00fc5e08c0f0c7a302c21993290dba224c7154c0f9c9a190c85b4c0b8c7a09a49114bc1955e50042074b5d8df6047401a93fb1c352d6e12e88208df7047401a81350df638443218b0b849e)))) (q (q (ReplayFast.packedGroup 6 0x15d415082a30c9616d42218f6f2592009400f955d23de3d0c0bb847f01a554b6aae91ef214602a4015529d897254b420749fb8a4604e42528475253a27ec42f87f72023070c12982f90072404264fd315193d55d631f86b3172955b618286a10af64c323d0c03905f2348cace80bc85d74acc17586fa8f3b00e40e1834904a61e7405087a0aacb049c6ca4adf8ec22b7aab1c3fb132102be01980ae9a0f059c683549f8ada4aca73cc5b524e6455c2bf8507293a39e4a4f53cda79a24c27bec1251ef953a60688486910f05e444340af842a225c9f180af0f853dbe65c8f6e815f02bc02b507982923b92820c0a101b653a483c9040a7e357dc05e446f8b6a11bc35c8b5719724fc498655618292468aa78c5b5226a179c2f5864729e1557e3f88d2285a30b442f25555826258caaa9c29504964e52aa6d3b52266455aaa1c22d163d1dc636487710e250afe45a88d1057e2302a9cc77124e91856acb861496ef2ddc98e552b8d721cac61d952aaa5b4c942f254db8506536aa95cff5054a144418d9000aa53324c2f251f180f247c421754fdac323ae273ccee5253639e472c54f383f208342c854e3a9c6354c10b8d44a9e31b3438954ed807e44d418289b8a9c7086c10c8e88926f0c6441a8936a9b715fc7b653b58b6a0a04617484396264ed2390c6fb0cb508e63908eea81ff1f6484481250956488429b80810472000c07f42e18afe210a102c1bb037e081417054c7844a32fa3ebc6e70fad531609d8eb8a98704c40978ef0a973093c3de54b78bca17ac30e82490f7952c62aa892717a152ae14a832aa95309643de436d8b920db4a4848438e1a210a592c4b7008a09cc0a395550e3204342bc802901560d445924471896201e48e5906b08e1527e1fd88c0a93b0a04a61549b897a49c2308c5b50c8e1842a42c41314291bae37585710b914ace32392b2a5f700c497d523fa17a011420794c9247d4cae323932aa9031ba47755479827e0d44086545d88ee455aa01d1f7215d4c4600d9310a59716e496546b58e0215441f987950e5a00fc99590e48d6311d4b1841fd8d6a1ac40fe5249895249225e8cbd11f16500c514532b8e024acc2a8857b0aea1004995540f978242da9fdc63f216d4ed60a093b4a487192c0c792b28bd31c042a88e7f1596490c2f4472788ee47bc393878f0f2a0fc435e5283a50648ea9fcc5512a092dd601b864316e94fbe5e484eaa7a7028408f80bc8e5f152c32a83df0e5d3dde36e8f76a7a312dc37d53c7823a516a949d29326894a562969294a7871a8423d4c65830240bc37694a1027231929ddd1ad0c7937266e4828b121d1ae62da86b8a773506c8ce510fa21e30d29dad14f0a8a05d494680cb2c4d4e76252851d26fa4b3a9c9d33b26914e160189568a60b18d498249f18d6627c29bcd059046d4dde2d6825718254dae0ae9552a6c341ac9424b1d963a3e329a9c21720422134496933d1dd64cfe0a791a6a6774164a69532f90a61282994c2b120e94c1e9838ed685db32e417647a18f42107c9b0530781123a2a982c573108e060459b52f18a6a18f2975c98f0c7902160a480848d3f1a7c98e5113838600e4050834926fe0be43ef87f71006074c15c823e85ff0c2c17f50f9a1f2113283ad4df281d2bee889940a8fb716d465c84430bd610bc1c9870909722bec0fd479d823e02840e183490f3a1f6c83a52e582be0d2408c80fca5c346e42958f45108a4d2296fc5350c6a2cd2969c6ed2a56528265cc44319714b2e25d842ea5831bb477749ff87f64a6c4ff42b385662d7a809c53b29a530a607684f0966b2cd461495cc966b1bb459a901286470c8c18e817b1fb94ad63ec8f6b01f94ace2da915e9513092497f8a88a55b14ec438529f9fa6490294dd2151d920f4475c52978f521f3405d528781960442877c6ed0a6a4e3c423902f030243ba93dc2a50c2549ae05d836b03451f5617c87d499f7003c67d525f8a764cd2495c14321f51f5629a847501b224ac3ea80baa0271bb4809466781ca03644b244a7894e199a92ac44325963f4a924c5b31075484e00d921298bf11cc62f52278aba258290fc2f908ea036405d49058072241290ac3cd2ad93dbe22192c91ca73dbc2174c5f8dba2fe21b9c25f05f21ba41b9463d8c7a394c62f9143244d18f6737863d19fe369a8d4c437243d394e31e8da71ca2394c6468e6e9ca7394c31e8da71ca200dc62f9227086e16d4325825500fe4224423882124d646a47394e539ca239ac31e8da718ff00dc21b852d276d317e31e8da71ce2394c47f8d371ce2317c728922718fe019c90a91f71cd5317e31e8da7006e18a462f5239886e4d52913c63d1b4e395c912c24f086e190c90f52158c7a496c6d352078a5a4d528d0c64b234147de01f8225066547d61399560a36b097490f433384ee455c2bf8477248217ac37b8332a353063c8af51a184f61be493b51998a46208267fccff2a71463e36684c29907093c64150738e56155a3c5c78b0a6d1cf68448f6b0e79413e1498aeea02b094c8794dfd90ee37f2808d5b3276931ee2d682532021186e106861a8c7b18f463d887b254e010c7c691f923ea09246fd8e611ca239bc21b81c306924a5ca2e84f498f7395c4fb863d21f6053c72b90731cdd2a9e0508aa722d5040614a81008c7b463c01d8f8d049218f443d91f504f2) (ReplayFast.packedGroup 6 0x1e2e760898f1c251d863b08e87049a3a4a3b0c25304963ae2194c5b5222a10dc012863d01be0ca47438e931d3a190c1e68733852a059c90d4329841e009406f85b5222a55b48fe863d294a155c19485b1a8324d247604329909a24b49cf82d19d722b5410b80a2841f009431e80df2c360b4206fc0252552037c107894304f60ca474c8dd31c4e39a47798037024a14c425593270dba2da2194c63d06521ccc12a85b08e67380c4c78e9a8b6300dca1d807e8653364c4c78dd4841f037c9548025092a083c74c8dd31dca389c7348329006e020c3dd87b310063d04972436f82323f3497b420f804a18f495480df092a16c41b7812902a20ac40b0803f2ada1ccc2628761086e083a3b0c8b10d751cce32584370e66110c9b6929c86df37346c9834900720be40af836f0fce08da06fc0df128601e495480250b621d846e98e691de6095429892bd21c6128c9388ef48ec3250c03c92a90c7a1d84a4d82551baa581c6eb47618c7a09ec4a192a90c9616d488a8c71086e155ca528b4d2c9a18fc6ee4495892a36d412c8e928e675294b268dcd1baa375c09994191096059c422884f107e1fb4396c48913ad037e95480250b62125406f420f8c7a4aa424a864b0b6a083c29d868f0ab600e441095b71b99083e8d68dcd1baa04ac959820f0ada3f3a2d8cdb51d32586c728449584aa568206fd2a9004a037c6da8e991ca210dc01a931281bf00942da956d222a037c2ad84951dca3bec73482f90a7a27aa24ac02501be156cab6864b0c7a14ec51389eb0c7e58e206fd56d2552009406f8dd31dca54bc01a80831806125206fd56d255210dc06f863d0b6204a4393c12b1b9916c631e820f092a3b9c6e692431031125617c8fcf12ea15b4959815a841f1fd43fb90330f7624246eb81672825037e21b872c804b00948d3811300760214415822b01be3a647728e271de60be4050803908ea4fc206fc02500760214415822b01be3a6c7498c9f1c05037e06f8025105600ec04291a70226083c03b85b5088610bc25185c1005a00ec7bd956d253a177c98e8473280242147738f0305f227c2107c0df004a4aa4115882b0076021424a8f7b0b62177c2aa8927042e26ac5078bd127b24c7206fc025255208ac41591a7022601dc32380df0b622bec74d40df8b6a110c2a5872b041e10bc06f81a5205516c6954822b105600ec04284950c86085c4d88ff718651256760846f9d72327c70942eb9eea437214dc64318dd02c605884a083fb095474382651d250096012803f03fa0a6c75f8e991ba6333c6698217092a11ba14dc2eb0b62325c14d8ca88b630bac2e0802d007e12542d88e871d4618fc01a8b0a8b6310dc393803704aa16c2393cb751d911b0601a86b584ca4fda2d8c63f244515ae97c8f08892b4acc323932b0aa21c042bd872708110bae2e0802d188e36d46e082170c860b441758ddd014a3042168cdc11b6a16d46e6825f05f20a1ca7641fd804a00fc2da864b05de51bcab681fd1d32334c77286b505f23bec5e089f083fb192c2da946f2ada00fc0fe82d108861aec2a292c91192234445d86b5178223543b096391d450b4621b82d1192e336c01b825523310b46325803f0d6a2f0416893fb1d450b4601f864b0d6a2f042da946f006e0954168847908ee4f6424a85e50dee136463e84dd10421a1c2b5811d12fe26122b5c171286a46cc0108029216615ac2c38324892b192c01f840123de439418c82a30e6620d430942d1806e4c342bd8575211e208428c84e50bc612520fec64b0b6a51bcab6803f188e36d46e686b505f22f04aba8ddc804b00940fe8ebf1d32374c779803704c201fc3dc8f75042e00fc9988ef5236e389c255812505a211be77d864112950b4622185b50c8e1cac64982d1081d07f601281fd1d363754760829b842e190c4a541fd804a07f414d91b708de3a1c7018643086e0494a5c446f853646dc01b93b91c261e2ca0c429b9b6a37043218217086e02949d041fd804a0a6c0fe429d8d823b0a14dcc7f1d0e3a7497c824f108e42244228f451ed63d2403f41fd804a375c6da8dc101fb085c32192cf014b213449680a384964e0a012c64b05de00947798e99199a33446e98cd3006e070c12a8903236e389c051827b116e2c02051c12500fe1ecc7a087bb100616d4772834915de4dfc12280fd05260a6c14e80a5014616c42d9815d186a07f4237868f11a9240e74c8ef304aa438c77a40258b6a009474d8dd5006e10dc12a922300fe208431f87bb0f66148c78188031e8a3bf46388f8121d23b9c1498e2912065402012c2ef1ede00949b240ff81fe211a012d1b70c9616d401f929d003e42cc9b6827b23421dbc89a802522894db60ac85a311614a762da92c9085e2d5c94e536585de192c2da8f6f259210dc39682ef0b6a31c45808555124e23227b7c4431ede3a6c77e936d1ba93dbe22184310c964d947b74afb9d3a2bec7015365988e325c66d86ab04aa1474149832b08953dbe221842708622c04396d25b0e59327e0508c9e9603192c13d91a10ede511c8a282a104522ca47b7472d9b9a36d44fd8dd68c230a541a4936487bf0a8c39683df1601083e2a584430b6a191c61a872b0c22083c7ca82a4a6cb093409393652a0220a2a95c4430b6a191c2a5952aa25316d42219129085d54b644e81bc9edf0a8c01f952c804b)) (q (ReplayFast.packedGroup 6 0x130408544058e56152c3cb439f8e9e3e645f7874d1755049e0938d9e81af23d4479849311b5028e8a1802581461ae403b80d70d763bd40128d631d3200cc10c934d1cd2494c20240d781463bcc1cf80a31d3200946b18405014600946b180490d720a1466795611cd204b406b91c3131e3bd21cfc0a31de60e7c0518e27004a358c0248ee51d323bcc1298014873f028c0128d631d3208641cf8405a7d63afa1cfc0a30b6a1ae488a8ef51dca3a6412980251ac600cc13e914516d215b434b922b060a04e417c87ef159a3d1409e94091cd10cc6198830b07663ecc1d04331873e0e741988fb281fb0a54024843b258622ac04c40a38d7203f420286b900ee03f435d80a31d3a10cc0128d430bce3a1c10d804925c218f43f08e0302da4bea3f0c14b096e465c75180310a522b1498c45e7a4a6519c31e852b91ce380a051c6b901fa101435c80fd004a14ac2f38d5d1aa2085c32180a3241a20242b6955e8bcf009435c80fd0a5608bc03b86bb0066179c10c87e10c862c7490647e1886e3b0cb238e128bcf1ae403b80fd0d7600cc012852b045e12dc0a282190bce190c9068f8d25ea177c2008b228bcf3b0c9a692c30c7a1afc8cb8849192a3b22295c0770d76494ca33827d16d218f40be87e10a56179c6b38d2502da22d22f3c03304324d344a140fd934603f40128d430d7210dc02485e7102e3a1a2f3ce9b0b8200b413e85e716d23a7436e84a50a3a502c423902f24ba468a36cc6d906a9268e80786b8931f16d403b8443085e12e432591452592473a07ec6b9201e03f23d2c6b31d9103f62e0802d0d7201dc01285b50f4a35946108d5d01fa110c8db85e7085e3494251812716ae4c744c790fd0c7a54ac6b640fd804a1ae46b3915b01fa354245acd251aba094c7d48afe8f4b1ae42e0802d116a179c03b8cb9236e00cc01289a306b24fac3d249a393ae3ae22f3c5b500ee110c2178cb90c9609f496485e6916b22d44d193eb1d81268e57b84371d863dfc02486432aa522d635c827d228a2da434b88b5060a094c17c89b8928748d471548b59dce2bdc77447a59c260d24117821913451cd680593cf06a905e60bc87350a211d7e3af83611ddd179e89485e71faa39fa35cc6b90f4a3a623d8c3c524e91e9635c8dd3004a358c3d887a51d7d1ec635c80251ac608640198dd30f623bcc4a184951dca358c96187a9026a45823d8c64b1ac608642da87b11dca09ec2f3856d118d1ec612a81c31ac60864019813b01063e443dd46f184921bc45e447a584c23fe43dd87b310063d140248f4a8d731ae46da80251a861e943d88fb71d0d1ec66da802f128612547fc9089108e4fdc985863f24863a8a35cc0250f62344435c8d511f5e46aa35cc0250f6234443d28943092a250c6ae80370d7251cc410924328f91ae62da91151a4a2bbc9fb82930c7e1ae46b647b18f6200cc3d2802504324b0c35f884913d637041178643116a26c435d86471bae32546ee49eb8f62086401992c30f521fc43d28943092a53346e649d78c8628d23d8c7a50f6210cc4f589d704921f8414d93ec93d710cc0198943092a46623d8c7a5004a1ec41178219116a1aec7db8ec28f631e944a184950f623fe24ebc2190066488c4eb949f0535275e8bd917e8f6327ac3db47a5804a1ec43d28d4724b634323d2c7b12c5236e43d28b011d5a2c2c3258ead0b6a3acc29489d6961716d421b802f18e23a5412c91988f4b1ec4b148db90f4a2c067db8e8a8f4b1ec4b148db9005e16d488a8e0715f61e9475986b918e20a4c5778e9495f7036c98f4af7a81621244f5c6bf20cd275e31f86b30d1e15545f747b1804a275c3d8919d0f6e1afc9dc92c51ac91ec66ea8d11086e4abc3d892c493af00942da89d715ee35944f58ec095ef009492d89d695ab359c8748d6c93e3012467449eb809208649f6917f0c7e09ac7818c711dcd275e68896291ba925fe13090e292971acc6f2472d8f723dd481987b3107e04c40b3843b0e5a44ea481c0091e8d127606c849c917700dc21b93b690974b7497747f5ab2216c67d387908a7f04ac82f452b8a7e14ac78443f58a620b4606c8362841f0f34a4140df886e3b046618e12814b0c341fa4025804a037c10780a51d323afc734829505a2389c2d88dd3007643049528efb1de60f4c29e93c88b63085c14a824b0b6a045c4a592db0c3a190477a8efb08861cac381952885a3085c14a824b0582374c01b894b0c3a190477d87030b6a44542f28ef50ada059c21d922b1ece026a052c0df004a18f416880a51d0e380c321853b08a6057c14a92d71089029601280df05a216c4052863c8b6318f40598e130f161aec9718ec285a3009431e820f01be0b041688db5282e3a1a1b7c453049e52aa168c2c105a20ca612a824b1b810b4631e82d1014b085c321853b014a4d22168c4370c7a01e429d82d12a0a1aec2ad90c12c9a3702168c53b0b623b04423908927563704160c03f1db5083e06f80250ec2083c74c8ee51d7e39a41e6821703860a541608809100e1fc47b58f451e92532a107c0df0ec2009431e8329041e3a1c7498e030c862bda107c0df0ec20ca4012863d041e01dc3fa86bb0a760dbc321821726922134496933d05a10dbe75c8ec306de384a3fac78b0c86085c3fa8ee7183a38823fac437267a202449687d91ed621349c792e51c51) (q (ReplayFast.packedGroup 6 0x6e410f40a98b6a00948a1844319ae15fc02281790b8244bc08082bd0bc20acc1138bfb056a0e1c05482e90c3507d601291810afe01148ab91430b8244bc080817927aa0b34857870d09c613747f181b903ea1784a7941b987f60ce403481b8859b00948a1915702f217048978101057a17842aa892727b20b344d189c2859b17848c0857f070e2f440fa42278afe01147f181f503f60ce4113831f095e476215ed1432a9a4ed433d86c919da163430942b58bc20b347c988691f7e186a054c03d0e121be41c383db1f0e02a210fc02703f105e60128089004a05e48db91572802450c2f385c1225e040410f870d0d7613747d489a3119a0ad42f088b6856b24a47188eef069222d210fc5b5004a450c0bc844319ae455ca0085e70b8244bc080832b0bc20ad419e8341043e22da15ac0252302170489781010bce05e48a18045088646dc19585e10566261c034861d0b6a335c1be89f3057a3ef415a437dac8206da1a0c045067a009c7f781fb0e6213c219ec04508861f6ca78432ba28616d4aa6867b0d92163c30b42b58b6a110c21784b9259646dc2f087090fb61a1ca6486051b2e25c44bc82b512e50af64d18dfc8567110c2da81f503ee1a6c66b8027038e4b2c72942338cda19ec389422786220c841194179804a02242e0912f020205e41a085e7004a16d48a19157044e1bdc38684d909ba268c19585690d5248fc300860f125210ba113c02502f246048ab93d92961087e764824f1bb905e62f385c1225e040401285b5043e17840fa9157100a0834113817918524692113c6f70e1a39ec91f4179804a17048978101043e178440280270bce01140fa8fbb02f2089ca7889a311ae181c2aa89272b05089e0bc80250b8244bc080821f0bc22014013915708e6179c0fa8fbb0d3616d41c9837d053a1554493847b08d2043c2fe842f0c16089c5688b4f167e260a113c2bd05662c6210fc1790bce17048978101004a16d49da8c2f0492577419595dd22ae500434c8045043e138c26e876729e6517c1859275073e2bcc09a8528843f1c4c2aa89270d920e7a0bcc0250c96491a091ca15142e165c5094101804a16d40808443043e048c323872b19f2324c28086168247087c1e38101088600942da8987236e4bf42f394070bca17ac30e824905020fec19e915708fe084c1138c591f260fdc18d8123200205e428c823b131227a47f983c48a03192c13b85ec867b33b434a8775067a19b4a6b8c50843f040422185b5043e191c3959528843f087c32580250b6a179ca0389870202110c23f875b00d246dc2f5828119ae3e2c2cf80250b6a17ac14091b7280e1d7cb208123037a28f444d8500815302a4343459f8b3e1aec73c88c1253618f22cfcd030246055c43b8757184d11fe01285e70b6a17ac14091572802261c080803d08fe007c013913703f1048e77d8ddd0246281a23fc5b50bd60a048db9157007a501c22186bb085e12e423f859f278647322cfcc2b0b4616660ac859888ff4f0c988421f8b6a167a054c227043e52b4b2090a31e8611fc05480d28d7318f4734459f8bce1792080c1010bce22622b5cfa10d710ece50889a70b3e2852080c025011200944eb8281049227ac4c3803d014616d41958a3522ae15fc5e08a0b0b6a0094140856b0bca0fec12488c9047606b42698923076604044c488b10bf90ece1fd894329120ecc62c456b9d7e52d44c2432b9df637747648295065615aa51ac9eb0b6a00942bf85e5130e00f48ab8479178228f435486070c02532444d8b6294172bcc2948135140e149477a4a07886e52da080c1351bae04046c949859d7e370475c8135296d23264648985233d27ae012808913d527ce75f80df1cad27ae01289d70502179c05185b522ae1794a008555124e235c285919f130a309a4c7d311131d248e7728dcd2956248a4f4cdc1298a3b024f3c16d1b25275e2f38aea937304746ea81211b250a7675f8dc1053a3b0230dc5b503f63fb430d49a393463ae41278dcc9347093412c8dc08c2733cc30948d79bba324446b498f8212168a294cdd70a52374a46bcefb1e0637747848eef0536235a4c3c4130eb5235e09d84330f791b8e50c88d727021b8a4c2c6850bf9235e5e38bc50e862f0a45ec48110790fdea739453004a4bf41fb875f8d76514c2a294e711923e8445e88c111ae1d7c32390e687cb33e430b4345969229ea17ec22705fa0f94070834490273eec7c581f48a17142c46b45699026553c2b48765147d1d9e4c2876715e21d9456e47678ece2b7a4c2cae715ca1d8c56d47578eae261a4c1cae3023a367a3aac987130a1d544c1496f946e28ec3a18a388f231e6483987908ea3006ca5147498e9225bc3b18751147d25be51b874d1475250e085810d19fa4c42492cf3d2b0122662da88988fdf1fbc5ce8b8906ca2eda491cee526323ae23add1810049117622e875b17ea1d8c5d7475b8eba1d6c3aa8bac91eb0adc4b741b9837258ec0df48f38d723bbcaa78a4091b72334468859d11a922d6491859d1249205e40b8b271741205e40b836b06ca2e6a40bcb8106c22e1a3a4ca05140e1d24505461798760a9430b47ef97062e5c1af8ba28d7327a44f9836106d6279a1e2c6b91dc9049e1e283c10c2d048e7778123024e37aa091c13b0246390a3f0c6991f691ae6aa495651bbd179e2bf80248983) (ReplayFast.packedGroup 6 0x4ce4099885710c23d1441f96230fda46e40b1809b09fa16ac0cf804d25160ebc1e5446f924e03443ad8ebf08de25c46a884330a46112c963909c92e320ac760446f81a2249c75f96291d7e354411594df08dd24be2919332924f03446e0875b125e249c21993ba900b4be442390890b5a2014853492781a23b2449384870539250e09b904692773234743429d9d8211d414e45c78b8e51fa497c0d11d7d24a621186fa924f034475c8ebf04b618d482649238f7240cc49a48db8c3e4d3a46bceb91d8227a4376939c919b22042fc48c985162cc41ce488581b247fa441c0d9129d075631b81d490270c5c18a8be883330664437800b24051d7e14c870880cb01940de43a58876204a068c75b01a21d7c4418885074a148c460c8b71d3e20ac31e864326a522de415863d274a4e4c77543a5874a18f429194151bb10e961d28433116b37645ba8e9e874b376478683a525f23bac423826521892266321913e910b22143ad80d10ebe226244dceff193e38b244cceff094a190c9678847205e43ec0899046910b1d6c068875f08663bfc6ec851d0c864d52441c75f01a20bcc6b4486981b6036469e4813805e27c2405c001001640fc74941d584ce075233bc6690ced201600392b08faf585c98e47759bba15446ea475f8eb6034429196488ccf11d496944ed8cce342a243c551029a0fac33784ed25d103460688ef682ff086c8a48bf681a318dc2438d6301a205fc24387d70436104c3af46f98d921a521ebc4a50b5a32240069540874b4b9c1f581e58aa2548437c417f81a2121c402817f03ca0e943568d77184a308c37c43a59892379462586f882ff1d6c0688487100a05fc0f2cee504ce41320bfc2510eea086c1ae81cb030e27244d881e5210e27bc5178571074a01240bf43a5998e24bc19383a507ad1ac610d86b08eeb1dd468948058c6e121c11794e313610ace2b982b28f930be475244878c6e121a340c13b0d01121e068848721f608ac41581491f1a3b9404882490dab3bcc2108e268d2300fc54e94f503151a069ab88848cdf15443828f5a89e319bcaf544878eb608246e9417382e60d3c278417f9912377a068c63701a21d6c02190fb090e47e40a78ee502fe28141e686b882ff3cf40bf8d071329121e2ab8487144d123606e8836890f149c28d8e7481a318dca42875b0f9203446e9826908e61ae429390c3006a04a406c87b30f6e1ee47a0907b20661b5405c905f29a6389c04f815d2bd9034601f86371ba609a420788d1143a0344510848d091625943488a3681a3120433786810b06031c243830f01a21af40f18b55093229fa3e4c75b100a374c779847304d21f2435c48058eb6155c779851b0c6e11d45ef4193906a064c84a47fd89be43ea3f0c7e70fd21f3435f91d68fb704ac52447d78492099c83c808a8eeb09a43ba47c9894a55523dfc28b12a51dd68718d6e8ecf05f46838992832b2d640ca44fb8f9213ea3b2d03b17e1082621d8bf080e30cd410480708eb71d6c761475f94063e3a3adcf0513ee3bd23abc43717e11d3e9d3880d29a51d3667d95ae8e97155c49d8a268bf318942d48299087a2c3464285950bf11c261548b6e8df31c1485e804507d61bec9748551096a12cc847879921d6071c9df8f9b03f11b6610d82950d630b0c8a3880a8d5b41bc867442d84c615cc9c3886f1ef210b2355c43d17e119b631b866c8d2b1c5c7cf90ba8cdb0f3413389af10f21f3c832464b84c616b414a91188c8f09a475e462dac962fc230dc573042e18dc01b96448c2f0ac40b08277217a15fca2e91928c274cb4a36460b9d42376c5ae8ec68c0f3a8417c8eec8c0b376c5ba8ea08c0315ec2f2445d8e822fcca688fe7251e11721b3c3671d2e37422fec129025a37a22f3c11d1bd204846ce45d7852a2d822cfd469095a38ca2cbc42d1b69125e2d784970859163e14c85698552277a2b2c26b2aee30b2294c6270b5e0a7c8c48497910617ea1fbc30d06160abc171429b85360fda1a2c49706891406222842e873f1d3c1cf85010eca1d4c6034501873e1d3c5dc874b176913c609f810c85772e9c5e9874d17a9028e15d84f11696028a278ca05056e277a25cc429096a12cc2bb85e4895f13940d984ea88ff09dc74143f78c4e190476843db88e6455a1e1c6d90ffa3e821d9d40122ad0eb621195728733099c3eb43938a621ac21c3d61d23ed0df6259917686cf0d74708434185a63b4a19ec4b119650caea61862c863f2abc40942e98d521f82166c6ad0f7d0afe58a8024837306e45b942bd8252399a15cc64f2a0d0ad6277839885670944a4742a586ce0eb2113c4290bad087e18c856484070144101420d887a2cb20fac4250785077612b8b92837320acafc40a9864202a20c2c1b100e5040615f8ec881530c7415286aa81470ae44ea4065819a0612012c0250b8244bc08080a90c8e179c0518987037216d437e870122ae4604617806511b62d1c0ee41b981461704897810101521bf439f40a38146009405486470bce170489781010e061c040dc9157007a1644a7994f528be0c342c640a3804a179c0dc803d0b8244bc08080a90eda191c05186fd277e1af40fc830d0616083493d41b98152191c2f38413076505e65fc863c815300940448025230215fc0229157228605e42e0912f020207d405490af0e1a138c26e86bb1fc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1874012809104ce374c11586d48c0f01f430e80250c8a00d430346458c8a01f2331c5731a4519160128ef7004a18740488bf08c271b9c3748ed68bab17542174577804a1c042a8805b0502514c9a886fb25e6454425a84b328ca1e4c35385768c0f10dc6058612816f0be409a80b68bf31bb44f694a0889309a4224807e8bd327dc6ec459da06e3bac1348dcc8b1314544d745218cca00943314449919a1eea219c29f16f502fe6ed80bf1e010a6e132908080fb10cc01f807d0e822f04012829b216d10ce2198ec5007e01f43a084490c8a503a224c07d0c8200fc03e874108921acc0358a36889310cc754807d0e82085c35995a4886700fc03e8741178218cc85b406b957a3eec7c58aaf00d5064660c879b083e4df422440858d6615cc5fe407d810a01f441590fb0456044c0c88ec9086600941548643186510ce21b8f031c623c3429684750b110646219854b00fa537c115882b010a14842f480251d823ae40c886290b3917a603e852110563b042908ec5010a18d421980850a960642290c433010a01f4a6f8521004a022415486432ada277c4f782990c0d14862a5882b0c86289c29689f71dfd0fc61f58eb880fb17e4012807d1d9237742378f0e80fb01f46e08085086617e401285c1005a01f4763926d108e422492d8ec128a617a475c824920fd0f8631494a880fb10cc04285f9004a1704016803f0a96190c03e8c470a4214b46ea9453096248b4380919724823734a2083570bca0f841f881af080250ca290c75f1bb501f604285f9004a190c21985c1005a14849a28847211200d494890c300fa0924132811d0bd212b47734521886e496c2908f008bf317e476285f9010a33fc6e046b58d6a477476346b5886e00d4874811d131601f22fcc0850bf248946ec46138d6a3baa2fcc9f7010916262558a7085db11d429680be800704948048003120506462968a2682770a640c840859d7e04ec176808900760214772824d0456009441585888b573bcc27e8e2685db3bec09d882b08663bcc7c6824929be3b94115854b105601dc2d58e3701420d249ae937f1e3e1f7c221872b05da200c1f285a7203116aea6f8ee521f6044c115882b00761bb42d5931d0ada389c2558475099e217c28a863729c116ae77286ed0226152c239867701da3e7c2d584ab01424c5426745ab9dca31a431b829506ae2df41f083f1035e3fb487f413b9d7e04ec6e943578f2a1e641ab93bf0fdd04ee09d846f004a3be209dc13b1d7d167e21e85a904ba00d4a8a458fa246103a256c3eb0a9610e209dcdd31df6163c09d846f1e3d04ee219858f027510e60ba813f037504ee09d84ad1dca167c08e84388b3f152ca1584bd02ea032c77989290a1d12b609a843984d202043dd8881087104ee09d81370a9609a404083eb095a3be221cc5f91df104ee772813b04d210e4040458f9dee163c219859f07d6439c3828ef28b3f16ac77282690b3e02022d5d0e90239167e3d98f410f76200c8748ef31c4e4dac41c458f88663bdc87482690b1e0fac87386dd1c4e12ac092808120ae1ee22c7c269098a43a477283c51c4e02043dd88030daa0a5480e443988723be2256c7bb1102145495b86dd0f2a1c6c55a44398f7614549378ef68867163c0cf8433234e0524089882b011208ac01285c10ff610e475c859f260e3b5476c8e17095a56aa2cfceb91d8627ec743459d993e387221cc19f004a1fec2c78433234e052441580892ada10e478086311dce23f474d4439807602248d381492ada3dec12481130456167421c8e93207a388221cc6310b3e10e420d891f05f2380a2ced1a70292044c115859d1dd2129428e8898887316bc14b8bb122023a74701800f0871167e25584a51c55167664f8e2e8b1f067c21991a70292044c415808904560094772858f1da23b347448e151cbe167c9b1458f833e009421991a702923b9401d8f7b049220ac044822b0b1355b42c4960d1d31162678a8e391d56444c47e44fd81424d72219c4331b8210cc0cf802509fa376c318858e89fb374c219c19f0b8213f401684330b3a3b242a88701090e17a456585888b3b00943fd8c830a43190c2e0802d1e1e00d459c85e8886713f40cf802508663b0c7608ec7094a405c83089428867009421987fb1dfa190c9034433804a10cc2918643089e211c39e93311e0113f60cf84fd0a423b246538cb1006a154438084870bd2184ca208ee5049211cc9208e15023a457c050857f1d120be48b94521833e13f42908f1d19de33c42a88701090e184ca208ee508e6490408e8e3522be02842b6857f0f423a9a161d3950586002c88f88088a4313f40cf85210b8244bc77d82990aa21c042f494410492047496d8e268b13184c9208c7922bd14860128f2319ee33d42a88701090e184ca208ee508e6490408e8e3922be02842b6857f0f423aaa27ecef526623bca20ec55f083a162225cc7010972465a237c299087a16bc127873d11521f04aad43cb82da38520cfc19f01a23b121d7c59d0725067e493846f01a21d6c0cf8ebf075e059c29184332872213c3f683cb0a7e3ae21e5d3a526663a1a1d7c5230866010c22590fb23f221140898fcd1bf5067e237819f0c6a1d2a0cfc46f124e03443ad8caf195639647658521033e3b942ab892b0ecd067e21d8521094a4ce40cf88570b52588a0cfc167094a) (ReplayFast.packedGroup 6 0x1d7eab786bc8d033d44a2445c784f61c340a693ee8747111c2e383a321963c2c85786811d410e8e02484471bb6376485796251b6a0e8c3e145c7a17e171a3abc0db12b91a0612a8b6a8667012421b942085b305d4a4440eb8a8a011413b91570afe0ccc30b924122620b6410e8223037603ac0df45c7935a376a2cbc5231e651476927851c86a350bc1a8847908ee0c0c18891ef2b9114ce8a893d70e060e720c7c5190e0219540c7915f15964904aed44079a0e101a28ec11d21a9120e050811f05f24dba0bcc5231e49000e00196291aa103fe47b8483097e042a04bc29302ba443a001d6290006025c07f8d2502f23574a6f92ea82f310dc2238025024235a207fc437088e00946b4962f125618f46ae81330dda11d40bc4097800635ac8ad887b1f1a35a46a18249053e1a02001c7570a3a34442968d25095610dc22380251ad214cc6b380ff0c7235b404b825d0b5a40d4001883302be001c00685970c7903fe07f8d248a6710dc0b695710b8e201228ec7570ebe14cc978851d15a91d7e2238757004a35a4688875f199218f23afc447004a35a491c86391ada43a43add3311acd1d5e68894752529162684487d92966495a07fd3c7089e001c07f40f59a5a12ac07a441b8b12217a07acd191dd634b408e85af04b20d2420d80f48e9715cc63d47258dba193c3c846d7a2ae317c23f45c78006215c2e344219dd236042108d2a8dab002404c46c1a02a3ba21a6c5af06991ad67a2829f0efe4782353c0e501b22532331c57b0cc50f0e1aa86d707851a068e9905b0c4616a422395e50b95199620986648ccf3a7c77583eb1c5919966358f8e89cf36d47c6962f29be09242738e028cc746548f84647ab724a42322cfeb0ffd186e2bb8e2e8c0f376c8ad8f0a8c0b1b3462e86039f4a4c722cbc5ad04ba429c45487b305263d148e385968bd351e405590eb0b5709cc25e81730e4a50aa2cbc64f221d0bb631a82ec8aef108477644e788423a4a256c12d200e57321f5c4ab0b5e512412988030836207a19bc4352a450ca613690ee8243096c21040fb824203ea14ed41b1859070601b94f926d1064631a8190834b0a4c892413b8c4a49bc14c88790f9e1f72092c14d0962224c2a284431fa61c2a048c7571dfd01f604894df00fa18742908125034a04ec382855128822c4c0e080250aee3704acd8dd71b2636d4302829902da085c194921c82770694092807d0a420244a6f861d027612b4132cdd51b2610dc87c413b834a0244a6f8dc10122537c0d2812503820094acd807d0a42016c30e8ddb1bae3754a0590f9108e364c7b5813b0b2d07060d2809129be370404894df034a17a409241a5824a024403e85210c3a069432f81c104ca514c9fc8035023a1fec761852328b5099603e81c1024a18741768ec0834b01f429081c1004a04940d286b51d89069603e80910a42069413281c129be0a72132c3eb00b60534382892925d21bec5898429096a11dc2a8944119ae0cda0e0d2250249069604894df00fa148401281c1034a049449d8ec483830fac13241a5824a0094a60807d0c3a0bb40798e9a824b0244a6f8dd31d7e069403e8521012200940928b1309cd04962d58025012201f429083eb007e1874301854b21d21cac1278ef71de6389c3238125052a1b7404093670f261eec10993bf0a2a200c0e08f568c0700942734265829a1c142a8944104c916ae0128ef70c363a62273c7651ded113610b857300724464a0695a8866f43ac91f81bb182e2274a27426591920a2c3c98337074104ee9e8813f07d61c0c8ab857f050219dc5fd9465074205cc0b894f681230994415813b012201f430e85210cbe154438094411d7e37042268e1284cb04ec048807d0c3a197c75f843704ca43ec11580891f1a044c12485df1d823b1c29693a10fae211c2558f6b21e63802132c0911d7e10dc03e861d1b8227a44d187bc827704ec4158025012201f47628ebf086e18748da8dc0827700940488eb900fa187409d90fb0456044c75f843704ca3b5c87c8e1a84cb3e3475f8ec10492199209dc09100fa14840128eb90c3a3b1409d90e904ca10dc2738dc51b1e4e843768af50a5a12ac9be44e784ba3ae476089e90cc909960488ebe82770244762807d0c3a04ec03e80910c3a099209dceb91d963b3c7668dc30a36097409d426591ae3b0a09dcaad083e1a02048c07d0c3a1484048865f09ce04ec41587010aa251041328dcd1c4211369fa945884cb10dc3608ddb2256113209dc4e700fa024432f861d086e04ec77390f905da38841158dcc8277187409d822b01123e34ab685df0bc20aa414a931d13a2278c076836506b2274a09dc5ab04ca04ec1768f008b57376c895934489cf01f4048865f0a423b94273882b0e021544a208dd304ca00d408e8e2701061eec4018e091df1139e7728091034a374c11585ab1df106962378ef8812301f4290861d004a024430384e70c8a20ac2ce8c471b9a37640d284f51bae211c3ec87f10cc636d430193091b251916273860700fa187401280910c8a08ac4fb8eff21f238b2332c6ed0a5a0642322cdd51b9a3764a0c852d108e40bc0c0866689cf181c322882b1ba506962a884b110722d1428384e7034a1df414683448c0742f42a8805b00f212dc931944108ee1bcc82590eb085e180c91f4645804a3bdc772860700fa)) (q (ReplayFast.packedGroup 6 0x51ac04882651d820a742378dd4853b18f41328ec100060b04714815f06a64812132c63d00064aa48d68dd481bf0d346ea409180963bfc06f8ec104ca02446ea42658c7a099474d85671c52057c8b3920484cb33540e58263074e5704a8b40df9dfe578405fd1dd1ba9012e06f804b017e0994223800300fa000c8c685c11dda181c14e8ea084cb18f421b8eed04ca3b1c321938f109e1fb431c42658c7a000c9548ddb026610dc97888bb04b23a84a0e861d0dad02fe06f80bf0096111c001807d0b82496c30340bf8096037c978863d086e09941768ec70c8602fc1ed860a85db18f41328ddb25e20bb445d8ea085db18f41328ddb026210dc97886d70c3a4dea132c00325520b047638e2f0c863072025c2ed01be012c80b8003088e01f48c6915b108e3dac24a9615048f0ec46e6404b8c520bb406f804b2526111c001807d04f6456c01f8db5044a15fca6382651022460ca1682ae80970bb41ae8187086a14b422788451e8a213444088471ed610d42d781c3053e1ad465b85fb0132091c363800d009648841d544a783961d8487943b1a02a36d2176c63d1f46211c42287cd1e8a0a7c425416f876238b206fc0df0c7a000c0b78f0b086e0bb46ed822b1f1a537c2bb8e2e82df037c31e8003088e01f421a816f0c8e376411594df10f6199a1d8c3eb1d3d05be21a80df0c7a000c223807d02de01ec7c6887b09ce0924b05416f8a5a037c31e8003088e01f401f934b108e21344228881094e09242c2833702de096c29a416f800608947a286230b5210d422394c7288e0a4c32d90a125de4b543a0800d00964aec1d892b102de12a44514585a69621147a288472112188c22384ab297e4aec00388d3119645ac29b865b0a96375a253d34b108e060400188712a321bb419b84a70a6b47746e644a7844a09ccaf387de866f3dac21a880923ba36d206fc4a70a6a037c76396491e15037e253853501be3b149d98847108a1f347a292dd1ed1037e25383370c4614d49a58847030240bc59a85851062159c06f4831ac923ae22c2c5352696211c7b58623103e43cc12485850115207eb248e868b0b1d840a180dfac92037a19bd1dd0c460cda253c4a71e1610dc6648ddb1f1a092413c8eed0c6a43ba253c629094d00169d580051151129e25384350a6a113c4238f6b1f1a09e4124887b0b0a3a7c375d0151dd5161621a8535089e211c0c0902f166a21c42b98e92894f10d429a9355066f307421a8535089e21147a2884d1102211c7b58181188a31046ec85a9066e0a7c65b86eb29ca4bbc0b285850016003495d82472492129a404c29f069a529c6ec4005800a452a402c52d0a7636aa0ccc29503323d5a179c43524bd000e00189f705e515de12485768ff70854362472381da11ec2df8469085d18e68098eec85e70bcc6b48723011218e2391c2f31a86000c1798217088e00943918d6a8c73111c01282f30c711fd621a8c83188d1fbe10b87228b271e242c947238386092c39147df933a16544e347d780ee4d82179c2f30005164e4ed89e10b26277227bc6311fd24eca24bc2971762125c27b91c88f9f1c046fb47bd829a09ec386947b1f720cd454645338a661c0c32a87f526451e6e012827b18991df61a4815f256a1f04919800b0012569c12246f1855e0c6c0748f9487e30fc487346df9d261e6c701414b8296224c94280770886141c41246cfaaba43c2242c21d102106267ca82ae8007000c0c48d5087a315b42d08b7686671bc495184ea8313000c223818921963b1a0c4c02506663b1204bc14d2861000e04b80031aca1b3c0c48447241a15b401280431fb635746b4887b090a350a0c4c447241a2d4431e80431fb635740c490af0af60c146a182f90826039406c8a8a831318f46b58d691aba14ec9a580e5109e04ac06c87ed2826068c0b3815f078e0f446b38d251ada05142a181888d9f025c3678447004a35a46888635006a32346a1877d2bbd1b3e04b86399ad651d422386391ad242bc688834d1a8518e631c8d6a8d0305042a28175251a1b3c4494639a3ba34422b8c6812b7d0db62d486230a764d2c4388847109e06043f6836c82d710dc0af816a8adf09b4b054485a6ee1fe47e7423782be08da163c11d15f1090e138907e82d74de427a40f981420a7c31185a9086e096c1a48451023e5404121886f10023dac9c395191f6221f42b785710dbe121407c85fb106205ac9a040978006025c1638447004a18e477f8b510c7a47944738e2c8ecf1d9c3ce46398c7248bc43d8e9a8f4339544738e0a8f3704640af923319ca1f023c8c0e52c1d1a7e18284790d3d0b1e04b8003058e18e65a888fe858f012478089ad1f1a0b1c31c477f86d65462241c21909050b1e13a82c68c73456c79542c79f1a456c12482c71d5d165e1368c128747047485640978c72025c9a3863c812f000c1d186390b2e025a3bec56d0b5a097479d4597888e00bc0128437217e036c98f924d0a4614e40ae8f0510723c320f2c3e70c9e07920bcc43727ee208431f8596812f111c01293fd012e05e457d4097888e00945bc861d0c7e3cb487480970f8242244e590d4812f10dc639809721a118e61d18003088e00943be8dd90c7201246eb8523213a4c2a31cc4370062036c4df924d0c720574a4a477d809210dc22380252842379a3b3c349117d1d9610c826b22fd) (ReplayFast.packedGroup 6 0x110ca7385450d020f0c6c9834904a62f0406f818f1bb9094e32789f88483193c8fa418f8d662e7a097c551025d008e001803f00463f6c6da818f0c7a14ec21b8447001600949998dd8831f000c01f8fdb086e111c00580251bb20bbc0b5892f1bad05ae0a683e7088612c4a7380970a8a224c23c84771f723f4c061870b272203847a18aa1004e55742c38f828047000c223800b004a008c31e8241234e3e348fe8113049205ac0c78eeb1c5a08dc0af8349256a1f9a0b5ce9f02d6380a120c447001600946ec8db5031f14ec025c4372665008e001800b005a000c4158447004a37646da8dcd04da15cc31a82f90096375c29192d10046211c0c78ddc8097000c4158db51b9a0be422380251bb209b402580df051e193c59e418f830254c2025c545051e0be41298b3a8047193c2a88b8e8017111c001802300fa002c025863d282e3b1a025c18f0006002c025933f1bb5063e0018447004601f4005863d1d8e190c31c90592041008e00580030096008c954818f05b2000c22382ef07ce03cc1c38225063a0c843cd418f8006008c954800b0096063c31e8eed19ce376c1c394391d42328c423418f8006008c177800b009646341208eed1d4200d421b826b104214e40c78f0e8483000c0258023231a55b4954844705de002c01f8c571ba236fc17c82410aea15ec84782ed05e60c0c6fb8bc10c7e1acc5c88b95124215142e9850086071c042a884e485e7146429c87cf09c90bb6001844705de008c120857b2552002c62b804b0aea423c01f92410802439448e830b085e1af4222872f17161acc6fb42418006008c954800b0096315c22382ef007e4c3492082411bee2f0429c86b3172224842a284d30a01090632a915e8047000c01f804b04823f6c005802305b318f4b0d8dda8047000c01f804b04823f6c01182d88483000c005804b05da09048d391fd1f1a18f47858eed0b5a044c7178249086e1df216cc00b05b10bb6001804b105609060058f0b1bb63bb431a824085b33c2c6ed8c8d1d410a5e421914f02ea0b641df80cb0a2103ce13d870d07ce05341d080f3062219a418140f384f61c341f392f3029a0e841a885c708f203ca11cd44106ad0246050811f193500b68c8830508f24c32005c00b012218a4025802d052e0224223800300fa18f421a853b08a6211c42790890fda08e48d6829da9a6373214bc04b001602440168447000601f431e853b0c521d8422988471ed6129c7b08e86805b17040168003007e4a9414b90bd0afe51743ac87f519510a5e001803f254a111c001807d0c7a10d48d681eb9b6a1fbc6e040918006002c9548435009602441c390bd044a0c4418e8321188e474415791ad0602531c31e40df8a723772048c00b0096024431480de81230244223870d04f60a5c31e814d07ce51ec1988fb303d60c343cd4297886a18a429d80032552114c424884f10a61fb48d68297046e50bc6c9429788e6000c95485c1005a311c92080d918e255f46ee40918c52024406f4265892a36d46e6824700720be414f80bf03864dd43ff859506d1037e00192a9134212548448f6b2186091a048c003261a4aa42e0802d0e1a09eca3885eb0c3a49046238ceb192d002e001804b088e002c03e863d01be0244762853b282222dc423873d1bb1024602580df04ca4e940018447001601f431e80910ada0bcc223800300fa18f41b68eb88123012c06f8265274a000c223800b00fa18f4314930d08e64d14423884f03021f343f68091088e000c03e863d1d7214ec06c812b2922096c3bf80ba84cb002c223800300fa18f43149345108e42240488239888e000c03e863d1212370206fc00b0096102c06f40f995123a1c1338e9281bf002c21a80df116a3b1206fc447000601f431e945501be15cc6da40df888e000c03e863d2aa236d46e082632559002e21a80030096002c31e882b01be37643149345108e42247b580f91d3e008c11c40f99056202206fc00b0c7a012c06f802301f2000c41586230a6a090613891a881f3002c31e804b01be008c001882b1b9a08946238c451882188c17784c5053e096c2288ddd0eea04bc6c9811f2a0252f407c412f828212dca209263198a46cc3798477227a43ac9884023800608940258447029a0f9ca6395090cb615446628b1327a2008a079c3e7029a51ec44983352afe0c0a06fc0031056037c9ff400b886a012c005862901e646b443d8dd881e7000c29d8453108e3dac21a803f1d3e46b46ec8fdb0dd5002e02580f310f6012ca2a8623268a211c422884f1ed63d143f682371b26311c00182250b520bbc14f8cb725de05740058b252b960902079c00301e647f47c682490c464d14af1884f0fda15cc11b8e0281e750e406fc337108d02fe05f9014812314ec9d9884d110218c421a8297290e094499a859509ed012e02580911e0102fea068fce812302440258003088e037c03e80bf1dce477477f918d1d3618a407940bf8096024406f8003088e01f477380bf1ba9037e048804b28d618f477380df1baa04bc1f040f384d603ca06fc04b012218f477380df1d8244aca0840df800602fe9548eff10f615bc74d40918122000c223807d07ce537c025946b007e3c046ea80bf1dfe09ec93688472112037c74d82250afe20448c1879b285a516471440dfa9be037a05fd4df017d02460258f010096))) (q (q (ReplayFast.packedGroup 6 0xcc60018c4a83730dbc735836f03720cc419a844b9aca10d69ed8ec0866b21eca6f962f1aca3a6c77383351c510cc61ab8d1483730cc421a836f234e044c11592990372011c7148aa71df9111e83b84110abe284a21acdd506df0cc41b78434888b1cdc4794435886a369c2228d3727b6395a222c04310f63f6c8fc8dfb1a6e398419a8e50886f036c24144359b4e10168d383e396e6137c1d34357809210f41ab436f96a20dba1d8c65309710dbe1b783b107b50f863f78d0c87b737049ed8d1087630cc41d5c54f074f2dcc93c841127b2283c5068491091e25749d88a1686df0dbc1b4c43d06d234421b7c331007e1044a8d8bc1142e1acc6ee433180060dbc1d38d6f009201d43d38f451ed20cc21d3c00306de39d403e82b106610dbe35c8b5106a50db60018d530fde35121b4c04906af432403a43538006374a1a6c62721710cde32c90528663000c7658ddf066239d219ac0db0092120a198c00310f6456ca6f8ea51e263b94194c573017d0c86155850c860f1acc17642fda34e2dcc20884df1b490bbe208869085db08642b9805d0f46169216ccf9722a90ae60018ef282ef150421f84b1273614340bb90012052025c65091da8547195491d429d95a63f2c56b426b85323b22102c3f324765484102424b8496125a11fc133243d08de75c86131d91024e25b8092843f03643a641d588ea573a0bcc2a3043e0ae20b5c56d0b5503e63ee9217100d024e0a284e8812309cc112830d06160f8c626404b86364f12011c5452489002e939906b0b4e024c98640038096111c005802500463b1432184470006008c03e863d0a76012c0058025012237641b78ec48123012c011844700160094001807d0c7a3b140488eff01f205ac74f85670c863074716416b8096111c011800b004a3b1432180f906ba012c2238003004601f431e800b004a024477f8ce119ba3b1421b938f183a211c42688451c5a3dac4968f450286022c12482950386225c16293a9223208fc1e483070b66208a07cc04b088e000c011807d0c7a002c01280911dfe14ec7628eeb26765062048c4470006008c03e863d0a76012c005802511823b12033c6d51b41012e033961b0095019e02580230a76019c07c80910ace4e94b24878a81f3012c29d964900463a1c982943900950246025853b004659246e04067886e03e404884f50046019c42787ed009605e4025853b0046213c3f681d480cf213c3f68847030240bc025853b086e008c4188067218e05aa033c04b00ce012c29d802303ab534c4184067801601dc2238003004601f40338ca91d8241ac85e939106fa08dc70940f98122012c29d80f9009610dc01193e7108e40bc0c0816b218e20c20b5c02325be3ae207cc04b0a7610dc011844b108e21340c087f1125a03e47608e9b03aa3b9a07cc04b086e14ec225800300ee008c01f80f902d6213c3f688451e8a211c3f8817929a63ba440591b882f33ae476181670a7d05ae21b844b108e0604011800b24e6169c40f859710610246025853b086e008c6e092b9109e1fb414e404b888e000c011807d0c79008e011925b004610dc9dd8003012208940058447004a012c01182ef086e338c77f818f1dd604d401a88190a4614e47828f0d0d0243c48278e2c81230b6401180030016012c22382ef004a3a7c77f8037012205ac176956702f10246001800b088e009402580231d3e00dc21b8eeb04d630b401688210f6e04d417c907b12ea02440a08e2c8483193c1f38397080a090437f8ab285db193c24342dd82be540a16cc63d086e46b401142539dd204a449a404b8c6a48c4011c4470016009402595e100463762120c0df07ce0e5c2a585f6804710dc129804b2bc2008c12088050016111c31e93e7108e2124427902f10a61fb4096847501b20e4c0d191fb17f21abc1e387251bb90a8623a849c8483000c02595e10046111c177800b004a00fc16c822504e6531c120831f05460a8417e950b0cd219cc627867718b61c3c23a86e50d662f9a16cc253086e0b72129c04b2bc2008c6ea404b809621ec129404b85b2008c1768003234e044c223800b004a18f40258eeb1dfe1f5474f4191a022567490f404b86424bc40c8804b1d25064637680031f1a09248d3811303210c8631e84372b8a3a6a176c447001600946ec802305b20bb2179c47505f2036425642ed8c7a37546e68db5086e18d419442d98006094c1158023088e002c01282d911363baa16cc253004610dc43d863505b20b764e284e685b33b9c74d95c11f9e1fe459b42538046111c00580251baa37647e08dcc83cb089432790e907e6152c878925507be0a847a1954a81bf193c1f9872b0a964a0a011c003004621ec11290bd0016111c1778025188e37642d6863501be09cc0c7863d0a7650e406c8847108a212442781811e8a214c3f682371b262c940ae92d503420a4c1e382dd0c9e3774359957d093e11cc23e926708e2156a0c7c225007e531c0f282a305422f0417e950a81bf008c43d80df0c7a000c223800b004a37346ec853b0b5a096c31a9439108e213c0c087cd0fda172c2e6856d261a11cc09580d924d5037e0018023044a002c262844705de00944158dcd188e37642d6825b0c6a037c6eb92d1108e06042e686dd0dce37743ba864f07e604bc1ab40df888e002c01280031056376431a8dcd007e) (ReplayFast.packedGroup 6 0x1df42b843038e020fcc1818f9d22be1e64171869d0ebd1df62a785ef082241dc5b992790cf6546c433846508e64f6427181131532195c0d7866b0e6e1b8c77780d5006e563c72683cb1e6515c638585710a451ca6239858e8d370ac40b084c50372394434d84b70e5205cc274854f0f7a19d601f8411031619d4872469b8d360f9c0a684e90a9e1ef47dc80c3007e104483b951b1ff6062c0c984f1155e109c2b180ad00c21dae08e86c28e530504394469b8d361ca6274867b8a9e104483b8b5b08ca546ca9a8fc90cf6533a34dc4e90a9e17bc208907716e649e4232951b10ce11dc27184810cae2a6433581af0e6e1b8c751456b84e2020a29dc441004914ae0a2870b0a561f6a1dac1b9009e011a052d43d076a0292295c3050d361a84a4944e18256479a216c49711ce1442205c145030e03640958a4713aa525cac0424d8c4a10f40cc423d82ce14ea027c04f047903e61268a76809f013c205862b05324e943ef8c211aba133407c8d688817013c43d93a51d72061c2f780e509c205141548d5101ba04ac14f8a46880b10148f388e70a75101629685f701b201be29388f8809f013c315840505324e9438584ad099a03e431e404fa74a21ec75c8187008201dc25c91a7228247f42088b7320ee07c427181e903c601bc039804f13662cbc185856a847b08f417ec2fd085a102c3f7840b00864a940c38eb91aa2037407284e10d3e05143ed442d85fa102c295842d13ea35a2295c04323f213866a888e71c25102e021840b274609247438a5b1a85102e2958d4285fb102c17e84e10fde12e2384c15f0a451b7e25c842d0c79138620284e8847b456c11e449181b20be452e423d89224a9c0c380e500861a7c7c691f904921b7c3848eeb047a10f42708d2c8e13187c38483291ab91c2606e821912ca0b544a846df830e1b7c3d08d4a8dbf10f46a180490dbd13862d7877c892300ec7bd824923f23f6c2f78491088b00ec7bd91f91fb6469c93c841116e641dc01687cb09c619ac23283590cb20b5c557844489231c2c21e85af0efa148a023c0471ba9091e14f8f651279011e0dc8353008e091a04cc53d28c1011e023829f25b210f404c87c30d7e40b468843e1922e246424888de874f1534ac4434d82ce1ff2023c34d008e17bc1d383e11b82375c14c862b259a149c3e388630e1215346ee83d30d661c743b543e18c3a194c6e08dd71bba4b3429383d30d661c743e388630ed50e9e1a680470bde1504154941f0ca637046ee829907a614f43598b5f16ce0f649b9434d869a011c2088dc11bb2189450a434d808e17bc32e854d074d0b962a6843f09623f4c208901f16e611dc87587290f9e1432023c5ef044a011c32b8277288a0b9427083d929a2375c1a68ddc808f089401e81870bde104493c8f5500e6007400f804713660cecab782e30c3a196421e8dd91bae37742d4829f02ce42ac8f4809c848f0d4c0dc87f5048e20141f080dd045e2024019880b2ad21e8a405c22f0a82507c32989f515da3b2429e89aa901317bc6d9821b05320aa44cf43e187c2343a402c247030e201406e80e5100f0a2c43f8952900b3464687842d1a191ff60af8d98848f091c3fe477d82321df2123cd1101ba091c4028db4848f037421e85411b6a00cc8d8924d0f52057c7b58d932a0a091a3fec7fd1b6a344406e8805806655a46eb47fd8a8210fc25885ef0ffa36d4403880501ba00ccabc815d02be406c2878d93077f0efc9434807a5b234446ec8ddd01ba0c1e01983068ffb1ff430f8dd8900b187c68c47fd8a8219646da92d91a22376406e80331ee615cc17687a90d5e1f343f894d904da37323fac7f503d51fe62a08c3e8feb0d4c0dc85ef0ff2195ca2287f50e1a09eca38946f09c22abc8908ddd0c4e25ba3fcc411007e41dc93c8db51bb215b46eb80390386095c49e81670ffe08343f98047261d1fd621e824704ca36d46e687ff0fe64042322c12b05f2191480a426d84da087a3f6c1870e160f34095897313aa3cf459745338e1a0fa490c85328fbf43dc06e908c8fbb00c47568e931c0e036c1e547d58a823ffc4128c3e8f9f4004067939a8f971ff454e47c99a4a56b46ae47a7a1e611c2190c3210a1d1e8e6e389f51b750aae2a795350556373c0dd43cb8142047c3e5890a8007000c1e5479b80061f221e2c00307891e2e00194e28eff000c4a54775800631d23b0c00319591d36001952e8e7b000c611472f80063c7a392c00318491c2e0018ee48dff000c6f146eb8006378236bc003199d1b560018d128d6b000c6d4468180063652334c0031bc919560018cf68c8f000c6784643800635ca31fc0031d5118f60018ef68c73000c78c463580063c82318c0031ced18a60018eca8c47000c6ef461380063c4a305c0031e2d181e0018f108bf7000c78e45f7800635c22e0c0031e3516ce0018d748b4b000c78a459780063c8a2cac0031d9916160018e588aef000c71b456f800638e229fc0031c0914ee0018e348a73000c7194535800638ea296c0031a4d148e0018e268a23000c70a450180063be227bc0031de913d60018d6289d3000c74c44b980063afa256c00319a512a60018efa894f000c6b7449f800635da24ec0031a71125e0018d52892b000c753447180063a22229c0031a8911460018ea4889f000c6db436f80063aaa19ac0031b85)) (q (ReplayFast.packedGroup 6 0x27402382051b8237646eb8dcd0c4a16a423a84a50a3617e2102d29907b5027602384c5087a17bc102857f139e09dc8ab94430cae11cc23f8c2f24ca453496c86dd0b723dc428c855322660f9ca2b95090ede0874149804b055e05cc1e080e91bae06dc25281130996215c7a289e7013908160238095073a0eec21c8dd904e617bc2d48dd70a3603ec23a8d93027e081418f8ddd27ae0cca102c5530cb2081221cc3bb07ce0e742a493e1087219646ec8d931bba11d429786e5098d0eee1ce83bb1bb2015421e85a91bae373483e84a50a5311d406d85288777152421f93e10cb237642f783a1087a37340908d92874305d425e83a0873b131431a8d110bde0f9c1398095082241dc5b982251eaa0244a63857d2a361604557867701da428c30483bb1bba1c3c1ce81850dc518d626285711a2217bc04a841120ee2dcc7aa951b0b0215e4557867701da007c8548ddd0e2a1cdc3918c0908b21b8a2f4c4bd0bd250aa2b2c9af0272096c43788731ef241ecaf745298dda04e4267885710b61e7c83d80110171091e21e824680bb104432b88cf08ca109463885588027017400981c11ca101760098da68047194c9f0401380460b0c02e8565002611bc29445c7a2ea350a294c023058601742b280131d8214a40e094ef1a7d14a6009843d082231841df8ec91d0e3b0c38e8528877f194ca8840139b6a0efc2e38d10800f001c00943bf9b820a642f7841120ee2dcc0238c610c6a154c6ee94010aea1a741df85d3299e116401f80ed08f61cdc234842f003e23740da806c8c6b11943298ac905522762263c4ab054e477c263456585864a6402e85650c6a070494c94ef08de34fa31acdb50ae2171e4fa8dc08ae34a6468845658046011c2b291692aae35522b2ce8b22ea351a15ac6e5010a15cc40a8bfe80bb0174161802305690c0e6b48d6d0606359a27cc2e309431d7c1de4351887a0d446b68d691ace146435986270b521b94252871d128220ec4538768877b1e5c27c879885770ef478442b58562058415a82bb26e21282299ca37102a28e2289d4ef1ad91286a778d4285770ac40b082b518c24a642088b73007e195ca8d88670cee03b487283dd0bde1cdc9b882bb1d450ad674d9169056a3592224cd7917b235fa215c0db11890ad62f78c61253210445b9803f0cae546c433867701da439439b83dd08563c0c15a8c0888570aec79443bf9bba0ef6313942485db187c35982ec86070c0ca9b42ed90d654da02ec2c3008e0bb41de8db52886375c28d83bf08ea4b646888ddd0066086406d86b300ba128442a87ac877f154c7b8842518e211d496c8d111b9a00cc10c80db02720be494b805c877b0b0c17680230562058432b94430bde104483b8b73007e546c557867701da439439b83dd1bba302415a8dd68577189c15d42ed80460bb416143a1a5420efc28942ed9b6a318417643338d661b9438e8949162d0bb696c8d111bb241f410c85730c3e036c02e82ed0f521abc35981811bba54cc2a983f30cb25472181c945166501667be8058858f1144a7784528587008c1a984e926e20ae211ccd51089235a205bc02f249902b667d80b6804713140dc843d00c213140dc8023015a0b0c163823906061fbc69a4303845e17bc2a78303029a1c34a2995052a6a0474211842b09460ccc14c821705522b0a199cca71836355c690816d06662242181c565160d08e669f8d33053218ac2a7823928a654146a4811d17ba347a11cc54f1a820a6c1e383cf1a9e1c043298238858f10f40308035058e23ac3f78d58858f34fc2248d4a858710f4030836c815b0b0c01180ad098a06e416391691a6e195c2f7854f288649fc211842506060d462f78d671ada1c74292862708b90b1e1618023015a0ac40b084c503720b1c8b4849c858f45a439285ef0ae2053438683e70b8e09eca29853327ae0e841ce94010bee127c1a8871d0d660b1a161c023015a13140dc916911d635a205bc037016d02b626281b9087a350c030c0db053e2312011c4c50372008c03080ad098a06e401b843d0d7241dc2b68e57053218ac10b824f058502b62f7807d0a9e10445ad8465077a053405643bd84aa01f45b9927927b241dc208854f08ca00fc1de85df0ca62f044e043bd80fa41dc2b6829104aa17bc81181fd817e3ae2030c0610bde394403e814d0a9e10445ad8465015b2e14a9a406180c2394403e854f082241dc5b9927908ca4f6432985df155e07f44e04061887a3a1c5f88e9e80471a6c03083bd0562058405684c503720ac40b080230d7241dc2b68e6f04de19ea011c03f096e17bc0b986fb0cea2f0432d83e7004617bc25b81730cf223ac31a467ba2a64e1a31ac7490c6915c62b2870a877b018434d84c5037215c426281b90cf617bc35c8221807e12dc03c841120ee2dcc93c86570abe11942a6940109be2f3c1148221165231b44d9911b077919ee016803f096e05048cb867b17821c2c0a084b7232e04d417c8ad90d6612a22b8c5711cde563c09a8e608ae3050433d870b026a03ceac7863c80c31a6c26281b90ae20ac40b08061015b1c3413d80f30d72233c32b944a80c3018408e958f1cdd01860a683e7007e17bc08e958f0c7a153c20890771f72030ca8d8ffb0316157c2788abd015a109c2b180610d8515c634d84c503721df42b890770ada1e8605f8e608efb) (q (ReplayFast.packedGroup 6 0x12c494f915e80974a64022804b061219c402d808f0d7a0a3433780608097229402585ef055210fc2a48045086a12c458993af1d760a341e195e700a640148ed94310ada15e436e86f3022616fc5fb842f0f7624344888515053217cc2e88ec480a712c47e98b13217a0114200805280974a6421f8549008a359402590bd09622c4c2b68fd3275e0a3480283c300a711dc0f08027038e10bc34386f30da2162c279405194625014511404b9aa22c346b44011802e027400982b102c201442628045087a17bc05b80d50192014c2bf827722ae195c23f8c2f229a121423980ed0dba4c9489985a71ee211ac1f3950926421dbc28c821300960abc07483c1285a06dc089882709a251dc42b924b1e8200446b3871f1a49014e2f78051016e032406980d5008a131420e80c7203e10242b6847301da4f6439b80530605034ea008aaf2009031e02880b70bde0354064851301a61004063845b29de0d42063c52f143628a42458499143e031c4b040d380a202dc2f780d50192144c02284c5083a4014076867727b21cdc09a848502ee4c0422d8c0907ce0f741f681ad036a3f2c0f08325251200a406941778a5e17bc0668a25145a17d44f241358bde131407687370a2609cc09a871508b630240d681b31f960b4c103898f0ea904d6262824904e61c5409a852f233d04d65b58d6c8193154c1f986590192401409a8f9b0d2613e2064c5810191035602284c50bde1074208907716e608944e79399003a3d54a8d80730b0215e4557847301da19dc00f90a901aa1cdc38790e50e4605dc0f9857d05ea44f422c942d0dc6260c7849007222d05de112824904e605dc0c4c459179d05dea8d84650dc61874777803521c64d3c79940b78bde152421f929928864f844528659074202dc18f8177080253bc6b6852f0d662f820bbc31f008a17bc24280cd29de35b429780f58d660a7c5b840b7898a10f413982d71fb2056408e81bb037e057406a80b71ada2ba407a4053887a014a064c5530355014e5098a17141a286424985f5118901460288053019201842bf85810ada17bc022854f02ee0624931811d03562f040e281bd24fe109c85894e9029a20f409f953f241506f630e811d037907162a7856d0bde07a40e2927f084e42c4a74883d020606bc06682e2838b18740dec43d053e42b42158d6883570fcc32c84a12a8e07a417141898a9e17bc20093d92a3650041028103019a0a7c5b68b65091e2d9a0bbc54f0afe17bc01481df03c607140668cbf05b605dc16f954707b2227c0d7883d090211b465084ae82ef17bc2af840127b2546c5ad9401040a06bc0d5810b0ed50336ab786f0819317bc028817700c24014022854f217a11dc0fd81e1031249fc21381f704460874169813f037a06fc06680c9122507de0fc83011f960fda0c4c2d505ae07e489e950d031104d6022855307e619642318425026a1e5c3cc81f704ee09cc37c41f7aa420ef43cb879905c61b2411a923e82ef4014028843d004e05dc0fb82770cae11fc8a686990d9a49fc3898d650ede036c14988c483ef0184802854f217a11dc0fb81fb87ce515c471957b1f7107de21e829f085635a46ae8d8d1ad9062689e83011f9654b20bbd00500a217bc2a9865908c6109403083f32a420ffc0e290bd247e1bcc3cc8f9b15660624171405380a2510c9f088a50cb2014c200806123b605dc04b86c9212507860fb915d03f5014e80293e10cb2510c02880450bde014c030817709620a5c15581f703f605348ae4061853e0182029d3e10cb24014a0094430a920144022827305aa0b5c16582a303f21a8489e8301037a06fc187830d0192400402981e1053e0f82151c5ef087e15241d0811d200a0ffc2cc8297838e009c21f90bd02ee11dc25886a92be210ba102c5ef1532153c07687370eae112209fc0c101d104d62a983f30cb20ef4aa34061887a10ac6b24051806a08942088073008a546c0358f5500a22dcc23985ef20ee157c2c0856d204a4a6400e9399139e018413994c7288e0abc30e942d023a42b4361814d1dfd018606a8045060207cc12480611dd604d43618eff1e0a05041e58e2c80c3546c2d4829f00c23bbc7748621083242aa030c5a9026a563200bc09d002e10f403080ea825f036c138883681d701f427a40178562058404e80130bde04bc00b80eb29de455c262867708e609dc2bf843d053e16bc01a8137040a4c8c1d9849f0d66189c29782970a5a16ac09f855515cd0a5e05084ab0992215c42d879f20f6250448d80bd059e53fa102c0352c421c2a075d16d22ae09dc2bf80450e4a129c92080eb2bae52742f591310bee127c38584dd0a4a096409a8ad0802f455c23982770afe0114112918d17f60a8c25691830122542c2549403285a0ae401a8137002e148c297907b24a104be1588161013a004c102812f057218f430f803508ea04dc46d870b04e642b484f856d21c104be31e82250bde0a5c27b825d2336148c25b812f0e425422097c4ad0e1604bc6c684a8852f00d431e861f0b5217bc2588545052e148c08e829f04ba2bbc49f870b0dba3402102c43d0b3e0184321409d80260d4c102809d139e0f6a102c09d008e1314022843d066608146218dd91bae311c2d483db082241dc5b990250b0211ec234839d027e05cc0b88b42873b11d426289b91b26445c0b690de8667) (ReplayFast.packedGroup 6 0x6a46048eef0be205b405f8e0e802f00340c38013000626a40a4808d004617bc77482a902de35246ab86c1038611d401c82f902720a6412f87ff100241ec41693d3017a005c69580091b0a04f41068553053a543a0b7c00d030e004c0018023228241dc20885df0bb20efc34782ba80070034001808906a5000e0b78149030e0b0c0468023008606bc28d829f0bde0aa403e878b045e2c3c03e822f0f16021c155813d0352000c57e41af892a27d42ca416f829201f4046800d00461b542fb8497053205bc8d2813d2c6e14b20b7c07d06d905260c38148802302240084149829221ec0084149801a061c8ad80128207166c4d3408d830e06e4032c07b00210036006808d00ca35a49ed8ec480cb081443d800d29be3bac0218fd1030e01ec0dc843d02dd00361028f8d049243ec08980431fa2537c0c3807b03720234006806514b63ae430f829680cb09ac6a8400d8bde0034102818700f606e47c6824900863f44a6f8077011a008c43d814900ca187c11c40cd90ea3dd40ea40658aa60fcc32c82d905c6033418c820b020601920a4c43d084203d63e48d42811b0234102800d007632f4775822b030e01ec0dc9141234e20ac011907716e61044630858103d207c4076871700e606141ac81af102e146c782408d830e081403d81b9001a45048d3803b197a20ac04685a90492044c00680230bde41dc5b9841118c215b42c081e908e603b481281850d7a1c5c0398465035e187432e85cb0f2621bc43a871b10823dd455a91171d85023643d82ee801b03d40468187040a01ec0dc802303f200349ad870b27b617bc0fd82990bee190c2d4926f10de197c42090ab01a100362f7802303f6061c102807b0372003402482130e16052404582490d8a085424a8c890c7d084e87b87c103020124937863f04be1fea0fdc61d0c5e0342006c187040a01ec0dc8023087a17dc32184530c4a3224006824a83f3081407a818700f606e426280230bde1654762851b0cbe067c30f87410e3a155422e40f5811a061c102807b037210f41588213040a061c03d81b9004621ec7c6962f29be0924385821d0c7203ec2bb408d840a01f443d81f88047061c2f781fb040a01ec0dc80f5011a152414994430112008c4d4822f05360a6415482a105460aae10d899e854713f469242a19dde53f42978b0e8537061c102807b037203d4046944313523ae40118ec90dd214bc0fd8d5108ea036c09c84d10447216c429953c815711d415391df09a1023607a8205135202349ed808d0532081407a81fb0e160ac40c3807b037213142f784750272088c2968175097a04f408591a5055202ac2298ad705f211ec3508ad2844713f4385408d81ea08144d4870b03f6081407a82230092061c03d81b908ea0a6c1508175097a04f408591a3234a027c04681c704921f4c40187a68543456c288429b84460a9c3e887ad00ea088e8ad8496838f04e40e340f583f603d4111829b27b635a214dc187040a01ec0dc81fb0526537c87d811327b609ae6ae926f0dda21d47ba905109563492111c0f527b607ec27a40f5840a07ec07a8223087e4f8414994df0c3a061c03d81b904d621b443d824905363ae2135c61d030e01ec0dc826b1d723e34124829b9d8a0a5e2d486ed0b9a21cc83d82a71c2509ae19b826a852715240ba84bd027a05c4841426b830e01ec0dc861d087a58bc33382399f1a0924b178049030e01ec0dc82390ae6086417680071dde1e747184239830e01ec0dc843d09cd088e10294df040a088c43d84b884471c2c07a8049040a088c31f962f086e15da11ac573006608640f74223840a061c03d81b91f1a58bc124821d8dda16a430f85cd10e641ec19482a70a7d03d610281fb01ea21ec6a840f5840a10f40fd818700f606e410993e1087e131483a8f8d21f60cdc71f8d69040a10fc19b93e10a92061c03d81b903f63e341658d431ada15cc372852f01ea2abc5f64213892e3e34b1794df04ea14b438583eb08a508160c3801083f7061c00881fb253221ec03e41fba532061c00881f9830e01ec0dc807d255200ec9af870b045610f40fc863f07d615da0fcc43d09ce0fac29141f780ee18120f0c43f0fa9077e0228694838f00c491e41c58a620a82035c03d00d5005e1e78016837f14ec9a140d1856203420dec429075906d6b1e8024835b536c01241ab8a76483a0bbc9fd004904d67b6802481ab37e401240c9a0ba0092063cf4f004902de3248024813b01e408e8ff100ee04540b38d98809711e45b1401782720dca008c013013a005c008804a80c310f45708ec48097012c03089cf016e031c8ba875b1ac9031e4e788a10afe42f4a2e82990c5645d46108d670eb235745ed829b1a4a0f3c0a083b11ad902de8b68d5080c317bc1548061011e354406d87b51d89018620883ab00c226d476193e51d89023e8ba805280c341dc2b68ec1161a3bfa025d299009653bc2378d5080974a642a485ef0096034c03082a9011e10d494c88a122ae15fc21f8549008a17bc85e84b128ba514c7e99195085e009c0f080b70bc222e4285826a811f17bc1548d65114210fc85e84b128ba3f4c8ca808f085d02de2f286f706421b6c91f408f9aa20a6445c406181a617bc94c82a900a64f6c2f7865d1d92189c359843280a700d411c404ba53210fc2a4804b0afe455c45086530896))))) (q (q (q (ReplayFast.packedGroup 6 0x6ba047c0991d91017600a8047000617bc02e804f00a72dcc83b869d0462014a02ec04700ba013c0fd405d802a01741ab8d690a62036400180e50122005202ec047000a000c2f78ca700c2013c029cb7320ee1a7420891a72282010c03b82ef29ea19dc076847b04fe078c0f4846b0e460554039843f13660c2c5ac83552a2500560238005000617bc00a82050532017404482fd057203642988363053213a4291862b0e9e0b043854015808e081400a804f05710056298847500a610f431e85a90276005438585670a45014e0028186808f00140a48053008e023c4e781ea811f0da4023c46f00a605240028047087e02cc03090770822273c19e842f0ba624cc76093711d0d011e0298149011e011c1b48b73139e11cc6da8dd7025a00e40d7408f8292014c0478b73139e11cc0e08299006a04a40d78e9d0c56085c1309162838305240478b7308e6001401a81291d8606be06c91c4811f014c03081f103f2149c0b392cd03821f043e281fb211240cc107919d0b8e15fc45090bd28ba1d64129406186ae00146a840538292018402990770ada023c1268dd8811f11bc030405380c2014c237804680a7023c00180e5000a01840a483570bde14c40298d190c4a0364276964f12c1014e1ab800500a5023e0028061035e023c02341af800603941ab843d035e346468b85a901b204b423a88af23d906be1ab81c10d563602030c1af008e001401a8060835f001405981490bde13140d7843f0426087683b8b7318c216042bc8722842714c40a48357000a000c6ac80e501b2187c05f41af82920d5c00281af16e611cc6e091eb1d8506be68793311aad052600285ef040a0a640d78047057200d406c8129055225544b987ed028e05243e0908922f106be0b78005000617bc1028299042600fc2628531035e10742bf82a913b2157410e87030502164c2f6421d898a04b40ad8972842717bc02ec0e501b20172106d4af055a082e18d8dca82df001410285ef053205ba102c005097107ee1ab8d6483f30d5c61041f186ae359a0e0c1310a62059c96691eb03821f148198488838310f40b384fb259906be274955706a5061e36f84e882df197c315856882931c24902412382be08f2079c43f1ec5024631280be80bb0aa44aa40378b3e3972004c12912462422002c00502de00dc02e82b100060584004809104ee15fc8ab945d0cae0b84617847f2bae1c1c2db84dd05d2034c6188311063a061a048c05d02de05246b44009806e001402282b102c205bc02e80090122000c39280f304ee15fc8ab924101ca03648988129129900160a4800502de00dc02e8009012204a46b48d650cae14c494884751eee11fa002c03702de01740048091000610f425380f30a6215fc2d7829f000a0964385932301ca036491340f382de01740a48642806f002401b916f0121019e06e85312019017602a803700ba08942f79077082216040398ab30245017602e8009012210f414f803525221ecc3db8f4520f6019a02ec2b9029218f42568386806f07e40798009000600dc02e81c11a85017603d88cf082210fc02e82bd284d00de0fc80f3001202440d78d43006e07c20d7c009000617bc11081ae83f313a40048035012207c6094952683531c2c3a6930281e703cc00480030bde06a4036c03f20ee2dcc2088c6124f2064cadd911127b2158c03693b1024608a446189b2824710444d38bbf088d01b62088b73007e01b4039801f081a2a64269842f08b2048a079c009012204a407941af88220f8cac2897a835335a44758d4281e703cc274418787f20e7a048c09102df45b400440918bde002403d801302de061c26280031a6e011420e807b044a2dcc208801d1eaa01cc00f93b11366024415e815b0d85061e0b7800900f6004c0018187139e195c60a86171a75061e004816f0006061c2cf8d3c830f002403d8013008a000c2f78225082201cc00e8f55003e26cc19d80912ade0b8c30e86590b5e000c7378e61034e39ca0b7c0030d7105262cf8008823714c474781d481f7104c54e93c1153d03d68c883050d424c72004c357001102fe4b280bd92ba116c4b0408d82b6126c4a64065ac3e3bba00ac11b02be437ca4c400980120054032887b1a22000c2f784c5044a00f443d9077082216040c98f5500e60074559801f136602440ad849b0d850196004887b06a5008e20d81d4802b21ec0234009802a00240118d1122b63e3413c80031a6e350c2988d6905e63572011c4c5000641dc5b980110d3a53d42c188cf087e01746da8013025a10f413281911b99002600a80030012114c36a849d01b214c423a80170c8a1c2a00bc49d12560d8c296400980124aa41a9400980060024af0870b0d7213a406c84750c89002600986eb089e00e414f94a70ffe41ec6d08009048d00560dc8047076a0ae40088d4700863e3406c82791abe02fc824864480234aa41774003830e0194001400da272445a001c187001a00442f78149001a061c00982a91352000c0248055011a008c0218f8d045e3f4412480171d72005407d8e12802f0a6415540159d1a005470c4003801a000c04482048007005c001800d030e004c4d480431fa203d2001c5ef0292000c0c380130552003411585ef2282469c01d89a9011a1314011907716e6104420e856d0bbe17642f180ed1b4a0efc34787370366) (ReplayFast.packedGroup 6 0x4b423a91bd1b3a01e407980fb175202f405f87a90f5a18cc81788551bee13441c9854707d2547a07dc12d0a6237440ad86ed05e6295c6df86cb03bd026e001809b1bd235f4793809f808641a48f3409b800614c404d887b0086021c7bd811304f2027c8f38d4d05e6358204fc5311d6a0bcc774409b800637bc3068d1a802f001404d84a70daa14c407280d9002e1c2c37680fa813703743c8404d8ae609b200ac035025206ba002c0151d8a0054002804d22e20242026c015009a042c6b4404d809a001400a80910ca205846b4802f23621ea4844809b1c5a02b47328eeb04b22fda04dc02f01ba55a4782409180063c2a026c015000a01348b880031e562dcc208853108e647ac7988a0f0a8e4eb479b404d802a0132047d07b20660242026ceff2ab235a201bceff1ad20e947824015800a027c220801502c200dc83b8b73082245c4059804d013615e40478ca90095023e0af87af011d026e0028015013e00dc026815f022e45c4059841116e6110404d86a51d9214f49769273085e05f426984db1581026e5b9847322e23b04298811709560bc4743404da2e202cc5b98473082205846318129121200243dc8e191eea425c8358ec923f6385a01bc005002a00dc0af810b034a013402280d9006a242400481ff0f761edc6b3841f0946145483d854104ba1ca48dd404d8216057c08b80d9006a242417381ff0f761ecc3db87b9082e107c60f8d430ae614543fb8f451e82326483d90331e8e026c0b1928104de09b42e7945103b2075c0cd804d07520cb417b881a834b042c0af87af1ac900de01b8d24833b19342ac4199aab234aa04fc015000a000c0cc9077013e00140cc8b7308e6000c63080d9006a242400487b720f646ec93c8e468333000c036811702be06648938d6a80db46bc0364199882e07fa09dce4111ce35f2098ce411afa042e08b807b805e3302036c00327d234ba009c0031b063c9c72380dd0a62004a00ac005002a01b483b8b73082245c42b6807b011e1a9476486332b15023e23980d9121200243db8ed510a6425c047407b827601ea036c015000a000c83b806d013f157c763812920ee15b42088b73044a01cc85693b11641026603f80f280db001420880790006002497680f300da3b7a03dc4c518c1005600a807b000a05848b7813b00120264328864d1aae355476480d30a82170a04cc9090f761454022844100f2359425b842f0b4e16ec6b3854124aa0974025858e80f7000c8b78d6a802b0664004801502c20014072807b013e042c69f80d90131042e11780dd12a22ef47bf85411116258429e8ec8813f0364328916f013e359c6b280ad80f2051c2a08fff24aa41aa04fc0e500f609741478952802b039403d801501b2201a00ac005015a0364328844101ca14c4098818702ba4eac3dc8f7520661edc83d807900f600d423a92bd1b421344251809f0dba10bc085801514fa16ec8888a78815b09bc05641998006036412e88371ad5061e7e280808293000c09491e71af901fea7a91f2807b000caac8d82800b18f403f8005029204ec01e82b901b204a448487b9206624d40b7c9090f7240cc3db907b0f76145401a852309ee46ec16e825d0b5a12c423985190b1d052603f800502c2052409489090f761ee428a9033126a0ae4030825d096e01e401e800b895a13dc00585ad20d618cc2c785430951052603f813b839602b6098853101b2242423a8ac70f7240cc7ba81a3033a07548fd84d1064e0bec0b28cba80ff001401f807f015a04a448487b9206624d43db907b0f76145406c84e90a460ae427b826f02be241416e84b103fe11cc28c841f0b1d02b603f80a58a620b44291407f814a018405682b9006a097403f87b9206613a42b98129126a16b447d84f70c663f8425440ad806a1c2c3a682710ad61eec3db87f720f613a42b9821e814b097401a92570f7240cc3db907b0f76200c098853109d2036423a80b9257a16b40e18245033a027c2518347286d018600185008027057c2c487e705b90016002801322de190a009c161002645bc24b401381b201ec07288ad000645bc2d98725008a04a4484894d0f7209748198953126a09cc2fb815b20d6104c204400581b2039401a8013014a190c31f812929de419c4a688e700c20012052c0d901ca00dc2298129121215cc137894d0f761edc4a987f7100641ec056870b071242b4a5381a5118d026613787be8123368404f801480c31ea42bb9089028e06a201bc0d90f690056262853102b606741bf943680273b1424b8f3908e100163098f3908a1000e00a8013037211bc0018005002a395a009c013006e02440018061007650a4044801520ee15b43d08e508123000c00a86b880c3004c26280030bde00dc029816e806f000c00a83571a6d004e00a8003002600dc0308099139e024204cc061006e001400a80130006273c2c24061802a0d5c00280031a6a11bc6854037806e11bc030409188de1ad2030c003002a36bc31283571a16018421e90770ada0662030c6310b3e1ad201bc003002a001401b8da280bb01744ec8547253501764ec89d5009f151c1fd4047937602944db4015800a17bc023801500ba013c8a090770822273c142856d055226d400281fd1d0d013e023835700c2013c6b2406180060394298806101b218ac05f400188ea04b406c93590002)) (q (ReplayFast.packedGroup 6 0xb40288039016649cc2dd8cb9088612c465391e5064610b40258541263a476c08590930d2e225404fc64d187a0d2c35e94ba807300140168051002200e4504817d01ca036404f81690237059c08d854d25360fec53041699aae239c70c411b8a4e059c5334039800a014406c802d013e11040088039028a02cc6538eb901160a2485e811b1836138465a411b896e10bc2dd804b06fa412a01cd3a51d0e00e476195691aa1027e04f859480a300440168051088253aa085c14f274a478c27540c1a63a051493094930a86478c9c4909280a3001425c402d82160016008802d000a01dc06084b1023605a443d843f0a82507c06c80e520aa10bc0218f8d178256ec16a805112ce16844a841698236010c7ed80030b66037407288e70ade0514896852b06dd046e001803b10f64a9c8fe8f7b049249e4397836f0e1615bc1a481c301b202848b240c1800a00b40088003018221ec95380e523ca05f4001869f21f6044c08d91e72c12057c723411b8006360c6a68d6102ce1242060c87b254e47f4222872f0b820dbc38581dd0add00160168005015b000c6ed404d8ca2507a016c011009a05e40b0817b254e00ec7bd91fd234e21ec03b802d015a05f409180d9023652bc0b48191263a2a742788b2900c603020c8c64f295e137c27184db27620f7c3cc8acb0f1e3b8462983ef0c1e26cc594859082d3048c0be855b178212a429e86b31611046e953870b0322297408d931d0cd613c41ac848114be06e40b4835f0f02298208dc64f09be138c1ef8fa1037102b643d92a7005a00ec8fe91a700ee12c42218cb924e602b419189a506b216ec9768bc1263a424c27884e501b2046ca57806303920306060910c82371c2c08d815f03723204282850915622aac25487470e862a520dcca5d14d60d9452f411b823615da0bdc179009a00440218fdb0e1605ec8f2812b080906462ad8a670a4e14f42fd417b80220584258844323ca0c8c20990da823714d4373811a82f345c4008804d01ca19442208463283e415443d804321f62f048fc84df02fa4c742788481019e03640b4ca6914c6122c53240cf82be059c715404d809a45c40b440ad8c9e3eac7f08839168a033c0bd902902f23282026c0051bb20364072960f000a004402680051a22239c6c9404d80f212dc0568441085e16ec2d38d11188e310c3938dcd1752012c8f3825b0f52375c0c087cd0fe215040268db5008a163a056c6511a2202b406e93851bad02b6aff80ac80ff1b9431986b30a65004603f80111d8101fe008807f0971027e04f849680ff00440c8807f000606e4029819d882211047a6819d207106e65b990770d3a11eca7a80ed08e615b420891410492469c08980b3087e29b481c84610b4e151c980861d155e3b240dc8ee3181e4e34359823717ad06e62e5894523f501fe008819100fe356406e80031dc614c4059847506c6000470d8edd01e632e45d487ad206621547a981c52a7a057423e8ec903ea1a2a0d4c633060d046e3598aba80ff000c07280d900fe046c0d2c0011dbd046e059844102364e3475c86ed12d2058e36681de823743ec08992c7045e470c4a88f7f1aad01fe06c80e50166000c0b18d5b11ce04b423a8e1d01e6046c75c814300fe293a0b1c88b02c63b220c8c011021700146e040178c661722008c005002e042c15c8003002245c46f4410b802e0014001810b03221bac7c6887b0c7e070caf0870b049214c406c803905f208fc3e987cd0fee21447e783d103a5064600891711be5042e00b80050216064443d95e10e1614c417984e88323001400b810b02d300141a9416388ea04b406c81a88217042c008c87b0021042e00191711bb5026e37286b317ae24c43668fd6802f005c77f8017000a026c375864301ba14c40b485772ba21c2c099847517521ea43d6902f0f9a40cc268823f0176207437086e90ddd026e00b809b10d2039443d800321f63e34089827902163bac6c38d4b0ca20be423a8191151e337c552410b9dd643ec0898531006225744b090d908aa1eb40fb903312d220741b0836b12b2255c17f83c28137005c002808d8a62346406e81691b3601e40018df301ca4c5c05f812d08ea00043d487ad1bda40bc8198855197203cc2688f53103a07140ae875d08fa07d43458df4802f023400b40958c660ad2046c00501361104328808d012a21ec02180e5010e3dec231811304f207dc6b2851901ba00c48f3896512d243642e287ad12c640cc8c881a312ae1d741b58064812b00146ea808d800a026c32884410a62023443d93f3008603940438f7b08c6044c13c81f7012a036423a810b15722aa4268840110b62adc42983ae82171bb46ae409581ba479c08b8968811b0014085816301b2039404d808d012a06920d4d53d220a47ea0d2c47501b23034298865108820d8c05f8d0900f212f407985bb034a3474395854707d21e542868aa308ce1bd20d2c475025a036429886e523f6216442d8763265d058e002809b021600c406e8531088205a486c87ad2066364c0b18f53097a1cac2a3923682c737740968475175221748fd41178dda1b94032410b800a3444002804901ba4d646eb40bd80663dcc10c85730f521fc4ad4409b8006026c08580bd1bd1042e03b887b0086021c7bd827902aa03ee079807f2b764c7205ec5310136000c68d80dd01ca) (q (ReplayFast.packedGroup 6 0x12dc21f85410ff23ffc8008320821b0e3c0a384b7098a0d74a6883b7021a1c641a7837706f60dd41fe83390ea221fc5408a5915062a14344816522b1011e00880031e16011c0028009002205ec0b440b9806a09a40018e4f0e0a476c23980b9001e48020bdc0d90006507c30e817b04d2242401a848d0f6e41ec0bf815f112246ec20f84732be505fe93c8d2e82f7000c6ce88e724f2346a0b4c00300220364002817d01a205a2037c003011a03646ce806f1bdd05a6158894f041a046614a898c822b000c04680d91b3a057c0cd87e70fca1f647a281e720c5039e04680d103361f9c3f29089219a36747e68dee81a3057c0b38e46811b04a408a8d9c808f002400880050006036402383d3074e37dc094814705622534ac3820d01ce25cc19f88f4808f004400280d90562256c1068b1a8013004400280030e5e00242d280d10cda1c2a004c04700060044397800500121c2c04683c7023215bc15882a902f5011e0018011000a002404683c705621cbc3858267051a0a540234009811a0f1c008800502d20024001856f02be4e941b7872f01b204540cd87e71ed6192a004c00300221cbc0028169274a0dbc13180090b2e16b414a9119206250fa0b4c00300221bfc0018011011a0f1c00280d9121204a43dc90332636066c2cb815f001215ba046c00300221cbc002808d0e1605a433685a482d30014046870b0006004439781690ade046608c815f079a03640cd8ce50fcd05a60b4814500220014046870b079a0ac406c812b149608340bdc295081505a6002808d0e16027e1e6809e811b004400282b10006034404686610b2e0f4c31782a90bad034600180110b4a0344091c3f50add03460018011000a1694068829505620aa40a1812d12e5034600180110e5e14c4002862d0dfd0236382808d01a2053c90c40d18022000c004856f0e5e001437f826925561eec3d9880319324802046c009098a1d040018011000a170406885270119002638281472432000c00885c1001224ac37f411b8f561fa2085c1172901027e158809e81830ac42ce8ace817f055c43b8978816726ec4e18787139902961bb8206813f0a342ce89ba811b1d04091817d13261e243c1878d0eee265c4cc899113361a241e683c9153501ee0218077088212c4a7585411fa6027a01dc44129d6067201bc72d2755004600280d9002200dc01d807b011a02cc29880a501ca222c05f86411e1902ce01d80111dfd023603d803b006e004406c80051dfe04b4060888b0166105404695591b1103060968411212e02cc20a8f0c81671f9c84492911bb101ee31e803b806e004406c8005007601ec05280e501660364445816f0a7a3c0a052c2b10822222c630938d13fd01ee01d80370022036400280a501ca01ec059c53102dd023e13487b70f72023c4a9407b814a222c07280d900f604a46f586370a7a02fa052c411212e02942988fc70c5a3772052c07b0252375203dc0d904a20a54781931b101a50fa02bc049006208549f180568077004406c800500760ae4298812d08ea02cc385892b014900ee15c85310c5a0d4a01bc01101b2001403d80c1007600dc0858d811e4a239c09684751c8a24ac77587e12715042e0008efe806f00dc0468de68183184c000863880f70044002803b01ca036403d810b1dfa14c4060410b81b201ec29380c192c21564326816880f7155c4b085270a62181a01dc011033a13dc00082b880230014158801101ca0304220803b00f601dc08d84b10a823f4c085411b81b247940be811b11ce2cac4a7411b81b2360469685272be901ee01d80111bb204a403d8d688217010c04fd1e5102641ac770931d0d2e01dc93985bb19721504258810b112a027c388403b81b20044060803b01ca046c002807724e6039414a89550bfe507a08dc00523ca05f406c82b121f6053c4a7811b02be34ac774863704360f34133906d175105be31b80be8077030400880e501b20014456816f283e00ec939416f8022001406080e501b205bc0be894f02be059c1a68d2b025205e6134817e82df03644568441096e10bc14a89550bfe05a2060c01101ca03020b4c63712c9030606c960e807717fc0e7401181821104a7580c1088200141588011096215047e9907716e6104423b893300b641ac028873121d63722008c0c1002200ec06c8dd91e0a38b4094806e807710445b99077088201e425b842f00764bb2060c0110c7901462a084b120e24e6a01dc47708e615e401d86730cfe012a008c011088253ac008844101b2014425885411fa641dc5b984110d3a11dc499805b20d6472c472944d1c3e143a028c0050022110483b841116e61a9434e86b727b200fc02892ed03161a0c15882510516335c48789151681014623b84730af200ec339867f1186012a01dc03b006a04a40d78cd919b643aa01dcc43188e43aa008c0050562004401d805100ee49cc2d382950a4618dc0b7948d02d1014603b92730b7632e4b0280c100a241ac29080a882df0944226403b807605bc27b80d90a4e57d4291416fa746092427b86370876059c14a8733243a0f3410b81698e164e94274401181b20044277803f06a605bc03c8353095a1b5c094906b0c6e56d48564011802213da059c3cd29a901462a1850724c100e61e986e510b100460048352800b0014008802d80063b1a008c011000a) (ReplayFast.packedGroup 6 0x292c1fd8f3d101e153407f809314a629449ea848f14a900f600180370022036401c8d61270a3ba201bc0050562002401c801323fa00f4a0f80110cba011c01b83cd00aa000c0bf815f1322387c06c895a808f30f43bc939a807b00140088039002647f401b83cd0562000c0be80d113222494441403780063bb2009c0390012004400282b1007a017c04c824f00ba21dc0ab804700ca14c401b83cd1302004c02780be80bf001401e80390022000c02e805f00ca0f340418f2b00ce361a041c005002200e401e805d00be01941e680030656093c04087b92066020c0478531091a35f2047c32b01021ee481987bb105e068ca4180dd02ba029c6be4083800602e40d1948301ba059c6c1406580063bc4aac8d6080bf0014158803d007200440018df31bd2346c6e885310dda03749c583cd04ce04cc05988590fce0a442398b030ada401202ec005007a004402e824f000612346b5405d800a00f401c80090022000c6f98d1b1ba203741e6826700ba37bca0f861d00bd017606e852702ce50248e081a0807b017401e808f00ba00e40048011000a0ac400181511ffe11cc032812901060f3404f80af1c9603640af8a43187a292a057c0050022002401c805d011e0194127812902a21fe436e80810f76145483b84110ada53ec499409f82a20ac449280c08107389477580d9219a00d43db907b237501960018dd1079a045202ec03900120044002800300ba023c041809f049e01947958eeb0a624eac7e194d280cb126c0ad84ef01021ee48198065079a03645228a4b033641dc208834102ba484c58840a78dda0dc495f40659de214c435180d900ca294a04fcdf31bd219b46e84083800a00e4001801100120174047809f049e01e40798541097a10fc09480a71a0a3bac06c8035079a020c3dc9033033605749cd850f0da241dc5b985610599029e001803900220014004805d011e027c094824f00f203cc2d380810f76145483b84110ada442c499409f80f203cc62a80d9013e14f46fb841105ca4bb204fcdf31ba2099c2a082b107a9023e0088003011e149c783408f8072001404c824f01b2023a04cc0110159017602e8531098a00e40048011000a0ac4492812d02b602644c089790a8e485204cc00300023ba43368f3080bb00e400880050562000c492805d1de2056c24d83cd12f1023e09481870102059c3dc8ee92066534a02ec0090072001402e92790a4e0ac4492809f1dd1017600282b100722494008820d0012023c2a0805d2412280403482b71355023e01c8009002200140018195011e059c7748def1e620f34a488fc30485023e15889930a9a4854ab14057800635f406e8d7d00ae3ac2023c0031bd235f4053848c8073011c01c803d00120044002800301b2023c21f8099015e04ec29883f502de392a057c0770439026600480470072023c21f803d00ee004410e80e4811f0044077403d8022000c2f38153001203648df803d00a210445264051887e179c0a991bf1c3e41dc5b984110d3a03b419e847b08ce145c287854704161ce201ec0110006179c0a9817d01a225b201cc0470012004403c803d0072159c07d403980a200f402380090022001400180d90bfa023c1e38099237e0e244a980a70a6211d44b081a30a8e1f9c84492911be600e46fb40a79e5609a46f4408f8006004402385fd01b2014401e84bd0012001404c91bf12b60f4c053853112c2151c6c58df71e6e00c40479258814f3cac6f481791af9014601e801101ca01e402380510011026603c805181322dca01ec0470022001401e81430ace469c06c80e505620aa40018051025a0a54523405185620aa47938d7d052a3ac421d804911c202ba01ec0030022011c05c800501b2014401e838d070a0de41c480a712c225a44ab895912a615643bd868d0e820a944b540a780a200f41bc8011008e01e400480e5165e065405380c5022241dc5b9803f08461a74914872281df000c78380011e0100f600280110012011c086805101b2000c1ae895b07a60f2408780ed029203bc4a781671bde00f479340ef81de0414934895912d61b1c30c927c829310444ae410f81b2000c5b9895f08ea3c9c0a48de8821b01440018011008e001405c807900120ac4072820d032a41dc5b984110d3a53d423d84bf08d604441c191510e4604342ac8a0e821b043422c8a0e821b16c405140b98a4e14c479340518006004402385fd01b246fc90880470012014483b8b730d3a19dca7a847b08d61302028d21100f22d640ca907716e6104401f869d0cee11ec235810f04060d3c0c18bcb214631b40f68b28808f0024023814f002202e421f84b10a821fe47ff87050642119c02840b98172011c0a791a701ca000c00880d901cf05f4068894e81730024023814f234e0394001801101b24e9400282b1074e039c1e9853d01721504549838f02c902e600483a7008e053c00282b101720e3c1db948b0e320ddc00d92fe817300140018011008e4e94004814f234e03641d380e707a6039405c40e79d6e015c6c540b985620aa414a8a8680a312c42a0843f064201448c39000808f00440018f0b00060044086808d01b2011c1e38009000a039c08a90cd0f761edc3dc880320f640cc0cd931b02be02e2086c0470012004400282b1000612dc0a383a7071e076cac0816501b204320b2c3a7028e)))) (q (q (ReplayFast.packedGroup 6 0xee000803b00124794736804900ea22ac203403b801200b401d8038807b086c07e40158002000c7384009800600047388015001200e401e80518092147201ec015000200f4220918b0b6a42fc737403d802a0004012877516d500e60008d36802b00046d3400980020054004802d088241dc2088b7322e215b434e86a508ee500401c84b10a820c8c49980d50c3a016c9c8803d00a21cc4875828b14ea1e12028c3431f1100f61d18e84807345c40008dfb1cae39b4127919a801300540008079096e0024016844108222dcc8b880390a8224cc7e9805b20d500e68c585bb00f201740258c7719160824643402d80021ae200ac0010d6a30e461b844120ee10445b9869d0d4a11dca008db120961acc8c58015126249ca00ac0010d6a110461b8c3902fa36b46838525120e24545844011816e16d409a83950bc9001618688350c2900060008011005a0014001813b07ea38ba002c00100220054016803d00ee001402180391026014201cc0010022015c016c01500720004002802d19960552016c015000a4aa403b803902260044000814f005a017c8a082a900ca10fc25885d5283d01960008011000605f4068811880bf000c32a856f0e1603640af80a1079a066c3f387cd2b5e13341b7401580720044000800502a60544386801501ca036401e805f087e12c490491db0646100c456842f1026490202fc0010022005402bc00301b20394073403d800615bc47385b2802b000401c8153002200f45b9847324f2000c00a806e807343ec01c4051887e12c42a08323044e10ba01cc00300220144000808d00be00e402b83f500d9015e001813080a300040088003011a017c032841100ae023406c80511499019600181230b49017e353803d000a0044000800320ee104402f808d00ad017e3fc85dd1265015e0088001000605f40688abe807b00440304039800636741fa8de88023000400285b5004a02dc220801100ee10bc01e90fb0072055401b828521824c740399276807b010c0da85b5004a110403b842f016e4b242588037263a3cfc5ab403788d200da01cc5b5004a110403b842f09ae0322008c005000200e40a98d97007a00440728057057e019402f80c880cb009405b85b5006e119c06b8a6c802300942da8011082223bc536403d800205f401c8d9702a6001403280e5007a03645214065804a110405b85b5002245c401f90770822273c5b9867d192624dc06a84691f0a54e42179277050e0d6c00f80710735017e4588025088216d421784ff12f9015e445802480a7463c217403d82be059c1a681991c7900e60028025016e507c0028001007a015c0728025088202dc2da817d00be054402983fb01923f9421784d5096a00e42f24053804a110405b85b5057e019437b8067003201cc09a840f00a613742814073992624dc93a4067804a11042da842f09aa12cc26c88bc80cb0ac40b085b5004a110405b92c90bca15d42bd908f09d61004063405f800205f40028025088202dc2da870d0bca324c49b80cf116606fa02bc025088202dc8484053816e37fc16481aa807b00142da8025088202dc000841116e6035449984df09a605f401e40398072324a01ec42f11de027448040398e7606f418c88348003001401c80431db60004001803d00a6039406c915b00ca015c0018ba900be3bb202bc2a900063b647788057052a0a0c07c40658552073c6ad405f8a6211d409687a90f5a40bc3e6903309a202ec1b5881c80a700f4002803900863b6c0008079255201844e7907716e610448a080110af617642ef85e301da36942358a6d0ab20aa4029805f040601cc116873f06820c2c87a405fa95e3d7c49280a280a7000c0d28ed8807b479401cc039000200f405680132ab2011e0018d6a8073011c25e8003000200f4002807901ca036401c80f30a825414056920900a607344094053887e15047e9924100a6476c91683670bb620541a24039800600f400080d901ca1bfc2d98049025225340a380390e15011e000803d01b2011a02ec3170626060c63340538afe455c8c09241025210bc22b93371299011e0018d6b1e0e41f4ab4403d800a000403c803d00c241dc208843f01e6174c230403d8002000c01e806116e611cc00ac0151e0d00f600080ac80730964845400180f200142da8025016e1104964842f097e12dc00081b5008600dc20788130cc500de992860108f5000600285b5004a01e4220842f094600dc29892bd000a46dc01b80011bad00260128441016e273c467841100120c2418a818d2a8500de01b80050b6a009403c8441085e12dc8db8dd51dfa4f7c6b24037800a16d40128079088210bc25b84bf000a0094008d07716e615ec23d40098b6a009422080b7259247c483b4005800a004401b80390012000c06c803d1e56361c08d938a807b00e40028011006e19b4009c0031e01002601b80090026004402940398072000c0088eec806f00141588009007201740088037007a017c1e680d901ca507c4ad80470cb9017e0018d6111ce389202ec011007a000c068817d006e221201ec0370012004c03b80390022001415884b7028a00f43fc81e101b2039402e83cd00be04ac525405f9ffe150421f8f3d0ee64004286405d80063584775808b0492013e31b86d8807b00dc00980390012001415880d901ca00f41e6812b028a) (ReplayFast.packedGroup 6 0x840058001007a0144022805b005a00542a486ad1d921acc01c8ec0805b012400080150c9a1ab40178e131d8200b429b87b70f721afc7ba805880b7002c010805100024a6400a803d008a354402d8d6504d20474372852f01021eec3dc85151eea43b4884405b80024a646b68001002a4a643268d651aa204dc02d405180020084005803d008a0144000888b096200f400a929900ba35b42588001219a1eec28a863b0b5a3eb40d386dd2a8a357202ecec90c6616b412e8035023a069c49f8eb90dba5512022c0010042002c445801500ba011402f863b002d017e0108001001600546e040459d9218dc022405d8042002c2b880008097012401e851c808b005c764403d8a92110c03c8175097a4a8465c88870196564a00ac65127c1002e31e802100160054022803d00961484356862900fe3b22025c00121d2014201ec00b002a00f4022c3350c6e005e12886d8802b002c02480010042005400b851d004212f4221800102ea3f74005801500aa3ce41638045025e1c2a022c175056205842f440178c46011433486e50a5e005c34086230ec202aa00bc52f0c660cc4158816101b611d40d4953d089e21442d6802303021c2c0b58016808b188c1f9864f0a9643a4395868104821c2c1e287eb04b604842de84bb1f020804444403d801600040108443096215147e9805f00a1005600580010042012400a8443096215147e9805f0a39005622184b10a8a3f4c158816100aa00c406d805d089e0114209840920d6141c3bf93cc80170004075800b06a613d40108001007a097415c85ad002a12a201ec2b102c2037c12081e5051d002e1a984f50002008422184b10a8a3f4c02f94e705620584277803f007a1c2c7d08271023a02043dd851500160cbc291403d888612c42a28fd305620584a73803f21ca0f9c04b814d1f7241ac23b80c301c2018c7a18069004e0494aae8587042100860108f0500960194010806d00de00bc01e8ec480df00049de94ef1dfd01b60108dd880cb0084000804b00ca3604208888d275a3cca032c021009611046ec80011ad2410c9988efe8097008431e403380fa125a010c0330042012c76186ad0042012c000806f1ace1104019802100963b0c1348001111a01b4069806480df01f42fb404b806610ec5f8804a80db410c6304065808a41dc2088193137a285c50981e90205012e01980210972019499880011e723b042a7804b1d9201b40698e8680db1acc2928a28809719340008553009211040b080a900961472032c4b91aa200044468ec9088210445b9904308c211cc30e8ec10dca2ccca92885e8067375c03292d90066129421d802121a63702032c03306a6008483b8b730ada11cc6e0806504a2147a032c001111a3772019c0331bad0136128939680670d4c000804d1a2237541a984410002153c21d8001188e017c01880db0065017e432804a809b11042088ffb1ba90086000802100be0194220865122e22234231933129de01346c2406589ee0084998805f804200041a984410ca22234231805f1be2013635986e50c66131423a804d01da50049808c0480bf0d4c0008651004222348b8805f00c9019e7cb90a480bf11d406d805f1bb9019603f8d1c80bf088c599405d8ae6086412b8f5c8043000402e802122e24ef485f8d6480430ae402e90bf00be13d401084f7095a0004158816100ca1c2c0c784e90a4609bc8cd406584e20192010c03f178200041588161028201b4a209263286a49d401086470bf6439431986b30802019c24a826f0ae602145a98beb18020b5c3a98bb2804300040a0943524c651042568479000212dc0a08171007e0ac40b090e5194a1004010806f0c3a01ec29284a88043050425b82b102c2063c8d98021262223a486b40678c8e0ac40b0818f00ce1c2a036c071095a187428c806d00f713a425485730d6609bc01a81c3215a2cdc43987f310a6076405a80b080e312b4036806f800212dc0a0803f178213a4254826f0c661acc9e58b55010a2bc4200866b09d62f8c84980b507222e52036c001056205840c7870b095218cc033c5ad034d017e27a80010c9e121c385827100be13dc032d19b0a45017e2a8864f07e654841588161028206ec66280c3216a0384367405d80020d4c9de8dd4809701e4931918b0b76012a01cc52f0dca00e202dc2690c6e02043dd8515125a0a5482282c50dba0f1c87340578a4a426a026cbe5102a2f8a01cca2b102a28a2019cf591b2500b636e86ed07e100263728ffc800300040018e710012015c8ad802d000200cc9f58e568067002402b8001035a3942004c009000239ba004c02d0002015c0048e6b009a395c43d8f8d1ca209e401982190ae6398437681ee805b00b401c4057805a00040048d371b4e53bc735404f8c6e17e2026ca6f009d00b60da802d082200240268691005a1044220804d08c200240ce909710ce40e428c9141049201dc65c8b73234e323c08984ef20ee1a74239856d22e2000413f847b14da17fc02d805700ba134442f85151cde4474739405d8216045c742405b8012000473e8e5b1d02398c14a86b30fc62dfa02bcaaf1cba026c764404d805a41dc00480011cd6369c0268057146639ba02bd42310f1013601691710002395a01dc2eb10e9005e3728016802b18cc6de4009802a002403b803b0d76000435c804d00f5)) (q (ReplayFast.packedGroup 6 0x110405b85b50059006e0128553016e15242da8441085e06f42a7807300360044119963f0b1a0c6493a401b8b6a02dc01284410a9e15242a9842f00e604d40148037003500a6342838b0041006e01380250aa6152422080b70b6a01cc09a80290822153c2078015003605dc61d963f160a3fd40844027804a154c22080b70a9216d403981350822153c8a1806704f649d4010c2332c7d003e00380c9000e031c0078031000e009400085530a92153c2da80b70bca49dc22084110802324c49b90870e7619f4240802703660082013c8f100f2260c4688fdf11a9003e0188007004a00042a985490a9e02dc2da85e50afe49dc22088cf27e6019c13d8c9308021cec33e848100f2009c00c801f001e168c4784031800e16d401280b7088200042a485530bca00b664989370da5008e01289a9016e110493f905327c201dc2da86cd12723f5439a8053026a3f4409e822b04fa006c0158109002a049c011400b80160afa015c3b907c900a61c088ed02ed008e07b8176802b49d43d8801480432364080401586360c2c010400f82b201e421781070055002e37e8025088202dc2da876d0d7a05dc61d9462800f00040058077000e003c220888d00862d4487d94df1fa23bac011802d0052152400a80310e2a3bac6c88033007200ec374959e8077012c72640398e2a3bac76482371c3614bca6e40339ab236243088d2c806300047968d7b1dae0f3c06d86b32132259a014c0010016003c446802316a2537c38a80071dd643ec77f802900623b12016cb51005a3182018c0011e1a1ba429783cf2a7500b67c690fb20ee104481c81e9030900a65a8888d29be1c5487d844100ee21ec32891711e1a118c03381b30da63022011d401155e4c72007c63d000f002c0008007001e008c00a90748047008c005800f0002001ca6f80f516a243ec22081f718c2010c7e88029263a3e3c83a865108c60004446940127b2044c28c81b10366116c01680310dda0be45cc8a9109262e32018c001111a0254777402da80211cc74986ed09a2217c431802d0e8a18cc8c2402d9a9e02ac70740299f1a092487d844116a2537c0fb8c6100863f4444680770ada13c43358aaf098610bc83a85a70ca2019c23186d30a3206cc6048eef0dda03342e74023801e000400593290016003c000800729be03d487d844116a207dc630888d0046005411782371d722ef40788e8a8047002c0078001000e537c07a8b5121f611040fb8c6100863f444468023263a3e3c539847329ea5004014802d08c6194411782371d722ef4078402d800206cc22d8f0318121cec18c8f9701c500a63ee8d468047002c000800716a2003c63090fb0882537c0fb888d00ee2abc83a865100ce118c36981b318123c0a010c0e9036d003e003800b00022234220807710f601044369653271a3f44801824902261c546c880d3004200b40188977000200a49f092990c3a26bc4378f792402003c4d7887320f611d401181c70a5e34c2014c5ad08ea00cc31d802880673924252851b009d00c677786e50c7614bc01d9044805b3b2475c852f0c66008a010c71502260004010802d00624f8494c861d00660a5401c86b11afd00ce36c8d288063044c018803300730d2401e8829073100ce794816d01420d248ea8947111d00c67218e3d0dce0f3c29286b3177608ec5fa402d80023bbc711863b052a02845e68ee925321ac46af40218e2a3ae411b87a500422e92014c52f004500861a48e16800f002c00080070052052c0108077197200b4024803100520004005802d004258bc003814b00ee32e43858359006625dc7cf8602806700e429f40318e161144b1783590ece14e2014c00b29be0002010c00b00ee001c016844300024d6c0198b5102c60084000935b0e1600c406d8475052a18dc2b2402180024d6c385804900aa000406d802100a214e2010c70b00ee32e4021813d02ea43a464e8f8d162200843058355014a00a41e7830b027e2a5a019c00100164d6c0038077088600cc0b1804500024d6c43d870b0dda01dc65c962f06b2409c288404b84364102022c87b0c5100b6016800b000e0004158807d008a1c2c392873d0fae129c31b813904ce0004158807d004626bc297886f093e00f4874852c808b0004158807d26b6114c3c58637056500f614a950080674e940a5402d8016000401994df2c5e01dc0038cb906b243ec43d80f50e162d4422181f7072e0084016874b0a7e55ac090402d8f36074429c4007807a001c016804b007a001c016804500b210ec02480550f160132022c049017a11c2016c02d007a001c024800b271a1c2c02286070b2a11d402c8c65032d016630e863b033d011621d800b000e00f49c6870b005a011421d8049043618dc02640458c521294018804480a30d2408f9107111e105cade402d805a002a025c49527d61652022c5ad0a5100f600580011f1a09d45a8800700aa199201cc5390dda08d2010c6e70dda182a003c00b000200842fb843b005a129c252962f0a5a00f4019863700721e2c22982630ae6001c8814039887600f401c8032807b010c9af81210e1500e69c6870b135e0f5c437402d96a20002010c00b000220ac03e822b29be21ec38582b90dda00843a58494804310ec0908522801700b401c800b0042012c000402d805a376201cc00b0042000494c8d69005b) (q (ReplayFast.packedGroup 5 0x3b1a000c00b001a01240038009000a00040018013001e0042009c00700120004a218019001500462a787bd00363a82007c0070012195c0009443001615fc13b914d24fe0062006c00d000a000c6b58003000a002c0038009139e000494c800f1e023b1c750897f1e0d00360068005000635ac00080070822002432b93dd2886001400580031e023a84783825521c500360038009000a000c4e78d6a8017002c0248055001200140008003002a456c021808929be3f4411782a9001a0a54155400d9d223ae421b8e1c8017000c0028d6b001613140018001000a001c004907708222dcc94c83bf280203b439b8ddb29be43ec7c68da5226606cc2ef8c091e1d002e00380050002000c00592991a362d446be400b800600040028009000e004c2a78b511a3610445b983bf2802002a004c00501220044024800d003a000400393e10c3a010c043811316a23f4465e80050006036c00b8021003e002432c8e1d1d72120c748400988ea036c01184ab054e41ec42d80092582133a011ce0d0352393a00fc00d008600040038cbd1fa200749f0861d00222d4400b8021087e01dc43d81631b22007a010c4750092001400180750f521f3463282a71c49007e00280031c3a25dc75c401781b6012400280031c823bc42418eb110f6005c76c4011800e000400e929900210076006804300023dec1248fd1197a400c009800500063c1c00280030876186a009c005002500360028003001a3c2a00dc7651dd9006600280031e024cc4783400d801a42fc00a400d801a00460028046801b003c0038b7308e6000494c8005000600446f98f2b1e6200d409b800c8023001c00880010822005400d85530032117a00dc411000a19742308019886200140018bf11d8d005600280ac8023003c0038001000a000c15881610822546c94c8b7320ee1a742b6803f0cee53d4076847b18c24394387873708d208947aa806b06320f742af801f0e460054a84801108b21b8c79b4015844a0074a8d806b204a0c040f98249002a00643718f2f21c63cd200cc459163d0056a8d818900150046a8d950902e6187422c85e7215a002a007c00707560002005cdef00ae37da003c061000b000400385b5004a02dc220800500ee4f84829802300521792002c007001e0094220800100223dc400585b5004a110405b85e50af6001435e4011804a02dc2da85530d1d003e00380c9000e031c00380250002003c00d80190aa615242a78441016e16d4039840f0d320084008801480431dc401040158002001c2da80b7004a1104007854f0a92154c00d80190822009c0158073081e0054a7a963e8037006c0634029804a) (ReplayFast.packedGroup 0 0x3402480750f524224000800b001a00bc002800322fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33957 : (runProg 6 (evenMask 217) (s33957,get4 s33957 0) p33957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  intro h7 h8 h10 h21 h35 h36 h38 h44 h52 h71 h72 h74 h85 h98 h99 h102 h108 h116
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s33957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z938 27),(R (R Z4852 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u98 Z1752 98),Z5861,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2837,Z7308,Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3824,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1139,Z4963,Z1139,Z1139⟩,⟨(R (R Z2217 u99 99) u108 108),Z6318,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2942 121),Z7478,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4214 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1356 u74 74),Z5230,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2411,Z6678,Z2411,Z2411⟩,⟨Z3198,(R (R Z7785 u35 35) u99 99),Z3198,Z3198⟩⟩,⟨⟨(R Z774 u71 71),(R (R Z4761 u8 8) u72 72),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1535,Z5591,Z1535,Z1535⟩,⟨(R u98 Z2587 98),Z6875,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1021,(R (R Z4879 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z5996 u35 35) u99 99),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2861,(R (R Z7344 u35 35) u99 99),Z2861,Z2861⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3883,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1181,Z5021,Z1181,Z1181⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6394,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2982 121),(R (R Z7537 u35 35) u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4458,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1391 91),(R Z5377 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,Z6767,Z2439,Z2439⟩,⟨Z3233,Z7816,Z3233,Z3233⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4786 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1552,Z5691,Z1552,Z1552⟩,⟨(R u52 Z2662 52),Z6932,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4903 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1987 101),(R (R Z6065 u35 35) u99 99),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u52 Z2877 52),Z7386,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4006 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1222 u8 8),Z5066,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2322 101),(R (R Z6497 u35 35) u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3106 57),(R (R Z7654 u35 35) u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z701,Z4711,Z701,Z701⟩,⟨(R u91 Z1429 91),(R Z5465 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2463,Z6795,Z2463,Z2463⟩,Z3264⟩,⟨⟨Z830,(R (R Z4805 u8 8) u72 72),Z830,Z830⟩,⟨(R u91 Z1596 91),(R Z5765 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2753,(R (R Z6973 u35 35) u99 99),Z2753,Z2753⟩,Z3384⟩⟩,⟨⟨⟨Z175,Z3749,Z175,Z175⟩,⟨Z1107,Z4926,Z1107,Z1107⟩,⟨(R (R Z2060 u72 72) u102 102),Z6246,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2909,(R (R Z7435 u35 35) u99 99),Z2909,Z2909⟩⟩,⟨⟨Z608,Z4067,Z608,Z608⟩,⟨(R Z1251 u72 72),(R Z5152 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2371,(R (R Z6591 u35 35) u99 99),Z2371,Z2371⟩,⟨Z3168,Z7681,Z3168,Z3168⟩⟩,⟨⟨Z728,(R (R Z4744 u8 8) u72 72),Z728,Z728⟩,⟨Z1504,Z5538,Z1504,Z1504⟩,⟨(R u121 Z2519 121),Z6837,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3281⟩,⟨⟨Z914,(R (R Z4823 u8 8) u72 72),Z914,Z914⟩,⟨Z1642,Z5799,Z1642,Z1642⟩,⟨Z2794,Z7013,Z2794,Z2794⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),(R (R Z4857 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5871,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2841,Z7315,Z2841,Z2841⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3841,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1143 u85 85),Z4979,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2224 44),Z6338,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2947 57),Z7504,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z665,Z4246,Z665,Z665⟩,⟨(R u91 Z1378 91),Z5295,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,Z6715,Z2418,Z2418⟩,⟨Z3202,(R (R Z7790 u35 35) u99 99),Z3202,Z3202⟩⟩,⟨⟨Z778,(R (R Z4767 u8 8) u72 72),Z778,Z778⟩,⟨Z1540,Z5604,Z1540,Z1540⟩,⟨(R (R Z2641 u99 99) u116 116),Z6882,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3598,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R (R Z4886 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1901 101),Z6010,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2865 52),(R (R Z7364 u35 35) u99 99),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3891,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5027,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 Z2284 37),(R (R Z6460 u35 35) u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7543,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4538,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1397 27),Z5404,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2443,Z6773,Z2443,Z2443⟩,⟨Z3240,Z7836,Z3240,Z3240⟩⟩,⟨⟨Z807,(R (R Z4791 u8 8) u72 72),Z807,Z807⟩,⟨(R u27 Z1564 27),(R Z5714 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2703 37),Z6938,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1095,Z4908,Z1095,Z1095⟩,⟨(R (R Z2032 u36 36) u38 38),Z6070,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2888,Z7391,Z2888,Z2888⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4022 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1229,Z5083,Z1229,Z1229⟩,⟨(R Z2351 u38 38),Z6514,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3132 121),(R (R Z7659 u35 35) u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z711,Z4727,Z711,Z711⟩,⟨(R u21 Z1455 21),Z5474,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2470,Z6801,Z2470,Z2470⟩,Z3269⟩,⟨⟨(R Z878 u85 85),(R (R Z4809 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1614,(R Z5774 u36 36),Z1614,Z1614⟩,⟨(R Z2774 u38 38),Z6979,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3390⟩⟩,⟨⟨⟨Z187,Z3763,Z187,Z187⟩,⟨Z1111,Z4934,Z1111,Z1111⟩,⟨(R u121 Z2096 121),Z6262,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2930 121),(R (R Z7453 u35 35) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4114,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5176,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2379 u102 102),(R (R Z6598 u35 35) u99 99),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3174,(R (R Z7700 u35 35) u99 99),Z3174,Z3174⟩⟩,⟨⟨(R u7 Z735 7),(R (R Z4749 u8 8) u72 72),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1510,(R Z5545 u36 36),Z1510,Z1510⟩,⟨(R u121 Z2532 121),(R (R Z6853 u35 35) u99 99),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3285⟩,⟨⟨Z922,(R (R Z4827 u8 8) u72 72),Z922,Z922⟩,⟨Z1647,Z5820,Z1647,Z1647⟩,⟨(R Z2803 u102 102),Z7025,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3551,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,(R (R (R Z4862 u8 8) u36 36) u72 72),Z985,Z985⟩,⟨(R u98 Z1857 98),Z5968,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2853,Z7332,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z318 7),Z3868,(R u7 Z318 7),(R u7 Z318 7)⟩,⟨Z1147,Z4989,Z1147,Z1147⟩,⟨(R u44 Z2230 44),Z6354,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2974 121),Z7510,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z670,Z4350,Z670,Z670⟩,⟨(R u91 Z1382 91),Z5334,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2431,(R (R Z6722 u35 35) u99 99),Z2431,Z2431⟩,⟨Z3206,Z7803,Z3206,Z3206⟩⟩,⟨⟨Z784,(R (R Z4773 u8 8) u72 72),Z784,Z784⟩,⟨Z1544,Z5635,Z1544,Z1544⟩,⟨(R u52 Z2648 52),Z6921,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3312⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3613,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1039 u116 116),(R (R Z4891 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1958,Z6028,Z1958,Z1958⟩,⟨Z2869,(R (R Z7369 u35 35) u99 99),Z2869,Z2869⟩⟩,⟨⟨(R u10 Z471 10),(R (R Z3978 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1201,Z5034,Z1201,Z1201⟩,⟨(R u101 Z2304 101),Z6464,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7555,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨Z686,(R Z4578 u36 36),Z686,Z686⟩,⟨(R u91 Z1421 91),Z5412,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2448 44),Z6778,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3251,Z7846,Z3251,Z3251⟩⟩,⟨⟨Z816,(R (R Z4795 u8 8) u72 72),Z816,Z816⟩,⟨(R u27 Z1572 27),Z5737,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6945,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1099 21),Z4913,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2036 u8 8) u36 36),Z6082,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2895,(R (R Z7402 u35 35) u99 99),Z2895,Z2895⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4034 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1236,Z5095,Z1236,Z1236⟩,⟨(R Z2355 u38 38),(R (R Z6571 u35 35) u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3142 121),Z7665,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4735 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1483,Z5493,Z1483,Z1483⟩,⟨Z2477,(R (R Z6820 u35 35) u99 99),Z2477,Z2477⟩,Z3273⟩,⟨⟨Z901,(R (R Z4813 u8 8) u72 72),Z901,Z901⟩,⟨Z1622,(R Z5780 u36 36),Z1622,Z1622⟩,⟨(R Z2779 u38 38),Z6990,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3417⟩⟩,⟨⟨⟨Z191,Z3811,Z191,Z191⟩,⟨Z1115,Z4947,Z1115,Z1115⟩,⟨(R Z2112 u97 97),Z6282,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2934 121),(R (R Z7459 u35 35) u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z621,Z4154,Z621,Z621⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5187,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2388,Z6612,Z2388,Z2388⟩,⟨Z3181,Z7721,Z3181,Z3181⟩⟩,⟨⟨Z751,(R (R Z4753 u8 8) u72 72),Z751,Z751⟩,⟨Z1524,Z5569,Z1524,Z1524⟩,⟨(R u52 Z2552 52),Z6858,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3293⟩,⟨⟨Z927,(R (R Z4835 u8 8) u72 72),Z927,Z927⟩,⟨Z1651,Z5848,Z1651,Z1651⟩,⟨Z2811,Z7030,Z2811,Z2811⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z1005 52),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1880 37),Z5982,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2857,Z7338,Z2857,Z2857⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3879,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u7 Z1158 7),(R Z5013 u36 36),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u44 Z2239 44),Z6370,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2978 121),(R (R Z7531 u35 35) u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z674,Z4394,Z674,Z674⟩,⟨(R u91 Z1387 91),Z5366,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2435,Z6728,Z2435,Z2435⟩,⟨Z3210,Z7809,Z3210,Z3210⟩⟩,⟨⟨Z796,(R (R Z4782 u8 8) u72 72),Z796,Z796⟩,⟨Z1548,Z5650,Z1548,Z1548⟩,⟨(R u52 Z2654 52),Z6927,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3316⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3620,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u21 Z1051 21),(R (R Z4899 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1972 37),Z6044,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2873,Z7375,Z2873,Z2873⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z3994 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1208,Z5052,Z1208,Z1208⟩,⟨(R u101 Z2313 101),Z6486,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3100 u116 116),(R (R Z7634 u35 35) u99 99),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u10 Z690 10),Z4662,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1425 91),Z5430,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2452 44),Z6785,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3259⟩,⟨⟨(R Z825 u72 72),(R (R Z4800 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1586 91),Z5749,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2734 101),Z6953,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3743,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1103 21),Z4922,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2045,Z6098,Z2045,Z2045⟩,⟨Z2905,Z7426,Z2905,Z2905⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4046 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1245,Z5124,Z1245,Z1245⟩,⟨Z2361,(R (R Z6582 u35 35) u99 99),Z2361,Z2361⟩,⟨(R u121 Z3150 121),Z7676,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4739 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1498 u85 85),Z5519,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2484 u108 108),Z6826,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3277⟩,⟨⟨Z908,(R (R Z4819 u8 8) u72 72),Z908,Z908⟩,⟨Z1631,(R Z5787 u36 36),Z1631,Z1631⟩,⟨Z2786,(R (R Z7006 u35 35) u99 99),Z2786,Z2786⟩,Z3443⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3817,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1135,Z4957,Z1135,Z1135⟩,⟨(R u98 Z2160 98),Z6306,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2938 121),Z7467,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4194,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u10 Z1324 10),Z5191,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2401,Z6626,Z2401,Z2401⟩,⟨Z3193,(R (R Z7774 u35 35) u99 99),Z3193,Z3193⟩⟩,⟨⟨Z760,(R (R Z4757 u8 8) u72 72),Z760,Z760⟩,⟨Z1529,Z5580,Z1529,Z1529⟩,⟨(R u98 Z2577 98),Z6869,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3299⟩,⟨⟨Z933,(R (R Z4845 u8 8) u72 72),Z933,Z933⟩,⟨Z1655,Z5853,Z1655,Z1655⟩,⟨Z2829,Z7296,Z2829,Z2829⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z964 91),(R (R Z4853 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 Z1753 98),Z5863,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2838,(R (R Z7311 u35 35) u99 99),Z2838,Z2838⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3825,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1140,Z4964,Z1140,Z1140⟩,⟨(R Z2219 u108 108),Z6326,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2943 121),Z7486,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z645,Z4222,Z645,Z645⟩,⟨(R Z1357 u74 74),Z5231,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2414,Z6686,Z2414,Z2414⟩,⟨Z3199,(R (R Z7786 u35 35) u99 99),Z3199,Z3199⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4764 u8 8) u72 72),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1536,Z5594,Z1536,Z1536⟩,⟨(R Z2589 u116 116),Z6876,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1026,(R (R Z4883 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1895 101),Z5998,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2862,Z7347,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z417 1),Z3885,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1183,Z5022,Z1183,Z1183⟩,⟨Z2276,Z6398,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7538 u35 35) u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z679,Z4498,Z679,Z679⟩,⟨(R u91 Z1392 91),(R Z5378 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2440 44),Z6768,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3234,Z7817,Z3234,Z3234⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4787 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1554 27),Z5703,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2665 52),Z6934,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3326⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3670,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4904,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1998 101),(R (R Z6066 u35 35) u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u52 Z2878 52),Z7387,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1224 u8 8),Z5074,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2325,(R (R Z6498 u35 35) u99 99),Z2325,Z2325⟩,⟨(R u57 Z3112 57),(R (R Z7655 u35 35) u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z705,Z4714,Z705,Z705⟩,⟨(R u91 Z1430 91),(R Z5466 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2464,(R (R Z6797 u35 35) u99 99),Z2464,Z2464⟩,Z3265⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4806 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1597 91),(R Z5771 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2755,Z6974,Z2755,Z2755⟩,Z3385⟩⟩,⟨⟨⟨Z176,Z3750,Z176,Z176⟩,⟨Z1108,Z4928,Z1108,Z1108⟩,⟨(R (R Z2061 u72 72) u102 102),Z6248,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨(R Z2910 u116 116),Z7438,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R Z612 u74 74),Z4078,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1252 u72 72),(R Z5154 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2374,(R (R Z6592 u35 35) u99 99),Z2374,Z2374⟩,⟨Z3169,Z7685,Z3169,Z3169⟩⟩,⟨⟨(R u7 Z729 7),(R (R Z4745 u8 8) u72 72),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1506,Z5540,Z1506,Z1506⟩,⟨(R u121 Z2523 121),(R (R Z6848 u35 35) u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3282⟩,⟨⟨Z916,(R (R Z4824 u8 8) u72 72),Z916,Z916⟩,⟨Z1643,Z5811,Z1643,Z1643⟩,⟨Z2797,Z7014,Z2797,Z2797⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3547,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z973 91),(R (R Z4858 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5954,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2842,Z7317,Z2842,Z2842⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3854,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1144 u85 85),(R Z4981 u36 36),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2226 44),Z6340,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2950 57),Z7506,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z666,Z4250,Z666,Z666⟩,⟨(R u91 Z1379 91),Z5316,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2427,Z6716,Z2427,Z2427⟩,⟨Z3203,(R (R Z7794 u35 35) u99 99),Z3203,Z3203⟩⟩,⟨⟨Z780,(R (R Z4769 u8 8) u72 72),Z780,Z780⟩,⟨Z1541,(R Z5614 u36 36),Z1541,Z1541⟩,⟨(R Z2642 u116 116),Z6883,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3309⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3599,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1036,(R (R Z4887 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1902 101),Z6018,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u52 Z2866 52),(R (R Z7365 u35 35) u99 99),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3895 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5028,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z2285 37),Z6461,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7544,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4542,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1398 27),Z5405,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2444,Z6774,Z2444,Z2444⟩,⟨Z3245,Z7840,Z3245,Z3245⟩⟩,⟨⟨Z809,(R (R Z4792 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1565 27),Z5734,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2708 37),Z6940,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3692,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u21 Z1096 21),Z4910,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6072,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2889,Z7395,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4023 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1231,Z5085,Z1231,Z1231⟩,⟨Z2352,Z6522,Z2352,Z2352⟩,⟨(R u121 Z3136 121),Z7661,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z712,Z4730,Z712,Z712⟩,⟨(R u21 Z1467 21),Z5478,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2471,Z6803,Z2471,Z2471⟩,Z3270⟩,⟨⟨Z883,(R (R Z4810 u8 8) u72 72),Z883,Z883⟩,⟨Z1618,(R Z5775 u36 36),Z1618,Z1618⟩,⟨(R Z2776 u38 38),Z6981,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3412⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3794,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1112,Z4935,Z1112,Z1112⟩,⟨(R u121 Z2100 121),Z6264,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),(R (R Z7455 u35 35) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4115,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5178,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2380 u102 102),(R (R Z6600 u35 35) u99 99),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3175,(R (R Z7702 u35 35) u99 99),Z3175,Z3175⟩⟩,⟨⟨(R u7 Z738 7),(R (R Z4750 u8 8) u72 72),(R u7 Z738 7),(R u7 Z738 7)⟩,⟨Z1513,(R Z5546 u36 36),Z1513,Z1513⟩,⟨(R Z2537 u97 97),(R (R Z6854 u35 35) u99 99),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3289⟩,⟨⟨Z924,(R (R Z4831 u8 8) u72 72),Z924,Z924⟩,⟨Z1648,Z5840,Z1648,Z1648⟩,⟨(R Z2804 u102 102),Z7026,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R (R (R Z4863 u8 8) u36 36) u72 72),Z989,Z989⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),Z5970,(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2854,(R (R Z7334 u35 35) u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z320 7),Z3873,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1148,Z5005,Z1148,Z1148⟩,⟨(R u44 Z2233 44),Z6358,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2975 121),(R (R Z7513 u35 35) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z671,Z4354,Z671,Z671⟩,⟨(R u91 Z1383 91),Z5337,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2432,Z6723,Z2432,Z2432⟩,⟨Z3207,Z7805,Z3207,Z3207⟩⟩,⟨⟨Z787,(R (R Z4777 u8 8) u72 72),Z787,Z787⟩,⟨Z1545,Z5636,Z1545,Z1545⟩,⟨(R u52 Z2649 52),(R (R Z6923 u35 35) u99 99),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1040 u116 116),(R (R Z4892 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1960 37),Z6038,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u52 Z2870 52),Z7371,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z3982 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1202,Z5035,Z1202,Z1202⟩,⟨(R u101 Z2307 101),Z6470,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7556,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z687,Z4622,Z687,Z687⟩,⟨(R u91 Z1422 91),Z5420,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2449,Z6779,Z2449,Z2449⟩,⟨Z3252,Z7847,Z3252,Z3252⟩⟩,⟨⟨Z819,(R (R Z4796 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1580 91),Z5740,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6947,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3727,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R u21 Z1100 21),Z4914,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6090,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2899,Z7406,Z2899,Z2899⟩⟩,⟨⟨Z560,(R (R Z4035 u8 8) u72 72),Z560,Z560⟩,⟨Z1238,Z5102,Z1238,Z1238⟩,⟨Z2356,(R (R Z6572 u35 35) u99 99),Z2356,Z2356⟩,⟨(R u121 Z3143 121),Z7666,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4736 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1494 u85 85),Z5496,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2481,Z6821,Z2481,Z2481⟩,Z3274⟩,⟨⟨Z904,(R (R Z4814 u8 8) u72 72),Z904,Z904⟩,⟨Z1626,(R Z5783 u36 36),Z1626,Z1626⟩,⟨Z2780,(R (R Z7001 u35 35) u99 99),Z2780,Z2780⟩,Z3418⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3813,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1132,Z4949,Z1132,Z1132⟩,⟨Z2117,Z6290,Z2117,Z2117⟩,⟨(R u121 Z2935 121),(R (R Z7460 u35 35) u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z622,Z4158,Z622,Z622⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5188,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2389,Z6618,Z2389,Z2389⟩,⟨Z3187,(R (R Z7770 u35 35) u99 99),Z3187,Z3187⟩⟩,⟨⟨Z753,(R (R Z4754 u8 8) u72 72),Z753,Z753⟩,⟨Z1526,Z5572,Z1526,Z1526⟩,⟨(R u52 Z2554 52),Z6860,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3294⟩,⟨⟨Z930,(R (R Z4836 u8 8) u72 72),Z930,Z930⟩,⟨Z1652,Z5849,Z1652,Z1652⟩,⟨Z2813,Z7034,Z2813,Z2813⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z1008 52),(R (R Z4869 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1882 37),Z5984,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2858,Z7340,Z2858,Z2858⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3880,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z5014 u36 36),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u44 Z2242 44),Z6378,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2979 121),(R (R Z7533 u35 35) u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z675,Z4411,Z675,Z675⟩,⟨(R u91 Z1388 91),Z5367,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2436 44),Z6729,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3211,Z7810,Z3211,Z3211⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4783 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1549,Z5656,Z1549,Z1549⟩,⟨(R u52 Z2656 52),Z6929,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1057 21),(R (R Z4900 u8 8) u72 72),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z6046,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2874,Z7376,Z2874,Z2874⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z3998 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1210,Z5054,Z1210,Z1210⟩,⟨(R u101 Z2316 101),Z6489,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3101 u108 108),Z7640,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z691,Z4666,Z691,Z691⟩,⟨(R u91 Z1426 91),Z5436,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2453 44),Z6787,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3260⟩,⟨⟨(R Z827 u72 72),(R (R Z4802 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1590 91),Z5750,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2738 101),Z6954,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3745,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1104 21),Z4923,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2054,Z6100,Z2054,Z2054⟩,⟨(R Z2906 u116 116),Z7428,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4050,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1248 u72 72),Z5141,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2362,(R (R Z6584 u35 35) u99 99),Z2362,Z2362⟩,⟨Z3155,Z7677,Z3155,Z3155⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4740 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1499 u85 85),Z5521,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2486 u108 108),Z6827,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3278⟩,⟨⟨Z909,(R (R Z4820 u8 8) u72 72),Z909,Z909⟩,⟨Z1635,Z5789,Z1635,Z1635⟩,⟨Z2788,(R (R Z7007 u35 35) u99 99),Z2788,Z2788⟩,Z3445⟩⟩,⟨⟨⟨Z247,Z3818,Z247,Z247⟩,⟨Z1136,Z4959,Z1136,Z1136⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6313 u35 35) u99 99),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2939 121),Z7474,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4198,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1329,Z5192,Z1329,Z1329⟩,⟨Z2404,Z6654,Z2404,Z2404⟩,⟨Z3194,(R (R Z7775 u35 35) u99 99),Z3194,Z3194⟩⟩,⟨⟨(R Z771 u71 71),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1530,Z5581,Z1530,Z1530⟩,⟨(R u98 Z2584 98),Z6871,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3300⟩,⟨⟨Z934,(R (R Z4846 u8 8) u72 72),Z934,Z934⟩,⟨Z1656,Z5854,Z1656,Z1656⟩,⟨Z2830,(R (R Z7298 u35 35) u99 99),Z2830,Z2830⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z967 91),(R (R Z4855 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1754 98),Z5869,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2839,Z7312,Z2839,Z2839⟩⟩,⟨⟨(R Z294 u72 72),Z3835,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1141,Z4965,Z1141,Z1141⟩,⟨(R (R Z2220 u99 99) u108 108),Z6330,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2944 121),Z7487,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z647,Z4226,Z647,Z647⟩,⟨(R Z1358 u74 74),Z5234,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2415,Z6702,Z2415,Z2415⟩,⟨Z3200,(R (R Z7788 u35 35) u99 99),Z3200,Z3200⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4765 u8 8) u72 72),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1538,Z5596,Z1538,Z1538⟩,⟨(R u52 Z2595 52),Z6877,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R (R Z4884 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1896 101),Z6000,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2863,Z7351,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z424 1),Z3886,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5025,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z2278 37),Z6450,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7540,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z680,Z4502,Z680,Z680⟩,⟨(R u91 Z1393 91),(R Z5379 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2441 44),(R (R Z6770 u35 35) u99 99),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3236,Z7834,Z3236,Z3236⟩⟩,⟨⟨Z804,(R (R Z4788 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1558 27),Z5705,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6935,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3339⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3689,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4906,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z2009 u71 71) u99 99),(R (R Z6067 u35 35) u99 99),(R (R Z2009 u71 71) u99 99),(R (R Z2009 u71 71) u99 99)⟩,⟨Z2879,Z7389,Z2879,Z2879⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4014 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1225 u8 8),(R Z5078 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2329,(R (R Z6499 u35 35) u99 99),Z2329,Z2329⟩,⟨(R u57 Z3117 57),(R (R Z7657 u35 35) u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z706,Z4722,Z706,Z706⟩,⟨Z1446,(R Z5469 u36 36),Z1446,Z1446⟩,⟨Z2465,Z6798,Z2465,Z2465⟩,Z3266⟩,⟨⟨(R u65 Z859 65),(R (R Z4807 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),(R Z5772 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2764,Z6976,Z2764,Z2764⟩,Z3386⟩⟩,⟨⟨⟨Z177,Z3756,Z177,Z177⟩,⟨Z1109,Z4929,Z1109,Z1109⟩,⟨(R (R Z2063 u72 72) u102 102),Z6250,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R Z2911 u116 116),Z7441,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4082 u36 36),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1253 u72 72),Z5174,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2376 u102 102),(R (R Z6594 u35 35) u99 99),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3172,(R (R Z7697 u35 35) u99 99),Z3172,Z3172⟩⟩,⟨⟨(R u7 Z732 7),(R (R Z4747 u8 8) u72 72),(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1507,(R Z5543 u36 36),Z1507,Z1507⟩,⟨(R u121 Z2525 121),(R (R Z6850 u35 35) u99 99),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3283⟩,⟨⟨Z920,(R (R Z4825 u8 8) u72 72),Z920,Z920⟩,⟨Z1644,Z5812,Z1644,Z1644⟩,⟨(R Z2800 u102 102),Z7015,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3548,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z977 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5956,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2847,Z7318,Z2847,Z2847⟩⟩,⟨⟨(R Z298 u102 102),Z3861,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1145 u85 85),Z4982,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2227 44),Z6342,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2953 57),Z7507,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z668,Z4314,Z668,Z668⟩,⟨(R u91 Z1380 91),Z5327,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2429,Z6717,Z2429,Z2429⟩,⟨Z3204,(R (R Z7795 u35 35) u99 99),Z3204,Z3204⟩⟩,⟨⟨Z781,(R (R Z4770 u8 8) u72 72),Z781,Z781⟩,⟨Z1542,Z5630,Z1542,Z1542⟩,⟨(R (R Z2644 u99 99) u116 116),Z6917,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3310⟩⟩,⟨⟨⟨Z35,Z3602,Z35,Z35⟩,⟨(R Z1037 u116 116),(R (R Z4888 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1903 101),Z6022,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2867,(R (R Z7367 u35 35) u99 99),Z2867,Z2867⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z3974 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1199 u71 71),Z5029,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z2291 37),Z6462,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7552,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4546,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1399 27),Z5408,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2446 44),Z6776,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3246,Z7841,Z3246,Z3246⟩⟩,⟨⟨Z813,(R (R Z4793 u8 8) u72 72),Z813,Z813⟩,⟨(R u27 Z1566 27),Z5735,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6941,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3694,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u21 Z1097 21),(R Z4911 u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6078,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2893,Z7396,Z2893,Z2893⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4026 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1232,Z5089,Z1232,Z1232⟩,⟨(R Z2353 u38 38),(R (R Z6569 u35 35) u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3137 121),Z7662,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z713,(R (R Z4733 u8 8) u72 72),Z713,Z713⟩,⟨Z1470,Z5490,Z1470,Z1470⟩,⟨Z2475,Z6804,Z2475,Z2475⟩,Z3271⟩,⟨⟨Z896,(R (R Z4811 u8 8) u72 72),Z896,Z896⟩,⟨Z1620,(R Z5776 u36 36),Z1620,Z1620⟩,⟨(R Z2777 u38 38),(R (R Z6983 u35 35) u99 99),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3413⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3799,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1113,Z4938,Z1113,Z1113⟩,⟨(R u121 Z2102 121),Z6270,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),(R (R Z7456 u35 35) u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4146,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5180,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2381 u102 102),Z6606,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3178,(R (R Z7703 u35 35) u99 99),Z3178,Z3178⟩⟩,⟨⟨(R u7 Z739 7),(R (R Z4751 u8 8) u72 72),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1515,(R Z5548 u36 36),Z1515,Z1515⟩,⟨Z2541,(R (R Z6855 u35 35) u99 99),Z2541,Z2541⟩,Z3291⟩,⟨⟨Z925,(R (R Z4832 u8 8) u72 72),Z925,Z925⟩,⟨Z1649,Z5841,Z1649,Z1649⟩,⟨(R Z2805 u102 102),Z7028,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3564,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1001,(R (R (R Z4864 u8 8) u36 36) u72 72),Z1001,Z1001⟩,⟨(R u37 Z1878 37),Z5972,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2855,Z7335,Z2855,Z2855⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3874,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z5009,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u44 Z2235 44),(R (R Z6366 u35 35) u99 99),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2976 121),Z7516,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4358,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1384 91),Z5338,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2433,Z6725,Z2433,Z2433⟩,⟨Z3208,Z7806,Z3208,Z3208⟩⟩,⟨⟨Z789,(R (R Z4780 u8 8) u72 72),Z789,Z789⟩,⟨Z1546,Z5647,Z1546,Z1546⟩,⟨(R u52 Z2651 52),Z6924,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3314⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3615,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1041 u116 116),(R (R Z4895 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1961 37),Z6040,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u52 Z2871 52),Z7372,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u10 Z478 10),(R (R Z3986 u8 8) u72 72),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1203,Z5039,Z1203,Z1203⟩,⟨(R u101 Z2310 101),Z6476,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7559,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨(R u10 Z688 10),Z4646,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1423 91),(R Z5421 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2450,Z6781,Z2450,Z2450⟩,⟨Z3257,Z7848,Z3257,Z3257⟩⟩,⟨⟨Z822,(R (R Z4797 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1584 91),Z5747,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2729 101),(R (R Z6950 u35 35) u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3373⟩⟩,⟨⟨⟨Z141,Z3729,Z141,Z141⟩,⟨(R u21 Z1101 21),Z4918,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2042,Z6094,Z2042,Z2042⟩,⟨Z2900,Z7408,Z2900,Z2900⟩⟩,⟨⟨Z565,(R (R Z4038 u8 8) u72 72),Z565,Z565⟩,⟨Z1240,Z5104,Z1240,Z1240⟩,⟨Z2358,(R (R Z6577 u35 35) u99 99),Z2358,Z2358⟩,⟨(R u121 Z3144 121),Z7673,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4737 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1495 u85 85),Z5503,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2482 u108 108),Z6823,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3275⟩,⟨⟨Z905,(R (R Z4815 u8 8) u72 72),Z905,Z905⟩,⟨Z1628,(R Z5785 u36 36),Z1628,Z1628⟩,⟨Z2783,(R (R Z7003 u35 35) u99 99),Z2783,Z2783⟩,Z3420⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3814,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1133,Z4951,Z1133,Z1133⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6294,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2936 121),Z7462,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z628,Z4178,Z628,Z628⟩,⟨Z1307,Z5189,Z1307,Z1307⟩,⟨Z2392,Z6622,Z2392,Z2392⟩,⟨Z3188,(R (R Z7771 u35 35) u99 99),Z3188,Z3188⟩⟩,⟨⟨Z754,(R (R Z4755 u8 8) u72 72),Z754,Z754⟩,⟨Z1527,Z5574,Z1527,Z1527⟩,⟨(R u98 Z2573 98),Z6861,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3297⟩,⟨⟨Z931,(R (R Z4838 u8 8) u72 72),Z931,Z931⟩,⟨Z1653,Z5850,Z1653,Z1653⟩,⟨Z2824,Z7035,Z2824,Z2824⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,(R (R Z4872 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 Z1883 37),Z5986,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2859,Z7341,Z2859,Z2859⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3881,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R Z5018 u36 36),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6382,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2980 121),(R (R Z7534 u35 35) u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4430 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1389 91),Z5369,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2437,Z6730,Z2437,Z2437⟩,⟨Z3219,Z7811,Z3219,Z3219⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4784 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1550,Z5659,Z1550,Z1550⟩,⟨(R u52 Z2658 52),Z6930,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1060 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6054,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2875,Z7383,Z2875,Z2875⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z4002 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1212,Z5055,Z1212,Z1212⟩,⟨(R u101 Z2317 101),Z6491,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7642,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z699,Z4670,Z699,Z699⟩,⟨(R u91 Z1427 91),Z5439,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2454 44),Z6790,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3262⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1591 91),Z5751,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2740 101),Z6956,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3380⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3746,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u21 Z1105 21),Z4924,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2058 u102 102),Z6234,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R Z2907 u116 116),Z7431,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u44 Z583 44),Z4054,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1249,Z5144,Z1249,Z1249⟩,⟨Z2367,(R (R Z6589 u35 35) u99 99),Z2367,Z2367⟩,⟨Z3158,Z7679,Z3158,Z3158⟩⟩,⟨⟨Z724,(R (R (R Z4741 u8 8) u36 36) u72 72),Z724,Z724⟩,⟨Z1500,Z5530,Z1500,Z1500⟩,⟨(R Z2487 u108 108),(R (R Z6830 u35 35) u99 99),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3279⟩,⟨⟨Z910,(R (R Z4821 u8 8) u72 72),Z910,Z910⟩,⟨Z1640,Z5793,Z1640,Z1640⟩,⟨Z2790,(R (R Z7008 u35 35) u99 99),Z2790,Z2790⟩,Z3446⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3820,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1137,Z4960,Z1137,Z1137⟩,⟨Z2170,(R (R Z6314 u35 35) u99 99),Z2170,Z2170⟩,⟨(R u121 Z2940 121),Z7476,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4206,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1344,Z5194,Z1344,Z1344⟩,⟨Z2406,Z6662,Z2406,Z2406⟩,⟨Z3195,(R (R Z7782 u35 35) u99 99),Z3195,Z3195⟩⟩,⟨⟨(R Z772 u71 71),(R (R Z4759 u8 8) u72 72),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1533,Z5582,Z1533,Z1533⟩,⟨Z2585,Z6872,Z2585,Z2585⟩,Z3301⟩,⟨⟨Z935,(R (R Z4847 u8 8) u72 72),Z935,Z935⟩,⟨Z1657,Z5857,Z1657,Z1657⟩,⟨Z2834,Z7299,Z2834,Z2834⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z970 91),(R (R Z4856 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5870,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2840,Z7314,Z2840,Z2840⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3837,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1142 u85 85),Z4968,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6332,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2945 121),(R (R Z7503 u35 35) u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z651,Z4242,Z651,Z651⟩,⟨(R u27 Z1377 27),Z5235,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2416,Z6706,Z2416,Z2416⟩,⟨Z3201,(R (R Z7789 u35 35) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z777,(R (R Z4766 u8 8) u72 72),Z777,Z777⟩,⟨Z1539,Z5601,Z1539,Z1539⟩,⟨Z2633,Z6881,Z2633,Z2633⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1029,(R (R Z4885 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1897 101),Z6006,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u52 Z2864 52),(R (R Z7362 u35 35) u99 99),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3888,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1196 u85 85),Z5026,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2281 37),(R (R Z6458 u35 35) u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7541,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z681,Z4526,Z681,Z681⟩,⟨(R u27 Z1395 27),Z5403,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2442 44),Z6771,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3239,Z7835,Z3239,Z3239⟩⟩,⟨⟨Z806,(R (R (R Z4789 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨(R u27 Z1560 27),(R Z5713 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2700,(R (R Z6937 u35 35) u99 99),Z2700,Z2700⟩,Z3351⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4907,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2011,(R (R Z6068 u35 35) u99 99),Z2011,Z2011⟩,⟨Z2887,Z7390,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4018 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1227 u8 8),Z5082,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2350 u38 38),(R (R Z6500 u35 35) u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3118 57),(R (R Z7658 u35 35) u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z707,Z4726,Z707,Z707⟩,⟨Z1447,(R Z5470 u36 36),Z1447,Z1447⟩,⟨Z2469,Z6800,Z2469,Z2469⟩,Z3268⟩,⟨⟨(R u65 Z866 65),(R (R Z4808 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,(R Z5773 u36 36),Z1606,Z1606⟩,⟨Z2768,Z6977,Z2768,Z2768⟩,Z3388⟩⟩,⟨⟨⟨Z181,Z3757,Z181,Z181⟩,⟨Z1110,Z4930,Z1110,Z1110⟩,⟨(R u121 Z2093 121),(R (R Z6258 u35 35) u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),Z7442,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4094,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5175,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2377 u102 102),(R (R Z6596 u35 35) u99 99),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3173,(R (R Z7699 u35 35) u99 99),Z3173,Z3173⟩⟩,⟨⟨(R u7 Z733 7),(R (R Z4748 u8 8) u72 72),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1509,(R Z5544 u36 36),Z1509,Z1509⟩,⟨(R u121 Z2529 121),(R (R Z6851 u35 35) u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3284⟩,⟨⟨Z921,(R (R Z4826 u8 8) u72 72),Z921,Z921⟩,⟨Z1646,Z5814,Z1646,Z1646⟩,⟨(R Z2802 u102 102),Z7024,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5966,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2849,Z7319,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z317 7),Z3866,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1146 u85 85),Z4987,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2229 44),Z6346,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2973 121),Z7509,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z669,(R Z4330 u36 36),Z669,Z669⟩,⟨(R u91 Z1381 91),Z5333,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2430,Z6719,Z2430,Z2430⟩,⟨Z3205,(R (R Z7796 u35 35) u99 99),Z3205,Z3205⟩⟩,⟨⟨Z783,(R (R Z4772 u8 8) u72 72),Z783,Z783⟩,⟨Z1543,Z5634,Z1543,Z1543⟩,⟨(R (R Z2645 u99 99) u116 116),Z6920,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3603,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1038 u116 116),(R (R Z4890 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6026,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2868,(R (R Z7368 u35 35) u99 99),Z2868,Z2868⟩⟩,⟨⟨(R u10 Z462 10),(R (R Z3975 u8 8) u72 72),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5033,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z2294 37),Z6463,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3052,Z7554,Z3052,Z3052⟩⟩,⟨⟨Z685,Z4550,Z685,Z685⟩,⟨(R u27 Z1400 27),Z5409,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2447 44),Z6777,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3247,Z7842,Z3247,Z3247⟩⟩,⟨⟨Z815,(R (R Z4794 u8 8) u72 72),Z815,Z815⟩,⟨(R u27 Z1571 27),Z5736,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6943,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1098 21),Z4912,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6080,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2894,Z7397,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4030 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1234,Z5091,Z1234,Z1234⟩,⟨(R Z2354 u38 38),(R (R Z6570 u35 35) u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3138 121),Z7664,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z717,(R (R Z4734 u8 8) u72 72),Z717,Z717⟩,⟨Z1476,Z5491,Z1476,Z1476⟩,⟨Z2476,Z6805,Z2476,Z2476⟩,Z3272⟩,⟨⟨Z898,(R (R Z4812 u8 8) u72 72),Z898,Z898⟩,⟨Z1621,(R Z5779 u36 36),Z1621,Z1621⟩,⟨(R Z2778 u38 38),Z6986,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3415⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3810,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1114,Z4941,Z1114,Z1114⟩,⟨(R u121 Z2106 121),Z6276,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),(R (R Z7458 u35 35) u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,(R Z4150 u36 36),Z618,Z618⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5184,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2382,Z6610,Z2382,Z2382⟩,⟨Z3180,(R (R Z7704 u35 35) u99 99),Z3180,Z3180⟩⟩,⟨⟨Z747,(R (R Z4752 u8 8) u72 72),Z747,Z747⟩,⟨Z1521,Z5568,Z1521,Z1521⟩,⟨(R u52 Z2542 52),Z6857,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3292⟩,⟨⟨Z926,(R (R Z4834 u8 8) u72 72),Z926,Z926⟩,⟨Z1650,Z5847,Z1650,Z1650⟩,⟨Z2806,Z7029,Z2806,Z2806⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z1002 52),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1879 37),Z5974,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2856,Z7337,Z2856,Z2856⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3875,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u21 Z1152 21),Z5010,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2236 44),(R (R Z6368 u35 35) u99 99),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2977 121),Z7520,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z673,Z4390,Z673,Z673⟩,⟨(R u91 Z1385 91),Z5350,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2434,Z6726,Z2434,Z2434⟩,⟨Z3209,Z7807,Z3209,Z3209⟩⟩,⟨⟨Z793,(R (R Z4781 u8 8) u72 72),Z793,Z793⟩,⟨Z1547,Z5648,Z1547,Z1547⟩,⟨(R u52 Z2652 52),Z6926,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1044 21),(R (R Z4898 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6042,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u52 Z2872 52),Z7374,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z3990 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1206,Z5045,Z1206,Z1206⟩,⟨(R u101 Z2311 101),Z6482,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7566,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u10 Z689 10),Z4658,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1424 91),Z5428,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2451,(R (R Z6784 u35 35) u99 99),Z2451,Z2451⟩,⟨Z3258,Z7852,Z3258,Z3258⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4799 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1585 91),Z5748,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2732 101),Z6951,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3375⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3742,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1102 21),Z4919,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2043,Z6096,Z2043,Z2043⟩,⟨Z2901,(R (R Z7425 u35 35) u99 99),Z2901,Z2901⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4042 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1242,Z5106,Z1242,Z1242⟩,⟨Z2359,(R (R Z6578 u35 35) u99 99),Z2359,Z2359⟩,⟨(R u121 Z3149 121),Z7675,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z721,(R (R Z4738 u8 8) u72 72),Z721,Z721⟩,⟨Z1496,Z5510,Z1496,Z1496⟩,⟨(R Z2483 u108 108),Z6824,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3276⟩,⟨⟨Z906,(R (R (R Z4816 u8 8) u36 36) u72 72),Z906,Z906⟩,⟨Z1629,(R Z5786 u36 36),Z1629,Z1629⟩,⟨Z2784,(R (R Z7004 u35 35) u99 99),Z2784,Z2784⟩,Z3441⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3816,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1134,Z4952,Z1134,Z1134⟩,⟨(R u98 Z2148 98),Z6304,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2937 121),Z7465,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z634,Z4182,Z634,Z634⟩,⟨(R u10 Z1321 10),Z5190,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2398,Z6624,Z2398,Z2398⟩,⟨Z3192,(R (R Z7773 u35 35) u99 99),Z3192,Z3192⟩⟩,⟨⟨Z757,(R (R Z4756 u8 8) u72 72),Z757,Z757⟩,⟨Z1528,Z5578,Z1528,Z1528⟩,⟨Z2574,Z6862,Z2574,Z2574⟩,Z3298⟩,⟨⟨Z932,(R (R Z4843 u8 8) u72 72),Z932,Z932⟩,⟨Z1654,Z5851,Z1654,Z1654⟩,⟨Z2827,Z7036,Z2827,Z2827⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R (R Z4876 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u37 Z1885 37),(R (R Z5995 u35 35) u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2860 52),Z7342,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z5019 u36 36),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6390,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2981 121),(R (R Z7536 u35 35) u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4455,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1390 91),(R Z5376 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,Z6765,Z2438,Z2438⟩,⟨Z3232,Z7815,Z3232,Z3232⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4785 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1551,Z5690,Z1551,Z1551⟩,⟨(R u52 Z2660 52),Z6931,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3323⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3666,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4902 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1986 101),Z6058,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u52 Z2876 52),Z7385,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4003 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1219,(R Z5063 u36 36),Z1219,Z1219⟩,⟨(R u101 Z2320 101),Z6492,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7652 u35 35) u99 99),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z700,Z4710,Z700,Z700⟩,⟨(R u91 Z1428 91),Z5457,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2455,Z6794,Z2455,Z2455⟩,Z3263⟩,⟨⟨(R Z829 u72 72),(R (R Z4804 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1592 91),(R Z5761 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2748 u85 85),Z6957,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3747,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1106,Z4925,Z1106,Z1106⟩,⟨(R (R Z2059 u72 72) u102 102),Z6238,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R Z2908 u116 116),Z7433,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z596,Z4066,Z596,Z596⟩,⟨(R Z1250 u72 72),Z5145,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2368,(R (R Z6590 u35 35) u99 99),Z2368,Z2368⟩,⟨Z3167,Z7680,Z3167,Z3167⟩⟩,⟨⟨(R u7 Z726 7),(R (R Z4742 u8 8) u72 72),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1501,Z5535,Z1501,Z1501⟩,⟨(R u121 Z2516 121),Z6833,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3280⟩,⟨⟨Z913,(R (R Z4822 u8 8) u72 72),Z913,Z913⟩,⟨Z1641,Z5798,Z1641,Z1641⟩,⟨Z2792,Z7010,Z2792,Z2792⟩,Z3447⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3823,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1138,Z4962,Z1138,Z1138⟩,⟨Z2209,(R (R Z6316 u35 35) u99 99),Z2209,Z2209⟩,⟨(R u121 Z2941 121),Z7477,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4210,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1354 u74 74),Z5210,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2409,Z6670,Z2409,Z2409⟩,⟨Z3197,(R (R Z7784 u35 35) u99 99),Z3197,Z3197⟩⟩,⟨⟨Z773,(R (R Z4760 u8 8) u72 72),Z773,Z773⟩,⟨Z1534,Z5584,Z1534,Z1534⟩,⟨(R u98 Z2586 98),Z6873,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3302⟩,⟨⟨Z936,(R (R (R Z4849 u8 8) u36 36) u72 72),Z936,Z936⟩,⟨Z1658,Z5858,Z1658,Z1658⟩,⟨Z2836,Z7301,Z2836,Z2836⟩,Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33957 ok33957)
