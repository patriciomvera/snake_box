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
private def s43043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808577) (lf 8781641058972081029152) (lf 57349)) (node (lf 125905424130211) (lf 1116987274916986924) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341855) (lf 9150666010240467468316) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 990890335318802468) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3293455) (lf 8781650081564498575420) (lf 1155085)) (node (lf 4094042157) (lf 92369580261406) (lf 4094042157) (lf 4094042157)) (node (lf 745551) (lf 8855464068462118993960) (lf 745551) (lf 745551)) (node (lf 1135039063399416036) (lf 1153057310265835630) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 50029859676187) (lf 3342667) (lf 50029859676187) (lf 50029859676187)) (node (lf 11216124835161333661736) (lf 123158187999296) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510272597) (lf 9298276008120105762874) (lf 6510272597) (lf 6510272597)) (node (lf 1085498367919390896) (lf 8781713103371979554824) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4228112411) (lf 10201686040) (lf 4228112411) (lf 4228112411)) (node (lf 9150449853405299277976) (lf 7822194189957278826520) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025195735) (lf 999897532694511624) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816747) (lf 8707583863400931000346) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1204359) (lf 141304359002353) (lf 8707709969688055742500) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1080969473014235200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567457) (lf 7084324435803647606824) (lf 70922862567457) (lf 70922862567457)) (node (lf 1108016365720846502) (lf 1112518862144634928) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 148439304618014) (lf 3211553) (lf 8781650099156684619868) (lf 148439304618014)) (node (lf 59927477723173) (lf 98967321215016) (lf 59927477723173) (lf 59927477723173)) (node (lf 663631) (lf 9297996777246626889772) (lf 663631) (lf 663631)) (node (lf 140203907735787) (lf 7674539163777948139528) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8043492070650799079562) (lf 3277149) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1482931) (lf 138552693194836) (lf 1482931) (lf 1482931)) (node (lf 6376104027) (lf 1117018065336205412) (lf 6376104027) (lf 6376104027)) (node (lf 2056403) (lf 7674566187574735667212) (lf 2056403) (lf 2056403))) (node (node (lf 1318945) (lf 15033524320) (lf 1318945) (lf 1318945)) (node (lf 35738222026781) (lf 7896044216647034552344) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 1112485874379390988) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792889672121417788) (lf 9445525683944693301274) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074117765) (lf 141303419248833) (lf 9445804912619148918820) (lf 11074117765)) (node (lf 26940786663433) (lf 1144050654123114616) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197630113) (lf 900818892795314216) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449976939) (lf 1112511166368432188) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182836931263069306884) (lf 3178801) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1062952877965025420) (lf 123156845821996) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 184725470445649) (lf 9297969756748374245422) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084202605) (lf 6936714436824497684488) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 4093911069) (lf 3244397) (lf 4093911069) (lf 4093911069)) (node (lf 93696104730989123072213014) (lf 138554572243056) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 9298240000213807661152) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114357) (lf 8117360102938608271372) (lf 16712114357) (lf 16712114357))) (node (node (lf 106113677910173) (lf 711654507528044572) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557187765) (lf 8855464059666025971736) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510223393) (lf 806232304564568090) (lf 6510223393) (lf 6510223393)) (node (lf 139104127525053) (lf 8707863086577828479002) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1188963496369373188) (lf 3178761) (lf 8707863098672456384560) (lf 1188963496369373188)) (node (lf 828759099802173604) (lf 138548666662936) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15302557828) (lf 1080973873006903336) (lf 15302557828) (lf 15302557828)) (node (lf 68726792429613) (lf 1153035865829670992) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1253401) (lf 3506491) (lf 1253401) (lf 1253401)) (node (lf 130853696299174) (lf 102266661453876) (lf 130853696299174) (lf 130853696299174)) (node (lf 14698569875) (lf 8265006135112823734324) (lf 14698569875) (lf 14698569875)) (node (lf 8657969201) (lf 8191201120230085984264) (lf 8657969201) (lf 8657969201))) (node (node (lf 121506840682637) (lf 3449251) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543157) (lf 6420178589958019465240) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218653) (lf 806229004821676040) (lf 139103322218653) (lf 139103322218653)) (node (lf 2039929) (lf 8191345237617185357836) (lf 2039929) (lf 2039929))) (node (node (lf 303139) (lf 1008893187278503966) (lf 303139) (lf 303139)) (node (lf 139100905971869) (lf 7822194192156302082076) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564843680) (lf 806234503990509600) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358887615) (lf 8707655924293503942688) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 155655) (lf 70926889590897) (lf 9445732852826087604256) (lf 155655)) (node (lf 99517413531813) (lf 1080959577409585198) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 9372062967922403770396) (lf 17114341567) (lf 17114341567)) (node (lf 15369789605) (lf 1071955128611618852) (lf 15369789605) (lf 15369789605))) (node (node (lf 1206988891270258692) (lf 3227925) (lf 9445804925813288452156) (lf 1206988891270258692)) (node (lf 3020201997) (lf 105563719991326) (lf 3020201997) (lf 3020201997)) (node (lf 876635) (lf 9150666016837537234984) (lf 876635) (lf 876635)) (node (lf 1135039063399366828) (lf 6493884492663606050824) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10404368998033204142098) (lf 3260753) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607919) (lf 138551351017536) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510272537) (lf 9371954901322555981888) (lf 6510272537) (lf 6510272537)) (node (lf 1007733) (lf 6051225687487578062860) (lf 1007733) (lf 1007733))) (node (node (lf 86441664369572614550798358) (lf 11275427880) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8254873627) (lf 9297933715856727310360) (lf 8254873627) (lf 8254873627)) (node (lf 140202833862815) (lf 1112518859460280328) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846119099) (lf 6936714446720102334490) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 141304358969537) (lf 8191291207615796346916) (lf 1335443)) (node (lf 6912548903) (lf 1144019867797536832) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241696) (lf 8486276985408123666472) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121098343) (lf 1112519961656279088) (lf 8121098343) (lf 8121098343))) (node (node (lf 221203) (lf 3195173) (lf 9445804943405474496604) (lf 221203)) (node (lf 97318390243469) (lf 116559507521576) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712335) (lf 1026930677746794540) (lf 1712335) (lf 1712335)) (node (lf 140203907735759) (lf 8781343808202534502408) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1286173) (lf 3211615) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 1135043458961997944) (lf 14967087323) (lf 14967087323)) (node (lf 1728691) (lf 8781370831999322030092) (lf 1728691) (lf 1728691))) (node (node (lf 35736342749209) (lf 16644137080) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860085) (lf 1008916277895102488) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 936825696293617676) (lf 6510338129) (lf 6510338129)) (node (lf 139105067180253) (lf 8707709964190497603610) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 73735) (lf 9482770506746634698944) (lf 8707709976285125509168) (lf 73735)) (node (lf 3825541157) (lf 92369177608216) (lf 3825541157) (lf 3825541157)) (node (lf 9445602264933595480224) (lf 900822191330246696) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 876643) (lf 1153024870713393212) (lf 876643) (lf 876643))) (node (node (lf 10182981059645553131524) (lf 3326257) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 401455) (lf 138550008840236) (lf 401455) (lf 401455)) (node (lf 1080987069898670280) (lf 1026930677881012270) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584211025) (lf 8707601867903835865096) (lf 7584211025) (lf 7584211025))) (node (node (lf 51131384602653) (lf 3162479) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515671) (lf 139654889193596) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 8855473108646722584676) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547861) (lf 9445525676248111906828) (lf 16443547861) (lf 16443547861))) (node (node (lf 123708011454623) (lf 864776899690758172) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021045) (lf 9298275989428408090648) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490653) (lf 1112485875318915098) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513899808129212) (lf 9445795899922336022554) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 110511187370119) (lf 3293449) (lf 9445795912016963928112) (lf 110511187370119)) (node (lf 828759099802157192) (lf 94568469331996) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 15503794311) (lf 7896161319033439420456) (lf 15503794311) (lf 15503794311)) (node (lf 13429788191944845590572) (lf 999920071542030428) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 466969) (lf 3309885) (lf 466969) (lf 466969)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 9150666023434607001652) (lf 696403) (lf 696403)) (node (lf 141303419363565) (lf 8117504215927661133832) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 990879889489084556) (lf 3391869) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362543129) (lf 900806797093486616) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232520860) (lf 806234502379896840) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 140754200477940) (lf 8707863078881247084556) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 15235080355) (lf 1134993976845107230) (lf 15235080355) (lf 15235080355)) (node (lf 9298023808194401697948) (lf 9297933718055750565916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504023779) (lf 1112503467907874848) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099734106334) (lf 8117414157129253093408) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548883) (lf 70926889525313) (lf 7674638258362913259556) (lf 548883)) (node (lf 125905424130181) (lf 109963243511860) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 7822176178857304195102) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 936845484885434416) (lf 16443547813) (lf 16443547813))) (node (node (lf 94568470126730) (lf 3162395) (lf 9445723872015111913552) (lf 94568470126730)) (node (lf 7315234829) (lf 123155906297886) (lf 7315234829) (lf 7315234829)) (node (lf 1695883) (lf 7084333445201925619756) (lf 1695883) (lf 1695883)) (node (lf 62129856897071) (lf 8190984947447971807240) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 102815008792731) (lf 3408215) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912544936) (lf 16644636792) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120868889) (lf 9298276011418640646208) (lf 8120868889) (lf 8120868889)) (node (lf 2007267) (lf 8117261023746805940236) (lf 2007267) (lf 2007267))) (node (node (lf 122606352326807) (lf 12080734260) (lf 122606352326807) (lf 122606352326807)) (node (lf 855787295844221082) (lf 9371729699350954491928) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699579551) (lf 1153057303420731400) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727731888189) (lf 8707601877799440515098) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 73733) (lf 141304224751841) (lf 8707854084876131860516) (lf 73733)) (node (lf 11342766215) (lf 139651399532611) (lf 11342766215) (lf 11342766215)) (node (lf 106115691323553) (lf 6641611585233067819048) (lf 106115691323553) (lf 106115691323553)) (node (lf 7584129065) (lf 1153057306105086000) (lf 7584129065) (lf 7584129065))) (node (node (lf 10403111059) (lf 3326245) (lf 9445804952201567518828) (lf 10403111059)) (node (lf 130304007577741) (lf 131952670539816) (lf 130304007577741) (lf 130304007577741)) (node (lf 1958095) (lf 9150539918246993887276) (lf 1958095) (lf 1958095)) (node (lf 9372026984762366017742) (lf 6936696422425988169736) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51129505521691) (lf 3514795) (lf 51129505521691) (lf 51129505521691)) (node (lf 93091568025198314593337380) (lf 138553498501216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 9150548947436481200212) (lf 14967070931) (lf 14967070931)) (node (lf 8121131061) (lf 7674584201973245181964) (lf 8121131061) (lf 8121131061))) (node (node (lf 53330676293661) (lf 711652313336627224) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221977645) (lf 8265096191712208519192) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332689952801) (lf 999897532962947084) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719069) (lf 8191291202118238208026) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 319495) (lf 3195139) (lf 8191291214212866113584) (lf 319495)) (node (lf 97318121824421) (lf 102264782405656) (lf 97318121824421) (lf 97318121824421)) (node (lf 811075) (lf 8265006128515753967656) (lf 811075) (lf 811075)) (node (lf 16846266603) (lf 999913472794427443) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671562903) (lf 3522869) (lf 10671562903) (lf 10671562903)) (node (lf 385063) (lf 13423198254) (lf 385063) (lf 385063)) (node (lf 131956429430984) (lf 8486529190285791756334) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856716849) (lf 7674638242969750470664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 51131384569869) (lf 3309935) (lf 51131384569869) (lf 51131384569869)) (node (lf 1466519) (lf 7084252369413516525592) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441811996) (lf 9298276037806919712880) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 991351) (lf 8707709956493916209164) (lf 991351) (lf 991351))) (node (node (lf 123708011454617) (lf 1134992877333479452) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138605) (lf 6862945485923151052828) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490593) (lf 990890334647713818) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023726687) (lf 7674584212968361459744) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 756688309476966532) (lf 3244301) (lf 8707800054874742849596) (lf 756688309476966532)) (node (lf 7181131811) (lf 105563585773596) (lf 7181131811) (lf 7181131811)) (node (lf 126457663258758) (lf 8265105207707556298792) (lf 126457663258758) (lf 126457663258758)) (node (lf 132507057873069) (lf 1153057309057876060) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 828750302635278472) (lf 3440961) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 62125695688745) (lf 105565599039546) (lf 62125695688745) (lf 62125695688745)) (node (lf 134155184283858) (lf 8265006138411358617658) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419363505) (lf 9445669789237164769288) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 990895282853224588) (lf 3359103) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12416622745) (lf 7084306412609045069848) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 846751500763291656) (lf 69825498701911) (lf 69825498701911)) (node (lf 140754200477880) (lf 9445795892225754628108) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 55528894308389) (lf 109962437615656) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592315) (lf 1080973872201596956) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 1112518861070893088) (lf 15504007331) (lf 15504007331)) (node (lf 9408965512754617893054) (lf 9445579730438756728864) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 70926620958785) (lf 8781442902787499622436) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1080966174479351866) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356162593) (lf 9150539910550412492830) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219110) (lf 990890336124108848) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5301985311) (lf 3293467) (lf 8781713142954398154832) (lf 5301985311)) (node (lf 33538393350157) (lf 138549069316126) (lf 33538393350157) (lf 33538393350157)) (node (lf 128657491869834) (lf 6862999537914772619308) (lf 128657491869834) (lf 128657491869834)) (node (lf 110620845065368920025317422) (lf 5903651732698609958920) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120409073885339) (lf 3277145) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080969475564880040) (lf 123159530176596) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1549304248285167640) (lf 1080987069293920352) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2023651) (lf 9445426597056309575692) (lf 2023651) (lf 2023651))) (node (node (lf 8191210140627843104918) (lf 12885450816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1126004372998078618) (lf 7822230218754297856024) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161129118) (lf 1112477078286237708) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 68727329366109) (lf 8117360110635189665818) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 303109) (lf 141304224555201) (lf 8781650068370359042084) (lf 303109)) (node (lf 15503581351) (lf 1144037459983581280) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728433) (lf 8486285992607378423848) (lf 141300197728433) (lf 141300197728433)) (node (lf 1621357445350457384) (lf 1112503469786923068) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 3557007385) (lf 3244331) (lf 3557007385) (lf 3557007385)) (node (lf 130304812884109) (lf 102266124582956) (lf 130304812884109) (lf 130304812884109)) (node (lf 184724396580942) (lf 9298167914032467279916) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762097385646) (lf 8707583853505326350344) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537051025421) (lf 3309929) (lf 33537051025421) (lf 33537051025421)) (node (lf 9002857885867424759972) (lf 136354743648356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846119067) (lf 9298239993616737894484) (lf 16846119067) (lf 16846119067)) (node (lf 7852433461) (lf 8781388846397831544844) (lf 7852433461) (lf 7852433461))) (node (node (lf 10625756967207516225564) (lf 109961364463640) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311917) (lf 8265105198911463276568) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010313297) (lf 1071955127001006092) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224522429) (lf 8191345245313766752282) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1237127) (lf 3318163) (lf 8191345257408394657840) (lf 1237127)) (node (lf 97318121808009) (lf 123155503644696) (lf 97318121808009) (lf 97318121808009)) (node (lf 15302557896) (lf 9371810772940340330536) (lf 15302557896) (lf 15302557896)) (node (lf 1941613) (lf 1062963873282097232) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 3506487) (lf 14429642899) (lf 14429642899)) (node (lf 131403519221927) (lf 131953073193006) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698586323) (lf 9298239972726016966702) (lf 14698586323) (lf 14698586323)) (node (lf 70926084186193) (lf 8781442887394336833544) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 103914386186381) (lf 3391859) (lf 103914386186381) (lf 103914386186381)) (node (lf 1368215) (lf 8264843990133075312664) (lf 1368215) (lf 1368215)) (node (lf 121510733455517) (lf 630578718045208584) (lf 121510733455517) (lf 121510733455517)) (node (lf 2040055) (lf 8191291194421656813580) (lf 2040055) (lf 2040055))) (node (node (lf 1008911880453079196) (lf 837756401438113822) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139101174472877) (lf 9150341751067296202780) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345375905) (lf 1062947928685772826) (lf 141302345375905) (lf 141302345375905)) (node (lf 115457138711701987074490430) (lf 8781388857392947822624) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 900812294652502150) (lf 3162383) (lf 8707854098070271393852) (lf 900812294652502150)) (node (lf 1342130966965354530) (lf 125354795368476) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1646729) (lf 9150593959243499175976) (lf 1646729) (lf 1646729)) (node (lf 139104396091621) (lf 1071986465699643500) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 828750302635278472) (lf 3195211) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 62126769446953) (lf 131953878499386) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967038163) (lf 8855446063959214129210) (lf 14967038163) (lf 14967038163)) (node (lf 132507057660081) (lf 9445723832432693313544) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214846487) (lf 3539327) (lf 2214846487) (lf 2214846487)) (node (lf 16711688377) (lf 9150341748868272947224) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 936823497270362120) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114833147) (lf 6936696432321592819738) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274414891845003001860) (lf 864785695783780396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341791) (lf 9150593952646429409308) (lf 4228341791) (lf 4228341791)) (node (lf 7315693667) (lf 1153057305031344160) (lf 7315693667) (lf 7315693667)) (node (lf 70927023841377) (lf 8781587015776552484896) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 155653) (lf 70927023743073) (lf 9445723845626832846880) (lf 155653)) (node (lf 99517413499043) (lf 1116987273641484332) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575611) (lf 9298239962830412316700) (lf 12953575611) (lf 12953575611)) (node (lf 7852564517) (lf 1112510065246175268) (lf 7852564517) (lf 7852564517))) (node (node (lf 147336437276676) (lf 3326223) (lf 9445732868219250393148) (lf 147336437276676)) (node (lf 3288702989) (lf 94568603549726) (lf 3288702989) (lf 3288702989)) (node (lf 876623) (lf 9150611973642008690728) (lf 876623) (lf 876623)) (node (lf 1080994218402152620) (lf 5682227753418909384712) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 50031738724379) (lf 3178833) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849709) (lf 125357211287616) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120885333) (lf 8855446067257749012544) (lf 8120885333) (lf 8120885333)) (node (lf 9445818464107209818288) (lf 9445795890026731372552) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6375596059) (lf 10201096216) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 8412490000317058220056) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 1112511162878771208) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114816731) (lf 8781370839695903424538) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1335431) (lf 141304359002337) (lf 8781496945983028166692) (lf 1335431)) (node (lf 8412526040113757855876) (lf 1080969471201927232) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862534705) (lf 900814494748737576) (lf 70922862534705) (lf 70922862534705)) (node (lf 7584145509) (lf 1071953475719815216) (lf 7584145509) (lf 7584145509))) (node (node (lf 1216014783430770694) (lf 3277089) (lf 9445732885811436437596) (lf 1216014783430770694)) (node (lf 59926403915789) (lf 102265856147496) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 8265006130714777223212) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 8117261021547782684680) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8043618172539944263818) (lf 3293533) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1532083) (lf 123159664394326) (lf 1532083) (lf 1532083)) (node (lf 8255152219) (lf 1080990367828803686) (lf 8255152219) (lf 8255152219)) (node (lf 2056371) (lf 8117288045344570212364) (lf 2056371) (lf 2056371))) (node (node (lf 18144022470681) (lf 15033172035) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723839311931) (lf 9150422813661565763608) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051153) (lf 846775145632071692) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792886373586534460) (lf 7674692296060883664922) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1155205) (lf 9482770506747171700960) (lf 7674692308155511570480) (lf 1155205)) (node (lf 26940786647049) (lf 1144052853146370172) (lf 26940786647049) (lf 26940786647049)) (node (lf 7121298999747529801888) (lf 8412526037910170271784) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8255283307) (lf 1062952878165819452) (lf 8255283307) (lf 8255283307))) (node (node (lf 10182981046451145162756) (lf 3211569) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1062952877763625100) (lf 125355869110316) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085573321) (lf 9297996778346138517550) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 7674584199774221926408) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6241394717) (lf 3260781) (lf 6241394717) (lf 6241394717)) (node (lf 1515699) (lf 139654083887216) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 9372026976508780085344) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549861) (lf 8191147079233580695564) (lf 16980549861) (lf 16980549861))) (node (node (lf 123705863954589) (lf 774704902311346204) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557187757) (lf 9371972893730832941080) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838113) (lf 1112477079225761818) (lf 8657838113) (lf 8657838113)) (node (lf 9445872513900345131228) (lf 8781650062872800903194) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1188972292462395396) (lf 3211529) (lf 8781650074967428808752) (lf 1188972292462395396)) (node (lf 792726454291169416) (lf 139648178307096) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503843529) (lf 1117002670025932840) (lf 15503843529) (lf 15503843529)) (node (lf 13429788193594314408036) (lf 1153057308252569680) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2214797321) (lf 3522875) (lf 2214797321) (lf 2214797321)) (node (lf 130854635831471) (lf 105565196386356) (lf 130854635831471) (lf 130854635831471)) (node (lf 981902380739747986) (lf 8855301945472603127860) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7583965233) (lf 8707709954294892953608) (lf 7583965233) (lf 7583965233))) (node (node (lf 121508719763613) (lf 3187075) (lf 121508719763613) (lf 121508719763613)) (node (lf 3825639465) (lf 6641539518842936737816) (lf 3825639465) (lf 3825639465)) (node (lf 139103053717661) (lf 1112473779482869768) (lf 139103053717661) (lf 139103053717661)) (node (lf 991349) (lf 8707854071681992327180) (lf 991349) (lf 991349))) (node (node (lf 319523) (lf 1008893184392585246) (lf 319523) (lf 319523)) (node (lf 139100905906333) (lf 8264916049926136627228) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214430625952) (lf 806241101060374560) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304358756543) (lf 8781442900588476366880) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 286727) (lf 70926889590881) (lf 8781713116566119088160) (lf 286727)) (node (lf 95119098552453) (lf 1080959575597277230) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325103) (lf 9372080982320913285148) (lf 12819325103) (lf 12819325103)) (node (lf 16443613413) (lf 1153019921904435236) (lf 16443613413) (lf 16443613413))) (node (node (lf 774704907278172292) (lf 3277077) (lf 8191345275000580702288) (lf 774704907278172292)) (node (lf 7315234853) (lf 13423067166) (lf 7315234853) (lf 7315234853)) (node (lf 1486246157188972610) (lf 9298239969427482083368) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1957999) (lf 6936606350433440595976) (lf 1957999) (lf 1957999))) (node (node (lf 10404369013426501156891) (lf 3293521) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 132503030833321) (lf 139650862661696) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120885273) (lf 9150666030031676768320) (lf 8120885273) (lf 8120885273)) (node (lf 111830139851395718072385586) (lf 6493947545257412608012) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357615255) (lf 11274838056) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550665754) (lf 9371720692151699734552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 1071955126732570632) (lf 140202699612375) (lf 140202699612375)) (node (lf 9372081034554964132026) (lf 7674584209669826576410) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 729663413244969092) (lf 141304358904033) (lf 8707800041680603316260) (lf 729663413244969092)) (node (lf 88859811084653856798556166) (lf 123158725222496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 96718788228421268288176160) (lf 8855211866882985787432) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584145449) (lf 1153018270220443696) (lf 7584145449) (lf 7584145449))) (node (node (lf 679955) (lf 3227941) (lf 8781713150650979549278) (lf 679955)) (node (lf 130304007577765) (lf 123156577386536) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 1080973873275338796) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735727) (lf 9445426594857286320136) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214830107) (lf 3277151) (lf 2214830107) (lf 2214830107)) (node (lf 33538930286629) (lf 125359358771296) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832853203) (lf 1144050658216755320) (lf 14832853203) (lf 14832853203)) (node (lf 9224480056518695862450) (lf 9445453618654073847820) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53328528793625) (lf 16912572540) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064438813) (lf 1035937875659374616) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838175) (lf 1112503466565697548) (lf 8657838175) (lf 8657838175)) (node (lf 139105067180221) (lf 8781496940485470027802) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1543577607) (lf 9482770504547611443392) (lf 8781496952580097933360) (lf 1543577607)) (node (lf 2751766537) (lf 94568200896536) (lf 2751766537) (lf 2751766537)) (node (lf 9445602264933327044768) (lf 7822257249148155150376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1007723) (lf 1153057306910392380) (lf 1007723) (lf 1007723))) (node (node (lf 10182981059645553180676) (lf 3375413) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 7449485359) (lf 98967723868206) (lf 7449485359) (lf 7449485359)) (node (lf 123159329751240) (lf 1035937877135769646) (lf 123159329751240) (lf 123159329751240)) (node (lf 7584210993) (lf 8781388844198808289288) (lf 7584210993) (lf 7584210993))) (node (node (lf 4093878285) (lf 3211631) (lf 4093878285) (lf 4093878285)) (node (lf 2023609) (lf 6346382606463792283672) (lf 2023609) (lf 2023609)) (node (lf 12839366271999406669852) (lf 9150621013826612281444) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547829) (lf 7674692288364302270476) (lf 16443547829) (lf 16443547829))) (node (node (lf 106113677893785) (lf 864776894858919964) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399599773) (lf 9372062965723380514840) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025212065) (lf 1112492472388780058) (lf 123710025212065) (lf 123710025212065)) (node (lf 9335178535360133824700) (lf 9445804907121590779930) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 92919001325701) (lf 3326217) (lf 9445804919216218685488) (lf 92919001325701)) (node (lf 3154485283) (lf 95667980976156) (lf 3154485283) (lf 3154485283)) (node (lf 15503908999) (lf 8265096200508301541416) (lf 15503908999) (lf 15503908999)) (node (lf 13429788193594314358828) (lf 1062970470351863900) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 2214797321) (lf 3350935) (lf 2214797321) (lf 2214797321)) (node (lf 26941189365801) (lf 131953475846196) (lf 26941189365801) (lf 26941189365801)) (node (lf 761941) (lf 9298239976024551850036) (lf 761941) (lf 761941)) (node (lf 132507192107217) (lf 8191291192222633558024) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 990895282853224602) (lf 3416479) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8120705081) (lf 8264852997332330070040) (lf 8120705081) (lf 8120705081)) (node (lf 1135028616763703452) (lf 1112479277041090568) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153058410315284664) (lf 8781650055176219508748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1017911383462019235) (lf 1144001176099864606) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808194401632412) (lf 6641611578635998052380) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772459235) (lf 990890335050367008) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106302) (lf 8191201133424225517600) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 548899) (lf 70926889394241) (lf 8117360116132747804708) (lf 548899)) (node (lf 99517413499013) (lf 1080962874132160564) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 8264898036627138740254) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820260004) (lf 936847140595564592) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 774704907278172292) (lf 3195163) (lf 8707863116264642429008) (lf 774704907278172292)) (node (lf 33538393350181) (lf 125354929586206) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925339) (lf 900815594528817196) (lf 1925339) (lf 1925339)) (node (lf 69826572574767) (lf 8707493781512778776584) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120407194837147) (lf 3539287) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827497320616) (lf 16913072252) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967193) (lf 9372062987713613070400) (lf 8120967193) (lf 8120967193)) (node (lf 2007251) (lf 8191048000041778364428) (lf 2007251) (lf 2007251))) (node (node (lf 122608365609119) (lf 12483387450) (lf 122608365609119) (lf 122608365609119)) (node (lf 1126004373065261234) (lf 6862999526919656341528) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194702) (lf 806229005090111500) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889492573) (lf 8781388854094412939290) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2483101701) (lf 141304224751809) (lf 8781641061171104284708) (lf 2483101701)) (node (lf 15503532199) (lf 1080987065200279648) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744801) (lf 6862972514117985091624) (lf 141300197744801) (lf 141300197744801)) (node (lf 8120999977) (lf 936852081955274803) (lf 8120999977) (lf 8120999977))) (node (node (lf 14161240211) (lf 3309863) (lf 14161240211) (lf 14161240211)) (node (lf 103915460010125) (lf 136350717116456) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 9298113870836938735660) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 7674566185375712411656) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1946378253) (lf 3539303) (lf 1946378253) (lf 1946378253)) (node (lf 103916265447589) (lf 139653010145376) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846151899) (lf 8855446078252865290324) (lf 16846151899) (lf 16846151899)) (node (lf 8389566565) (lf 8117306059743079727116) (lf 8389566565) (lf 8389566565))) (node (node (lf 53330676293657) (lf 783709902542848024) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977629) (lf 8412670144302153367576) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 1112511163147206668) (lf 6510321745) (lf 6510321745)) (node (lf 141304224719037) (lf 8707800036183045177370) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134560903) (lf 3227907) (lf 8707800048277673082928) (lf 10134560903)) (node (lf 92919941079177) (lf 105563317338136) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369674953) (lf 8412580081105698816040) (lf 15369674953) (lf 15369674953)) (node (lf 16040943843) (lf 999913478498795600) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268893319) (lf 3359031) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 123156980039726) (lf 516143) (lf 516143)) (node (lf 6107586579) (lf 9150611976940543574062) (lf 6107586579) (lf 6107586579)) (node (lf 8657969261) (lf 8117360100739585015816) (lf 8657969261) (lf 8657969261))) (node (node (lf 88521223397517) (lf 3342703) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564839) (lf 900805697581842456) (lf 1564839) (lf 1564839)) (node (lf 123709890978005) (lf 9372063014101892137072) (lf 123709890978005) (lf 123709890978005)) (node (lf 1040503) (lf 8781496932788888633356) (lf 1040503) (lf 1040503))) (node (node (lf 864779649745649816) (lf 774706006654812190) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557138589) (lf 900812294920142876) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345474257) (lf 1112510064575086618) (lf 141302345474257) (lf 141302345474257)) (node (lf 115457138711704186634747998) (lf 8117306070738196004896) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 900803497552822404) (lf 3260685) (lf 8781587031169715273788) (lf 900803497552822404)) (node (lf 1342104577880981538) (lf 13423050780) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 126458200129670) (lf 9150548923247225389096) (lf 126458200129670) (lf 126458200129670)) (node (lf 139104127639781) (lf 1062971569863491678) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 87971199107208) (lf 3522881) (lf 87971199107208) (lf 87971199107208)) (node (lf 62126769446959) (lf 116560715481146) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 8855301948771138011194) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 8191345235418162102280) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 900812294651707416) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 846775145363636232) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523849851) (lf 9445804899425009385484) (lf 8523849851) (lf 8523849851))) (node (node (lf 55528894341157) (lf 1008898684836642856) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 1117002669220626460) (lf 4362592303) (lf 4362592303)) (node (lf 15772442787) (lf 1071955128343183392) (lf 15772442787) (lf 15772442787)) (node (lf 2105473) (lf 8117504229121800667168) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204357) (lf 70926084087873) (lf 7674692301558441803812) (lf 1204357)) (node (lf 8412526040113757855906) (lf 1080966172667043898) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738222010401) (lf 8412724190796216795166) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040911075) (lf 999897535378866224) (lf 16040911075) (lf 16040911075))) (node (node (lf 148437157003270) (lf 3326235) (lf 9445795929609149972560) (lf 148437157003270)) (node (lf 59927477755949) (lf 139648580960286) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 7084360466799689891884) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 6051225685288554807304) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 120407194820755) (lf 3178845) (lf 120407194820755) (lf 120407194820755)) (node (lf 1080969475564863656) (lf 125358553464916) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1549304248956272664) (lf 1117015866312949856) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2023635) (lf 6051252709085342334988) (lf 2023635) (lf 2023635))) (node (node (lf 999903581619609754) (lf 1638539) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1548349) (lf 8855247886883911794712) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 806234502648332300) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68726792364093) (lf 8191147086930162090010) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9463472261) (lf 141303956250849) (lf 9445732855025110859812) (lf 9463472261)) (node (lf 1384489) (lf 1117024658312331376) (lf 1384489) (lf 1384489)) (node (lf 141300197728417) (lf 9150368779262130241576) (lf 141300197728417) (lf 141300197728417)) (node (lf 1621361844068073512) (lf 999902477677985843) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 5704491033) (lf 3260715) (lf 5704491033) (lf 5704491033)) (node (lf 846773498580074636) (lf 105564659515436) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 184725470322766) (lf 8855464070661142249516) (lf 184725470322766) (lf 184725470322766)) (node (lf 9372022478413690945710) (lf 8781370829800298774536) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129237069837) (lf 3342697) (lf 51129237069837) (lf 51129237069837)) (node (lf 1098981675520925874) (lf 138553766936676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029675162) (lf 9150593984532266614870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980582645) (lf 9445471633052583362572) (lf 16980582645) (lf 16980582645))) (node (node (lf 10625756967207516225560) (lf 1080947482781679640) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570810925) (lf 9150548914451132366872) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 1112519959240359948) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104664527069) (lf 8707854079378573721626) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1368199) (lf 3326211) (lf 8707854091473201627184) (lf 1368199)) (node (lf 101716168319113) (lf 125354526933016) (lf 101716168319113) (lf 101716168319113)) (node (lf 14228717700) (lf 1008916278968844328) (lf 14228717700) (lf 14228717700)) (node (lf 68727060930667) (lf 1112518864292118608) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10671546503) (lf 3522871) (lf 10671546503) (lf 10671546503)) (node (lf 131404458762415) (lf 136351119769646) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 9298276001523035996206) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186161) (lf 9445525674049088651272) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121506572230797) (lf 3424627) (lf 121506572230797) (lf 121506572230797)) (node (lf 2023591) (lf 9150287705672744402968) (lf 2023591) (lf 2023591)) (node (lf 139103053766813) (lf 806221308240166920) (lf 139103053766813) (lf 139103053766813)) (node (lf 2089207) (lf 8707800028486463782924) (lf 2089207) (lf 2089207))) (node (node (lf 1008911880453079192) (lf 864777999202385950) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139101174472861) (lf 6641602571436743295004) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564942032) (lf 1071955127940530202) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358985967) (lf 6936768493214165762080) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 900812294652502148) (lf 3211535) (lf 8781641074365243818044) (lf 900812294652502148)) (node (lf 1342130966965370914) (lf 131951865233436) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14027399305) (lf 9298167911833444024360) (lf 14027399305) (lf 14027399305)) (node (lf 132507057823917) (lf 1112519965682810988) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101165808427144) (lf 3244363) (lf 101165808427144) (lf 101165808427144)) (node (lf 11215908654132681343016) (lf 136351925076026) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134423) (lf 9150593969139103825978) (lf 14430134423) (lf 14430134423)) (node (lf 141303419117745) (lf 8707863076682223829000) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 4228128799) (lf 3277185) (lf 4228128799) (lf 4228128799)) (node (lf 12416524441) (lf 9371702677753190219800) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186958) (lf 1112503466297262088) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599019) (lf 7674566195271317061658) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414894044026257412) (lf 109962706051116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 9298167905236374257692) (lf 8523341883) (lf 8523341883)) (node (lf 6778806309) (lf 806241101328810020) (lf 6778806309) (lf 6778806309)) (node (lf 70927023841345) (lf 9445669802431304302624) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 286725) (lf 70927023743041) (lf 8707863089876363362336) (lf 286725)) (node (lf 125905692565667) (lf 1144008872681259052) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575599) (lf 9372026939125384740892) (lf 12953575599) (lf 12953575599)) (node (lf 15906676963) (lf 999897534573559844) (lf 15906676963) (lf 15906676963))) (node (node (lf 147337511018500) (lf 3178773) (lf 8781713131959281877052) (lf 147337511018500)) (node (lf 7315267629) (lf 95668115193886) (lf 7315267629) (lf 7315267629)) (node (lf 745539) (lf 8855473075661373751336) (lf 745539) (lf 745539)) (node (lf 1135039063399415980) (lf 5903588682303826657288) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751783081) (lf 131954281152576) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167513) (lf 9150593972437638709312) (lf 5839167513) (lf 5839167513)) (node (lf 1153054011731607728) (lf 9445804897225986129928) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 6375596055) (lf 10470121500) (lf 6375596055) (lf 6375596055)) (node (lf 4094124059) (lf 8855211858086892765208) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862871) (lf 1062947927477813256) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 9445453626350655242266) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1204363) (lf 141304359002305) (lf 9445579732637779984420) (lf 1204363)) (node (lf 1368103) (lf 1116998270033264704) (lf 1368103) (lf 1368103)) (node (lf 70922862469153) (lf 8264916056523206393896) (lf 70922862469153) (lf 70922862469153)) (node (lf 8121016421) (lf 1071955129416925232) (lf 8121016421) (lf 8121016421))) (node (node (lf 1204243) (lf 3326241) (lf 8781713149551467921500) (lf 1204243)) (node (lf 59927477723149) (lf 105564391079976) (lf 59927477723149) (lf 59927477723149)) (node (lf 778319) (lf 9298023798844391161900) (lf 778319) (lf 778319)) (node (lf 140203907735783) (lf 8191047997842755108872) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8043618171440365453450) (lf 3342685) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466531) (lf 131955757547606) (lf 1466531) (lf 1466531)) (node (lf 6241869851) (lf 1117019164847833190) (lf 6241869851) (lf 6241869851)) (node (lf 1859795) (lf 8191075021639542636556) (lf 1859795) (lf 1859795))) (node (node (lf 35736342749213) (lf 15301959780) (lf 35736342749213) (lf 35736342749213)) (node (lf 33539064504365) (lf 9298023787849274884120) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329693) (lf 936825693676134412) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768237) (lf 8117414153830718210074) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1351813) (lf 9482770506747171700928) (lf 8117414165925346115632) (lf 1351813)) (node (lf 3288670245) (lf 85772107743256) (lf 3288670245) (lf 3288670245)) (node (lf 9445602264933595545776) (lf 8855247895680004816936) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 893035) (lf 1112518862949941308) (lf 893035) (lf 893035))) (node (node (lf 10182981059645553180690) (lf 3244337) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 8707709976289488437388) (lf 131952938975276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353743) (lf 8855301942174068244526) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 8117306057544056471560) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 33537319477261) (lf 3309933) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564857) (lf 138555109113976) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 9298276029010826690656) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549845) (lf 8707655913298387664908) (lf 16980549845) (lf 16980549845))) (node (node (lf 106113677910169) (lf 783712106397941788) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187741) (lf 9150666008041444212760) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010214945) (lf 806234503587856410) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872513900345131196) (lf 9445732849527552720922) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9740061028098481635332) (lf 3227913) (lf 9445732861622180626480) (lf 9740061028098481635332)) (node (lf 828755251310133384) (lf 86871887822876) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503909065) (lf 1135017068535447592) (lf 15503909065) (lf 15503909065)) (node (lf 13429734148749317144620) (lf 999920069864292403) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 270361) (lf 3178813) (lf 270361) (lf 270361)) (node (lf 1071961176731410598) (lf 116560312827956) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 8855446060660679245876) (lf 1744981) (lf 1744981)) (node (lf 70926083956785) (lf 8781496930589865377800) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 121508719730829) (lf 3219847) (lf 121508719730829) (lf 121508719730829)) (node (lf 8120639541) (lf 6862900447727854010392) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520916) (lf 806232303356608520) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056889) (lf 8781641047976964751372) (lf 1056889) (lf 1056889))) (node (node (lf 11208532131) (lf 1080950779504255006) (lf 11208532131) (lf 11208532131)) (node (lf 7084401006900703232156) (lf 8855211860285916020764) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778806307) (lf 846775146974248992) (lf 6778806307) (lf 6778806307)) (node (lf 140204578824415) (lf 9445525687243228184608) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 548871) (lf 70926889590849) (lf 9445795903220870905888) (lf 548871)) (node (lf 125905692598437) (lf 1116988373153112110) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 6420223629252828135454) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079461) (lf 846775148047990832) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 85771370446980) (lf 3293461) (lf 8707854109065387671632) (lf 85771370446980)) (node (lf 4094009357) (lf 116558836432926) (lf 4094009357) (lf 4094009357)) (node (lf 1794255) (lf 9298275998224501112872) (lf 1794255) (lf 1794255)) (node (lf 69826572574827) (lf 7674476113383164837896) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10404369013426366930962) (lf 3342673) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 132504104607917) (lf 15034024032) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967253) (lf 9298239982621621616704) (lf 8120967253) (lf 8120967253)) (node (lf 2023669) (lf 6936669403027247153164) (lf 2023669) (lf 2023669))) (node (node (lf 105014166282395) (lf 11543863340) (lf 105014166282395) (lf 105014166282395)) (node (lf 105016045559963) (lf 900815593186639896) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245099679) (lf 1112519958971924488) (lf 122610245099679) (lf 122610245099679)) (node (lf 2072701) (lf 8117306067439661121562) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 141304358904001) (lf 8781587017975575740452) (lf 1089541)) (node (lf 11342766243) (lf 131954818244720) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268019740704) (lf 9150359772062875484200) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121016361) (lf 1153019922709741616) (lf 8121016361) (lf 8121016361))) (node (node (lf 1812127763) (lf 3260709) (lf 9445795937305731367006) (lf 1812127763)) (node (lf 103915728511117) (lf 125355600674856) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 1117002670294368300) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485287) (lf 6051252706886319079432) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18143888236557) (lf 3318163) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094074917) (lf 131956428636256) (lf 4094074917) (lf 4094074917)) (node (lf 16846135515) (lf 8265105231896812109908) (lf 16846135515) (lf 16846135515)) (node (lf 2007157) (lf 6493992581253686394892) (lf 2007157) (lf 2007157))) (node (node (lf 53330676293663) (lf 16912449603) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860077) (lf 1117002668952191000) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338081) (lf 990890333708189708) (lf 6510338081) (lf 6510338081)) (node (lf 139105067049149) (lf 9445579727140221845530) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2617319431) (lf 9482761497348356702400) (lf 9445579739234849751088) (lf 2617319431)) (node (lf 3288670217) (lf 95667712540696) (lf 3288670217) (lf 3288670217)) (node (lf 9445602263833815416992) (lf 8855274917277769089064) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040960235) (lf 990906279244038224) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3391797) (lf 2080579607) (lf 2080579607)) (node (lf 61026184060967) (lf 102266258800686) (lf 61026184060967) (lf 61026184060967)) (node (lf 131955422773448) (lf 1080973873409556526) (lf 131955422773448) (lf 131955422773448)) (node (lf 70926084202577) (lf 9445471630853560107016) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 6241361933) (lf 3260783) (lf 6241361933) (lf 6241361933)) (node (lf 1564851) (lf 6420169582758764707864) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861148) (lf 9150666049822886068324) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443416757) (lf 8117414146134136815628) (lf 16443416757) (lf 16443416757))) (node (node (lf 123705863938201) (lf 109961632899100) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021037) (lf 6346391615862070296604) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345490641) (lf 936847139119169562) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872510601273245884) (lf 6493992592248802672672) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 110511187370117) (lf 3178765) (lf 8117504244514963456060) (lf 110511187370117)) (node (lf 3959808045) (lf 98966515908636) (lf 3959808045) (lf 3959808045)) (node (lf 126458200178888) (lf 8855392010868080934952) (lf 126458200178888) (lf 126458200178888)) (node (lf 132507057873125) (lf 1071977669606621276) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 88520954929289) (lf 3375425) (lf 88520954929289) (lf 88520954929289)) (node (lf 62125695688749) (lf 136351522422836) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832804051) (lf 9372026952319524274228) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107185) (lf 8707800026287440527368) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8117414157133615939724) (lf 3441021) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953526453) (lf 9297870665461944008728) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232471708) (lf 806241099449761800) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153058410315284664) (lf 9445732841830971326476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1351717) (lf 774711504212951080) (lf 1351717) (lf 1351717)) (node (lf 9298010295745849426076) (lf 7822203199355556839452) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369789603) (lf 999897534305124384) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099733975230) (lf 8707709967489032486944) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 9518817198302440767492) (lf 70926621089889) (lf 8191147092427720228900) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 109963646165050) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 6420241643651337650206) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 936845487502917680) (lf 1892455) (lf 1892455))) (node (node (lf 3154370567) (lf 3244315) (lf 8781650092559614853200) (lf 3154370567)) (node (lf 26941055082509) (lf 131951999451166) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794187) (lf 9150368781461153497132) (lf 1794187) (lf 1794187)) (node (lf 69826438291503) (lf 8781280757807751200776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 102814874558611) (lf 3211609) (lf 102814874558611) (lf 102814874558611)) (node (lf 1080961229026328744) (lf 17047289982) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1549291054145634328) (lf 1008923977697722454) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2007219) (lf 8707556834106585333772) (lf 2007219) (lf 2007219))) (node (node (lf 855771900802187414) (lf 12482797626) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9224227824150620029082) (lf 7084360455804573614104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 1112473779751305228) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492541) (lf 6936768489915630878746) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 106501) (lf 141304224686305) (lf 9445723847825856102436) (lf 106501)) (node (lf 11745419427) (lf 1117015862219309152) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171361) (lf 8264925063722461151272) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121098281) (lf 936852088599216188) (lf 8121098281) (lf 8121098281))) (node (node (lf 945853788618670227) (lf 3162411) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 130304812884133) (lf 138549740404776) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 8855446056262632734764) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 8117288043145546956808) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4093878299) (lf 3211625) (lf 4093878299) (lf 4093878299)) (node (lf 134702859460773) (lf 126459138850916) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070875) (lf 9150593983432754987092) (lf 14967070875) (lf 14967070875)) (node (lf 8389566549) (lf 8191093036038052151308) (lf 8389566549) (lf 8389566549))) (node (node (lf 10625612834976808796184) (lf 837753102903230488) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311925) (lf 8855392002071987912728) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838173) (lf 1062947927746248716) (lf 8657838173) (lf 8657838173)) (node (lf 141304224653533) (lf 8781587012478017601562) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208302727) (lf 3260675) (lf 8781587024572645507120) (lf 11208302727)) (node (lf 97318121824393) (lf 13423018008) (lf 97318121824393) (lf 97318121824393)) (node (lf 14295834757) (lf 8855301938875533361192) (lf 14295834757) (lf 14295834757)) (node (lf 16846282987) (lf 999913474472263760) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429659287) (lf 3408183) (lf 14429659287) (lf 14429659287)) (node (lf 909359) (lf 125356003328046) (lf 909359) (lf 909359)) (node (lf 102157552558725185994768402) (lf 9150620984139798331438) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584194641) (lf 8191147077034557440008) (lf 7584194641) (lf 7584194641))) (node (node (lf 103914654638235) (lf 3408241) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564823) (lf 7822122132363240767512) (lf 1564823) (lf 1564823)) (node (lf 123709890977949) (lf 9372081028500401651824) (lf 123709890977949) (lf 123709890977949)) (node (lf 974951) (lf 9445579719443640451084) (lf 974951) (lf 974951))) (node (node (lf 1008894837821505688) (lf 783713205909569566) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139101174472885) (lf 8412471988117571960860) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709890896033) (lf 999897533902471194) (lf 123709890896033) (lf 123709890896033)) (node (lf 115457138711704186634747966) (lf 8191093047033168429088) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 900812293645844612) (lf 3293453) (lf 9445669817824467091516) (lf 900812293645844612)) (node (lf 1342130966160048162) (lf 116558702215196) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 126458200178822) (lf 8412724196293774934056) (lf 126458200178822) (lf 126458200178822)) (node (lf 130307900350637) (lf 1153043562411065438) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 101165808427158) (lf 3547567) (lf 101165808427158) (lf 101165808427158)) (node (lf 35737416605737) (lf 123157785346106) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376054807) (lf 8412670162993851039802) (lf 6376054807) (lf 6376054807)) (node (lf 141303419347153) (lf 8707854069482969071624) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214846491) (lf 3408255) (lf 2214846491) (lf 2214846491)) (node (lf 12953526441) (lf 8486258962213521129496) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 936823494652878856) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389615675) (lf 6051252716781923729434) (lf 8389615675) (lf 8389615675))) (node (node (lf 88253503491431971867082756) (lf 1080956278874701864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 8855392004271011168284) (lf 4362592287) (lf 4362592287)) (node (lf 1053968771944571042) (lf 1112519960582537248) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70927023841401) (lf 8191291205416773091360) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1335429) (lf 116061638510497148659695712) (lf 8117414159328276348964) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1116994971498381370) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221944865) (lf 9150666011339979096094) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143526567) (lf 1112511165563125808) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 148439304486918) (lf 3490079) (lf 9445804936808404729936) (lf 148439304486918)) (node (lf 59926672416781) (lf 94569274638376) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 9297969755648862617644) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 6493947543058389352456) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 120409073901723) (lf 3195229) (lf 120409073901723) (lf 120409073901723)) (node (lf 434227) (lf 131955623329876) (lf 434227) (lf 434227)) (node (lf 1549304248956256280) (lf 1035953272043389028) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2023603) (lf 6493974566855176880140) (lf 2023603) (lf 2023603))) (node (node (lf 999903581619609750) (lf 14228217940) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 35738222026805) (lf 7084387477402337886232) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 1112479277309526028) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672658419772) (lf 8707655920994969059354) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11074084997) (lf 141303956250817) (lf 8781713118765142343716) (lf 11074084997)) (node (lf 22542605918217) (lf 1117024657037197379) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695665) (lf 9297942731852075089960) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361844068057128) (lf 999902483382517820) (lf 1621361844068057128) (lf 1621361844068057128))) (node (node (lf 5704687641) (lf 3309867) (lf 5704687641) (lf 5704687641)) (node (lf 1062952877965025444) (lf 13423181868) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1513271053890756686) (lf 9150666019036560490540) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974385) (lf 9445453616455050592264) (lf 1974385) (lf 1974385))) (node (node (lf 51131384569883) (lf 3178861) (lf 51131384569883) (lf 51131384569883)) (node (lf 1098979476296319140) (lf 131956831289446) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 8855464099248444571744) (lf 1810525) (lf 1810525)) (node (lf 16712114405) (lf 6936768482219049484300) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625756967207516209176) (lf 1134990678310223896) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714830349899919622172) (lf 8855446045267516456984) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010313249) (lf 1153019920293822476) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664527037) (lf 8781641055673546145818) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1122313) (lf 3547567) (lf 8781641067768174051376) (lf 1122313)) (node (lf 101716705222793) (lf 131951596797976) (lf 101716705222793) (lf 101716705222793)) (node (lf 15302459524) (lf 1026930677478359080) (lf 15302459524) (lf 15302459524)) (node (lf 68727060930661) (lf 1071971072536854608) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429708439) (lf 3359035) (lf 14429708439) (lf 14429708439)) (node (lf 104465417232550) (lf 138550143057966) (lf 104465417232550) (lf 104465417232550)) (node (lf 14698602707) (lf 8264979113515059462196) (lf 14698602707) (lf 14698602707)) (node (lf 62129722499121) (lf 7674692286165279014920) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 121508719730843) (lf 3539315) (lf 121508719730843) (lf 121508719730843)) (node (lf 2023575) (lf 9297861658262689251352) (lf 2023575) (lf 2023575)) (node (lf 139103322218709) (lf 630578722608611336) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023655) (lf 8781587004781436207116) (lf 2023655) (lf 2023655))) (node (node (lf 1008911880453062808) (lf 109961767116830) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 103915996946589) (lf 6862963500321660567580) (lf 103915996946589) (lf 103915996946589)) (node (lf 1013431976714698912) (lf 1153019921233346586) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304358985951) (lf 7674638256163890004000) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1155211) (lf 3244303) (lf 9445723861019995635772) (lf 1155211)) (node (lf 1417261) (lf 136349911810076) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 9371954888128416448552) (lf 14027399305) (lf 14027399305)) (node (lf 139104396091565) (lf 1153051258992459884) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269787) (lf 3260747) (lf 1269787) (lf 1269787)) (node (lf 11216124826914795126824) (lf 138550948364346) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967038103) (lf 9298167921729048674362) (lf 14967038103) (lf 14967038103)) (node (lf 1153054011731837136) (lf 8781650052977196253192) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 6375612447) (lf 1138755) (lf 6375612447) (lf 6375612447)) (node (lf 16711622825) (lf 6862963498122637312024) (lf 16711622825) (lf 16711622825)) (node (lf 105784551419033653416149022) (lf 990890333439754248) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599003) (lf 8117288053041151606810) (lf 16980599003) (lf 16980599003))) (node (node (lf 88255274414894044227608580) (lf 1080958477897957420) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228243487) (lf 8855464061865049227292) (lf 4228243487) (lf 4228243487)) (node (lf 59930162520101) (lf 846775147242684452) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023808625) (lf 8191345248612301635616) (lf 70927023808625) (lf 70927023808625)))))) (node (node (node (node (node (lf 548869) (lf 70927023611969) (lf 8781650066171335786528) (lf 548869)) (node (lf 125906229436579) (lf 837765197531136046) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 9298275991627431346204) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681061) (lf 1062947929356861476) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 147337511141389) (lf 3195157) (lf 9445795918614033694780) (lf 147337511141389)) (node (lf 4094009381) (lf 102265185058846) (lf 4094009381) (lf 4094009381)) (node (lf 876611) (lf 9150620980841263448104) (lf 876611) (lf 876611)) (node (lf 1135037413930598572) (lf 6051162634893771505672) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10404224882845128286226) (lf 3244369) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132503030849705) (lf 136352327729216) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967255) (lf 9298167925027583557696) (lf 8120967255) (lf 8120967255)) (node (lf 1153054011597390000) (lf 5903651734897633214476) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 6375858207) (lf 10604339230) (lf 6375858207) (lf 6375858207)) (node (lf 4228341787) (lf 9150359763266782461976) (lf 4228341787) (lf 4228341787)) (node (lf 123710025162911) (lf 1062924286836965384) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846250171) (lf 6493992588950267789338) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 141304358969585) (lf 8117504231320823922724) (lf 1335435)) (node (lf 2751782947) (lf 1135012668542779456) (lf 2751782947) (lf 2751782947)) (node (lf 96718788228421268288241712) (lf 8412490009113151242280) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6913040425) (lf 1071953476324278320) (lf 6913040425) (lf 6913040425))) (node (node (lf 188435) (lf 3178789) (lf 9445795936206219739228) (lf 188435)) (node (lf 103915728511141) (lf 13423149096) (lf 103915728511141) (lf 103915728511141)) (node (lf 909391) (lf 954873083708735532) (lf 909391) (lf 909391)) (node (lf 132507192058031) (lf 8707556831907562078216) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043618172539877081226) (lf 3162463) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1466515) (lf 136353804124246) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 1117024662405972080) (lf 6376087579) (lf 6376087579)) (node (lf 1859763) (lf 8707583855704349605900) (lf 1859763) (lf 1859763))) (node (node (lf 53328528793629) (lf 16107266160) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064504349) (lf 963880281621315608) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051105) (lf 936847138179645452) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224768221) (lf 8191201130125690634266) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1105927) (lf 9482770506747171569856) (lf 8191201142220318539824) (lf 1105927)) (node (lf 31338833158153) (lf 86871619387416) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602264933595545760) (lf 7084387486198430908456) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 909419) (lf 1071960077420576828) (lf 909419) (lf 909419))) (node (node (lf 10182981059645284696068) (lf 3309873) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 9298023799943902789678) (lf 132506252353737) (lf 132506252353737)) (node (lf 8657969263) (lf 8191093033839028895752) (lf 8657969263) (lf 8657969263))) (node (node (lf 51129505521677) (lf 3342701) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515687) (lf 139654620758136) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 9372063005305799114848) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549813) (lf 8781442889593360089100) (lf 16980549813) (lf 16980549813))) (node (node (lf 123705863954585) (lf 810733704162213916) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472891) (lf 9372026936926361485336) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212113) (lf 806241100657721370) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445872513900345000124) (lf 8781713113267584204826) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1188972293469052932) (lf 3260681) (lf 8781713125362212110384) (lf 1188972293469052932)) (node (lf 828759099802173576) (lf 92369446043676) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14430052487) (lf 1144024267790204968) (lf 14430052487) (lf 14430052487)) (node (lf 13429788193594314407980) (lf 999920075568562268) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 204809) (lf 3277117) (lf 204809) (lf 204809)) (node (lf 130854635823270) (lf 123157382692916) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241820755) (lf 9298167918430513791028) (lf 6241820755) (lf 6241820755)) (node (lf 111225898279995991998988336) (lf 9445579717244617195528) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 846764701413228684) (lf 3375485) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362543145) (lf 7084261376612771282968) (lf 4362543145) (lf 4362543145)) (node (lf 1008927827197329564) (lf 1112477078017802248) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 991289) (lf 9445723834631716569100) (lf 991289) (lf 991289))) (node (node (lf 15235063971) (lf 1116979578335592478) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697964) (lf 9150359765465805717532) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913024035) (lf 936847139521822752) (lf 6913024035) (lf 6913024035)) (node (lf 140203773386943) (lf 7674692299359418548256) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286739) (lf 70926889525345) (lf 9445804910420125663264) (lf 286739)) (node (lf 125906229469349) (lf 837768496066019380) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 6862945487022662680606) (lf 17114325179) (lf 17114325179)) (node (lf 15906676901) (lf 1112492473865175088) (lf 15906676901) (lf 15906676901))) (node (node (lf 94567463469188) (lf 3326229) (lf 8781641085360360095824) (lf 94567463469188)) (node (lf 7315365933) (lf 117658348077086) (lf 7315365933) (lf 7315365933)) (node (lf 1925327) (lf 9372080988917983051816) (lf 1925327) (lf 1925327)) (node (lf 62129856929839) (lf 8117197971152999383048) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10404369013426501148690) (lf 3227987) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 132504104607913) (lf 16107765872) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510256153) (lf 9372026958916594040896) (lf 6510256153) (lf 6510256153)) (node (lf 2056437) (lf 7674539165976971395084) (lf 2056437) (lf 2056437))) (node (node (lf 122606352326811) (lf 11678081070) (lf 122606352326811) (lf 122606352326811)) (node (lf 138001394393243) (lf 7895990173451506008088) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612319) (lf 1153019920025387016) (lf 140202699612319) (lf 140202699612319)) (node (lf 68727732019293) (lf 8191093043734633545754) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 872488965) (lf 141304358772929) (lf 8191345250811324891172) (lf 872488965)) (node (lf 11745435815) (lf 136352864755832) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421857) (lf 9371720700947792756776) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121098341) (lf 1153018270221000752) (lf 8121098341) (lf 8121098341))) (node (node (lf 5570256915) (lf 3309861) (lf 9445804944504986124382) (lf 5570256915)) (node (lf 130304812916909) (lf 126455112319016) (lf 130304812916909) (lf 130304812916909)) (node (lf 1827023) (lf 8265096202707324796972) (lf 1827023) (lf 1827023)) (node (lf 140203773485231) (lf 6493974564656153624584) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 33537319477275) (lf 3342687) (lf 33537319477275) (lf 33537319477275)) (node (lf 64325524299813) (lf 136354475212896) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832853147) (lf 8412679184486756958292) (lf 14832853147) (lf 14832853147)) (node (lf 8389599349) (lf 6936714439023520940044) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342732825) (lf 17046790270) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860061) (lf 7896161310237346398232) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329681) (lf 1112510063635562508) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719085) (lf 8117504225823265783834) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 188423) (lf 3162371) (lf 8117504237917893689392) (lf 188423)) (node (lf 3825541129) (lf 98966247473176) (lf 3825541129) (lf 3825541129)) (node (lf 680003) (lf 9371783751342576058408) (lf 680003) (lf 680003)) (node (lf 15906726115) (lf 1112510068198965328) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893331) (lf 3424565) (lf 10268893331) (lf 10268893331)) (node (lf 7449485359) (lf 105564793733166) (lf 7449485359) (lf 7449485359)) (node (lf 131956429430990) (lf 1117002670428586030) (lf 131956429430990) (lf 131956429430990)) (node (lf 70926084202545) (lf 6936768480020026228744) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (node (lf 1466535) (lf 6641530511643681980440) (lf 1466535) (lf 1466535)) (node (lf 12839492372788973043740) (lf 9150666050922397696102) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9298276040562678857908) (lf 8191201122429109239820) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 123708011454621) (lf 1080949681804935196) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100906021021) (lf 6420223628153316507676) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025113761) (lf 1112503467505221658) (lf 123710025113761) (lf 123710025113761)) (node (lf 2089087) (lf 6936714450018637217824) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110512261243017) (lf 3195149) (lf 8191291220809935880252) (lf 110512261243017)) (node (lf 7181131823) (lf 102265050841116) (lf 7181131823) (lf 7181131823)) (node (lf 117661570236550) (lf 9150539916047970631720) (lf 117661570236550) (lf 117661570236550)) (node (lf 139104396091627) (lf 1153042462899437660) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 101715631349897) (lf 3408193) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737416622121) (lf 138550545711156) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482325) (lf 9298276004821570879540) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363537) (lf 8781587002582412951560) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 990895282651873420) (lf 3539325) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416622761) (lf 6420223625954293252120) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 1112485874110955528) (lf 1826911) (lf 1826911)) (node (lf 136905708437688) (lf 8781713105571002810380) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 55528357437477) (lf 783718703467708456) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808193998979228) (lf 8855220867485170778140) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772475619) (lf 1062947929088426016) (lf 15772475619) (lf 15772475619)) (node (lf 9445881518900173848766) (lf 8781496943784004911136) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1106053) (lf 70926621089857) (lf 8707655926492527198244) (lf 1106053)) (node (lf 125906229436549) (lf 1008908580441292858) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 1080973872335814686) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1112503468981616688) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301854215) (lf 3277083) (lf 9445732879214366670928) (lf 5301854215)) (node (lf 59926672416805) (lf 136350046027806) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925259) (lf 9371729710346070769708) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567834702) (lf 9445363544462503018504) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 120407060603027) (lf 3227993) (lf 120407060603027) (lf 120407060603027)) (node (lf 1080969475564880044) (lf 117661971955796) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12691900407449786155032) (lf 1117010368754810966) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2056439) (lf 8781343810401557757964) (lf 2056439) (lf 2056439))) (node (node (lf 999887088878043286) (lf 12886040640) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1126003273486450842) (lf 900818891721572376) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194654) (lf 806232303625043980) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889361469) (lf 7674638252865355120666) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 2483134469) (lf 141304224686273) (lf 8707863092075386617892) (lf 2483134469)) (node (lf 15503515811) (lf 1135030260728823904) (lf 15503515811) (lf 15503515811)) (node (lf 106115557105825) (lf 8412499016312405999656) (lf 106115557105825) (lf 106115557105825)) (node (lf 1621361844068073572) (lf 936852084572684348) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 3556974611) (lf 3195179) (lf 3556974611) (lf 3556974611)) (node (lf 130303739076749) (lf 95669054717996) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756686) (lf 9150593961442522431532) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9372026984762365821102) (lf 8191075019440519381000) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6241361947) (lf 3228009) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163571364) (lf 131956697071716) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698569883) (lf 9150666041026793046100) (lf 14698569883) (lf 14698569883)) (node (lf 8389566517) (lf 8707601870102859120652) (lf 8389566517) (lf 8389566517))) (node (node (lf 10625756950164884652056) (lf 837753098071392280) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221912093) (lf 9150539907251877609496) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321697) (lf 1112518859728715788) (lf 6510321697) (lf 6510321697)) (node (lf 141304224653501) (lf 9445669799132769419290) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1122439) (lf 3293443) (lf 9445669811227397324848) (lf 1122439)) (node (lf 101716705222821) (lf 116558433779736) (lf 101716705222821) (lf 101716705222821)) (node (lf 15369674885) (lf 9150449844055423057960) (lf 15369674885) (lf 15369674885)) (node (lf 1126030764565946594) (lf 1112511167710609488) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10671546515) (lf 3424567) (lf 10671546515) (lf 10671546515)) (node (lf 7449468967) (lf 126455514972206) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 9371981913024715604014) (lf 14430150867) (lf 14430150867)) (node (lf 7584194609) (lf 8707655911099364409352) (lf 7584194609) (lf 7584194609))) (node (node (lf 121506840682651) (lf 3359091) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023615) (lf 7895909108658213191704) (lf 2023615) (lf 2023615)) (node (lf 139103053766869) (lf 98415686901772) (lf 139103053766869) (lf 139103053766869)) (node (lf 974935) (lf 8117504218126684389388) (lf 974935) (lf 974935))) (node (node (lf 8265006124671624773784) (lf 810734803673841694) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557073053) (lf 8855193845887406506012) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345474209) (lf 1112511164086730778) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634616894) (lf 8707601881097975398432) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7379454317793297612932) (lf 3326221) (lf 8191345264005464424508) (lf 7379454317793297612932)) (node (lf 1342130966965370924) (lf 123155772080156) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1712329) (lf 8855446054063609479208) (lf 1712329) (lf 1712329)) (node (lf 139104127639725) (lf 1153057309192093790) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101165338640520) (lf 3162443) (lf 101165338640520) (lf 101165338640520)) (node (lf 62125695672361) (lf 125356808634426) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104422856248672278) (lf 9150539925943575281722) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419347121) (lf 8781641045777941495816) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 52229017165851) (lf 3441023) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526425) (lf 8855193843688383250456) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451359) (lf 936847137911209992) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523833403) (lf 6493974574551758274586) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274378863047984037892) (lf 783720902490964012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 8855446047466539712540) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 1153019921635999776) (lf 1876069) (lf 1876069)) (node (lf 70927023841393) (lf 8707800039481580060704) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1138823) (lf 116061638510494949099438144) (lf 8191201135623248773156) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1008911878976176192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567473) (lf 6420241649148895789096) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040911015) (lf 1062947930162167856) (lf 16040911015) (lf 16040911015))) (node (node (lf 148439304617990) (lf 3178785) (lf 8707863122861712195676) (lf 148439304617990)) (node (lf 33538124849165) (lf 95668786282536) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449747535) (lf 7084387488397454164012) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090855) (lf 6936669400828223897608) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6862900449933387776138) (lf 3244381) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 483379) (lf 136353669906516) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 1080989268317175908) (lf 1794139) (lf 1794139)) (node (lf 2056419) (lf 6936696424625011425292) (lf 2056419) (lf 2056419))) (node (node (lf 999903581552459926) (lf 14362435670) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738222026797) (lf 7822257240352062128152) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 806241099718197260) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 8781442897289941483546) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1122437) (lf 141303956119745) (lf 9445795905419894161444) (lf 1122437)) (node (lf 2751782949) (lf 1135043454868357240) (lf 2751782949) (lf 2751782949)) (node (lf 141300197695649) (lf 9371729708147047514152) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925227) (lf 999902479355985980) (lf 1925227) (lf 1925227))) (node (node (lf 5704687645) (lf 3326251) (lf 5704687645) (lf 5704687645)) (node (lf 1062946280693858444) (lf 116559775957036) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1513271053890756686) (lf 9298239971626505338924) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584211053) (lf 6493992579054663139336) (lf 7584211053) (lf 7584211053))) (node (node (lf 2214830093) (lf 3195245) (lf 2214830093) (lf 2214830093)) (node (lf 1098981675319574692) (lf 136355548954736) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725987057755) (lf 9150666047623862812768) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114389) (lf 7674638245168773726220) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357631641) (lf 1134990677303123992) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714816837451367415836) (lf 9150593950447406153752) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8657838161) (lf 1153057303689166860) (lf 8657838161) (lf 8657838161)) (node (lf 139104664395965) (lf 9445723842328297963546) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9740061028098481635332) (lf 3383707) (lf 9445723854422925869104) (lf 9740061028098481635332)) (node (lf 6789194545579406164104) (lf 136349643374616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125358554284164) (lf 1035937876733116456) (lf 125358554284164) (lf 125358554284164)) (node (lf 68727060930605) (lf 1112519963803762768) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429642887) (lf 3391803) (lf 14429642887) (lf 14429642887)) (node (lf 1071961176731410598) (lf 139649654702126) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 8855274923874838855732) (lf 14430134419) (lf 14430134419)) (node (lf 8657969233) (lf 8117414143935113560072) (lf 8657969233) (lf 8657969233))) (node (node (lf 103914654638221) (lf 3252619) (lf 103914654638221) (lf 103914654638221)) (node (lf 9076653869361316282518) (lf 6346391613663047041048) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890928797) (lf 1112466082901360648) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023639) (lf 9445669791436188024844) (lf 2023639) (lf 2023639))) (node (node (lf 1335331) (lf 954849991749959710) (lf 1335331) (lf 1335331)) (node (lf 139100905971885) (lf 900814493943431196) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564941984) (lf 1153057304628690970) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887647) (lf 8191147090228696973344) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1269899) (lf 3260687) (lf 8707863105269526151228) (lf 1269899)) (node (lf 3288703013) (lf 138548935098396) (lf 3288703013) (lf 3288703013)) (node (lf 647235) (lf 8486529186987256873000) (lf 647235) (lf 647235)) (node (lf 139104127590573) (lf 1153052358504087662) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 32437673631771) (lf 3293515) (lf 32437673631771) (lf 32437673631771)) (node (lf 11216124835161333678124) (lf 13423345728) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108007568553951382) (lf 9298239979323086733370) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011731837104) (lf 9445732839631948070920) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2080595991) (lf 85771235647516) (lf 2080595991) (lf 2080595991)) (node (lf 16711622809) (lf 900814493674995736) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664121374) (lf 1112510063367127048) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980598971) (lf 8191075029336124031002) (lf 16980598971) (lf 16980598971))) (node (node (lf 95119098552483) (lf 1080958476085649452) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341871) (lf 9150611967044938924060) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 936847139790258212) (lf 7852630117) (lf 7852630117)) (node (lf 70927023808609) (lf 8707854082677108604960) (lf 70927023808609) (lf 70927023808609)))))))
set_option maxRecDepth 524288 in
private def p43043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8948ce87fb101a26bc4d4875b18d546d68d291ad930e46a603f817d02ea3e6a8d2c1a100fe46040cb85c9044a1fec4d7476b8eb20df43b551758a4e060c084497d82c6265c4c083771a9e1f661aa844a8fa7073c224442d90da258c448826f81520422112c07f00fa08944c387d3234a26140e18169044a261c3e9807f234a26140e181970b0e267c718855f133a140c28289a918d62602112c07f1f42060c83281751fca05fc0c08e2f00fa3d24715826f0b96417c09d8985039a073c4c0899706d210b447888ed12c225cc46b897106820894168898f05c20b7434584130fb226ba137c97d00fe3e840c1906502ea3f940b9807d1e92125424891a5235216644d088d113260e14826816320be00d4041887711d62404137898f22ea133c8d6426f8132041413751ad8b66415a3e9c07f235a1f4c4cb91b3880e112c1a481948fa746948d68fe5130a01fc0cb856f1c5e3e8424a8491234226bc2c983f701ba065420684111326263c1c4838505aa09b43e9904d131a25c41ee8973132223b485951ada35206fc8d651b1821246be865886ca35b38c44d089810a26143c4d4899d0e7e1da28d5c513130146a68d28984a34f00d404151a580fe3e8403e81331e91468e20882dd06b20652137c26f091523ce47988f512dd46860d0807f004e006400f8491233e065c2c88415032a2eec4d081b31301467e4c381ad134146764c381a91301233e4b088ce91bb25cc46e49bd946e06cc4de519b845e0b741a28260940b104416e49f993f228128ccc561034b26140d28986a32f01fc03e8f2503063c1a8cac997135220044d749f993f220045005193880a0c16117830505b946463ac876a8d9f1b9436d86cf2131463e3ac90eea2db1d0c33c87c294671c843e34a2588261ad2510ca25146628ec40c8a20944b28948b68815143d45b640b8819146544663a1916c947328e488c51778e8e0cf251cd177147145fe0a78f1091a3103c8bf485d90ba23428c6c997102e269a8c5c75b0ef21fa20d2c1a5132d462603f819700fa3c1c789817d130d461e2af8168a2af15840e79156a30b0c841ea836d0e8e0cea8abc07f00fa455a8c1c44b068e0b728c0c07f0b12065a8bfc07f22fb0c8c3c28398a2f701f418682c100fa009c00c830d0cf6087c15d4a399452206451c51798e861f1a19fc321067d45de3ff8801143d45d635582e0a2bb01fc191915ca2e71de43e2517186420db419d516f8cf6087a8b6c6790f89066e06884150329065e0cb8355033545ae09b8f06a2d306dc8b3c86f22cb25944505163870a3dfa8b0c7470f8d28761c28a1ca2bf2174479515d88060e424abc7590e820dcc3b5485f90be255c385515b8f8a058c2b348ef91de23364b588cca2b31e143f6515787b605b28aac7790e55454e3a5833ca2a301fc03e8168944b289440d8a3486730c8419c433d86420cf2520c28905163d1251fca3f14821fec512514fa02e0a44796514d8522452e322866685c71de43f542e185c20d4c1715149819e03da8a3c0d501ed222e4a7888a8f9b14bc090433786420cda3e4c7cd0e1e1f228a2c3230efe0e5a8a1c75f01aa135c27f51418eb21cf4637513f8e861f2c89ec71f0c2544ee1918390a26b1d6489a51398e8a1f2a634c3f3085a234e1a088d311d931663ac8c68889b1d7411b85f10c4103ee387872109e103ce07d834901e5112622683450891315e62c8c510ffe315a89bc7b5109a159489ac37d0e7e1dba899cd091a86205c6a351319a1635443fd8d52a25f0584021808ca25b20bc20487eca2570dec133512980824422893c0f903260d7a49cc377038a03e242cc8591271023e03e82b70082023a892c37504ce448e1a98444a2430de43b8511f8086117288dc7592235447603e8043011d446e1be8770a233290451a8807144909a613483550fdd24d631e893f12ca24d288bc75f0d42126426e858b0f0613fc1aa87ec98e70aa40474c718fbe173435b84930b2509a63ad84ff0e421fa2131c263068e09a2637c37d0edd2eee06880cf0b2a2ede24a802a97632ec45db8bbb0a022efa635c37f0ee131a61bf876e97732ee46398c790a0231ba5dccbb918e2140c6354bb98a0e14346344bb1975e2ee42818bb0975f141c2868baea22b08e42f48620a2271cf43b45111806e0a54887c085221b0bf4885c86f12ca230a884c07d011d441e4b188b4a20b04a42b5510390e644064a78920a1ff00cc1258062917b216445e50fd8df2133a457c92d115d43ee298872a916f259445b50f9859e027a87bc09f218f431c45b50f58a6a1262879c03721860212878c647059609d2877c73b0ed943b61bd8260a1d725ac4ac50e99152439e4b28862a1cb1b1433250e38c8a1992870c3411196234e4b988d2a1bf096403a50dd81c606da86dc8b512c621b286cc6eb21af12b426650bd882a1de485e50d5813e434e2418274a1a321b4867c96310f14336076835ea197258c44850c99126431e4b2887aa18b25144968874a18707dc860c8711157257c45550bf891e132a85ec75b0b12208c3f650bb8eba08cc1af50b9881e1e141ca42118402084401550b786f6035485a80f7095e015c03784709a9f0ddc0e580f4990f42dc6a78631190d42de3118627191134be1198620976714342898507176634bc85ac0d509fd42ce1b0839d084d082e0ff820b0055) (q (ReplayFast.packedGroup 6 0x3ff28c0c5b31ec1443e017824d221d231e49688c6a2b3243449284b922af12042a55151a2a2455c2d485b32145455e8a890910b42425a8a8c5ab0b7e16d48454093804a006c049512da1760d7c2388473045a1244257802b09be13fa890c035027e020a5ddc07500e60dec07a4a43807e117251fc5bb098128de01a8089145343143324a27925a251250fc04508bd166e1bd80f88b2f166c246859693d7123c249859493d3036427f49e78eb6103c8ac47ed8eb61fb24edc37d04cd2756190837106750c1603f83230609274e37784ce93a328fc4e88a270fea28a24e8c801101a290a4d7c1e121e5267e030887990f2258c430497386920d140cf49018b9615a2468c04910530214437896510c601823b6c9010915197e042843589720e4643b88eb12190c162068390835f06bc03f865f044a25cc4d5899f0b3e073c0e881c9060a26144c38435085e27442e588290d7a274c4c9832311a20e644d787170e1e1fd43b689a893a7260403f807d0032007c07f8f0b1f2e128425e890512ca21bc07380351d3a0214038826d2326263a4e8c98500fe01f44e88547133a274c4c980ff029a3c2a4e9c07f064603ec1cc49d1930a01fc03e8f4102663e624b8c97113a9272602489bd810a21c403189a592be21924b9c973133f26ac32f822512fa26a440589a092fb1d648904973835e197c4d585cf236a20a61128305134e10d43fb8809135e26a43ad912d0e1e1db2410c38513251dc63ac87708cbf06bc21d915d092e01f44d58993060a25cc0e0898710520ea41d68991131a0aec16082150d0220f44d488210cbd20a64c3843b060a125403f84911f2a20840c189a9208e20a42cc4973934226ac24a8569130a15141d79044904310ec18289a122ba264c07f8985039646aa32fc9ab00fe01f47ca83a9075a26444c682bb041208544c4863313490c168ae899300fe073c0e48985130e0ebc07f8f94835f125c248865f060a208442081af05c2101441fc2dd04721ac20d7c19b092e124435b81ae9043066c03f8f77044a4694224883f1042112c2018987131e264c07f826d130a0f5c4c648218cbe0c141bc897d13550c16468840923020c144c3465f833601fc7bb865f03063f7c46f88d108120c160cd807f1eee01f478e80270032264c1c280ff1fb626141eb83d3131a09b4144898f1f9a0c1410c465f833601fc4c38197234a208446f87df035f263c16a8fe2833706bc4d5865f033606841ed89bd0891197e32f819b034225cc4cf89bd937a066c0d0882511be2eea4b9c9bd035e12544b989d0937b06bc4d5865f0336068441c899fa34a261a4b8c9d304da276232fc19b034246a44b88985034e068c32f89a1130217241bb918292e346a40cd81af12e2068446f89ab07b620942244971833606bc8ab89aa91bf12542488599133e164a0d9c87b034b259449f419b8336069446f81a100fe12540cb84910b2603748dc89a1132e06cc07a898091bf06bc4d588df034a01fc0d081970b0e46e40cd89bd044a20c44d48971130126f63f9918f2329237e8e181a4904301fc8d141a5833606bc0d0807f00fa069446f89bd144e20844ed49bd844a06bc24a8491137a46a42ce89af10021d7c8ce89a921de26aa4dec9eb13d220044f3875921de467246fc1a5044a066c24a84910b3246a44f089db100e27aa0d2c19b092a12448a881a100fe01f45dd81a50b9205a20cdd19f035e068446f9181033626ac41191988337068446f9181035e066c41185cd235227a20cdc1af135608943ad90ef033646344d44821a35246642e3865f02d227220cdc1af034201fc50f88211056289c51b81ad137a066c4f4519f91be06848c0919d132d287e0d08a1f230206bc4d591b5233306848cc85e2943f08942e191a1143d43be1bf90eea2a316645dd499f80fe101c06e819491bf46844cb4585881220b422541af835e26842c288df133e260246fcbbb0b0a06bc0d088de9777068403f81972359267e0d0807f0356261c203819501ba14244cf48df86ee237c07a49738ad2197a46fc0270032007c24880d5177516160d781a11342265c8cf81b323722604200c0d101e906be20081af132d100646f8401035e06842c291bd12e645444c24973889225cc4c283d30abe264405e899ca37b068c4c04585880206842c2918388960d5407a497d93521fd44d7497392fa26122c2c401044a0de41bb88df235226a44c087f5135e16144b8c50b133d237e8e28986907f10148c14401835e10044cb465f80fe01f48de8f0b028e3e62200c83f108220bc3f991c5034201fc03e8987135e269c4d4817d23521d4c20087730e5e17243eb897112ea25cc4b5896711be197c0b6915d130a264c1d7838b863e03fc1c5465f87361e7c3ce865f131a0f5c1e18985132604c48e3c31f071547160d781a100fe065c2c391c5133e265c203883f032a26a4068850b130147160d081af234a265a8dcc07f23670d241a28194a34b01fc8d941af834206bc11287fb234a46044d751a5a372261a0d7c7f3237246940d0807f00fa261c8c081970ade26bc3a9877323860fdc3eb898112e206bc1b48973130a23b40b6839b084d470e03f81a1238303440ca91bf868a03d28dec12d02623d028ddc8ed12e625c28dcd1a5082e068403f807d02e605a40d251b791de109a8dac4c7133546968d291b50b92) (ReplayFast.packedGroup 6 0x253c48c44d592be1352429c95f10a5243e4af893691ff257c48b48d592c62352427c963109d23f64b1894891f7258c493470b92ba1c2a47cc95b0e15135648784d4891723f424548f791f6122a46cc8f90915235e47f848a91ab23dc245434191b20d02459c8d70681215646a8340845722cc115401590aa0052428c8510029216e42d801490af215c00a485390a60052427c84f00294bf603f8196a397054c04650ef8eb243ba4f4c4df13d10b8e3ad82e28f9b01fc3e64c6b8eb231aa889c759222531be3ac8c6ea22b1d7488a412380fe048a08fc07f023d049603f8124824f01fc09347e98eb61fa21ccc32307310e5e19183968fe31d6c3f847eb8eb61faa090c07f0241024603e8090811701f4045476f8eb21dba3b4c7590ed11fbe3ad87ee816b0c9c05a433b86420cea697c75d1a5d18863ae862083d70c940f5408d80fa023285ac75f216913fe3af84fe8e3b1c748e552f3a5e64bee8978f4a925725344a7892aa36304cc05491b101114bce8218e3925e64bdc97cc05708f200fc521807300ea116c27784ed0c2617a485b8472a5ef015c01e825925eb11e403a52f39dba4bbc83852f1852241c2977c0e725db00bc024806110de218a975c04509de4ba63088460a5cf12c424c52e58fa2354a95fc52d257d4b8e3b28b3ea5c3020c02492c69113257c44480c292a324b44a852df8c8a0a4451b52dd8fa21a6a437c96510de4b6a96cc05325b14b6e1488084a5b301541af51dd80fa477296bc291010d4b56320869aa5a70a44044407b806201ea908c07d02c24842967c02f259d4b46073890d00c221ae475886aa59f020c43bc87711d6243425d52cd920a4ac404152cb805e4b2604192c790de2594431807b81ce018203cc079002e01ea962c7430f894b0e2e984cea1d71e6c2a6422381d616dc0de421b86821c2c87588d4803b088c00e821aa583136429d52bf8a561caa95ec00f02194aee2999214a3e74aec0a291f2a5773c8409c8f7aa4f722f444c48db868223d446d521590924854425489392ca224a451d27b11454596451927b00c124768b2891ca5734adc78f8f0d02623d3295bd2b7025a051c7d252b79fd204ec7bc52b5849a48f2959c8632563259443752af954e447c956c20d04c54aae07592a981e62972953c03125354a96022845ca1730c8c85c52a38a52159a950d2a11ec204f478952a1827205447dc529f8f061fb2885c79b0ccd323e017824d010a442c1804c8d991a31ec3ff8c8ea527101c949819ca52f107494b4395864610341ca529d90de2594431929b81d6018294cd299028a04bc0a48f10a5334a640a8813d1e0d4a6679181391ef947d624184810f3647d294bc38515e14a565858b010ffe2c1a949c34908854a46002827491232244061896311094a3e2da854ca51b107c1de51e9a3da47a2945c14b029e3d5a464c8eb11914a260ec81d506ee1112943c0e101854a1626b872aa50717dc31e51f5a3ea199a4acc9590e1549fe93f810ca5030e1475049318046087244ec931113949fe0078278a3e704bc787489782e60b1c8ff889723e6253c45d49458f2a199c4a2892d10ea499a93ec5f70cc949ee4a78866a4f3167c93bc4eb0a9549d6075923ca4e705dc2d690dca4e303940de526f8a9649b68fd8904a4d717dc2728460927f24fc4b28904a3bf477c04249d38b9a274a934c2ff1186259443792678296021a932c44306aa03da931c06501864986431888792ca221a432c95f10ca48f292fc0e103b5497623e8a42a4b70d54221525981ce019e126803100ce495e180886512be231292ac4ef09da48c249cc0d11271494e072925190e647f40de524f8112039c43889a500cd49360228460a4971594277924989da48ca923c0e5018549164af8888a48702a40864b95972a0ea45ce5241849a48fe073923d8062019a1c9c323072548ee0da92399122258c44f49018a52240291bc4c1037a48d648688a591d62292919c49924631954329872aa45f10740dc522d874609da915c2c1043948a61428666a2e714a48f691730b31489e03f8498a44b1754265522380c6439e873893ea25f01f489751bd8ba246f2910c7e70b31487e01e80ef04b601ea90ec7110e3e1f2a90dc47d099548661648ab6a42f1f7c35b52158e761f2a909c77f0725484601d808ca41f038c02f520d85920bfa8f9c48323e5481e883893c9243253c4909206a41717644e952098bb2133a903c4eb0a9d48161608ac491cf253c473520391d621da900c139010d47fe240826ea3fb253c45148b5916a258c46051fb92ca24728fcc38515f147de1c28afca3eb250c880854ca3e70e1413b51f18a5216628f6c5290fbe47b28f7c52923db17242cc51e98b9647a28f5c5c5098147a60b085290b32159c2b487e523cf1d143e251e5829215328f1c5bf09814786490894f121213028efc87711d6243426051dd82c202328edc02f0109476626091d786024756463890aa3a7241426051d1890646928e7c75f0eb616728e6c75f0eb6164a8e5c34f0e4e18828e4c02f00c510b6096842d224147164a78896a3871bc435b51bd8fbe16628dac03f00ed46b602b847908e146ae16e86baa353091488851a5a32602128d1c79b054a054433390c5010d46865138922a33f10cc21f835ea3330c9c192802aa3274314333518d849a2a9a8c1c5b30b82))) (q (ReplayFast.packedGroup 6 0x24996c2c90135497e1488bfb0906129c83984a520de4cac821829110ea21c451389a50cce19943c985f720ea1744300901b008a117423c8edd005e012492f532b85224c6c333894724062fea98dc7932646174483a4229844e41b4838829104524bd45fd530583ca00aa97ac173044e41c443690cf260a05cc867931320da4c6c09d92f4a63705cc86793130c8a4c6a114d0710522089c836822917f525e64718978a653186c2fa514b8cce2796244854c845327948219071053a21d4513914b20e2191411453278c12184439553258a6a256a92fcc8f049a105c92f805e8453089c836822920e21e4c83a89c113ca410c43690cf24061db400684e893cb08a4113906d20e20a4432289e4a6471e343c9907508821bc4990c7df10914b5e0768c7293cb0ba443a8a27240606847198e370cca199c39987930f1e41d422086f113821db4228844f13ca288c38583f522be10aa4e0c51f0a42256c8374229844e41b483890731382053411492d6a63705cc8d892f5a5ea3e8a114c1730c8238cc71b886d0452433c821931325ea3e8c09d91b0a5eb38d471c818d031631cc978c03f00ae4bd28d8d0cb0a4a4c6c08449c1a0e241cc113906d1c6638dc4e09043053a08a45fdc14d010d08a6167829d0c8221d443691b1144e231c4a890cf0cce0bf417f91170d32027c05087930f1e08a41fa83670fae013c4e5c8b312ed27068389073044e41b45fd92f11382053496b49c185d219040d08e331c6e21d44368a270522199433387330f261e3c83a84410ba241bc29088d508a2113c385915f029a27044e5818708554c7e272854aa63b432c292810d2637004446a531989d61542983c52524854bc6838812925ae04a42cf907120e61904113906d10ea21cc513910125e2199c3c990750ba241bc290927697f7089c8369071260e2fea986c04900c14c1e838812925ae04a483990710c82089c836808110ea21b44388a27117a491497886670f2641d422081db01c205bc01a84eb01860294007801111aa147c093838304f12fee0ec844120ea1f240a687930b6a2fea85bcedd05b300bc0414227844e05cc16c848120e212948378291031e258c7d150b38dae410a113c22705b241c425384a520e642dc8374227a5e20b64241822720e21294837842310ea289c33383418f1a240216cd071068242cc8389319261a4c649838341044e41c498d829123b60b6476e531b868231c66389070a6334c1c1a0822720e221b486786bf20e605cc98982d9260b482c82142d98d7a0a449828e351c72077406880ef262e31cc16c531782e6064c0c6906f1f46149c4b15315802609d2989cedd2623012404e530f853a476a986d04326170a742115307868241c498390b38bae42ca16cc35f05b20c62984c4b108dd4c1e1a090710dae41c4113834120860764982c44121654c0e024930185aa027a97fc049013d48ae4a888c705fe0bf434d83f706ce1fec3b98429244323cc3cf4341a5e2108c1a0817325e621b4867920a86834bc491092f108460d0483792f3044e41c48d89073059241bc71c809f0142011c02481831dba12c47d187cd13d211e42374341a5e20d04910c87b13874ac4211c03501090d0683892f125e6488483988f520ea15bc4e181a11c6638dc915809f01420004028804f010a21d446382ff07ea108c1a0889d02660622915c2c925e5488629485cb059e12bc2cc87cf222e252c4a992b11106484e0428001013d270e97992f1010e21b486789c302e6482e16480a093874bcc9789071010e21d445e822713863e8c2978123070647b632291bd859209da8d8c86d219e21d44a88641059e445c04f80a10aee003446a51738b32449e3c2840f0725270e978808710da432c86789c320de2f760c19175179b002404e49c3a5e64bc411385cb0a5203f4043886d05d212bc2cc90b920e20204160864513862f745e6810511a9445e32082cf0d35274e2e5852909661662113d071044e274c0ab8fa3025200d425384a520e641bc041886d219647fc0b990b791ea42ce369907498e7095412e835e98e31afc8394363809221b4867809e844f055c7d180a9006a04a4838808125e2022443a886d118e432c1b1904313a611fc24191ff146e17dc1138601203600f404c809705fa213c11d81df2455089e8388129006a4bc40448875144e274c2418667146e1ccc43690cb02ae3e8c0548481021a1dd41134baf808a08724e9c363208604a4838803525e2022443690cf10ea22f432282c912f7027c00582748bcb0124274c2c9013d0d8e17492f2844f3b74094886d2196055c7d191ff0152120408683f908fe21c492289a5006a38cc71b817f0092213c2f280e70186030402f84e906c6089c10d496b896645ca4b4c0d1224d1aa6354911692cb135c85b4963806a46c24b0c4b318e1257e256920a92bb12cc4e9495b896646f24acc4b32441253e13f8a4084d31d6c134494980fa31ca3abc513175d18663aa861889ef1d5c27b47d78ea61f5a3eac7530fa90cc618e8330926f0fc485948f98646484a47ac4b323d9238e47a88e291d7258447c48b392c222ca42dc8eb10b522fe47588be916323ac458489b91d6226a447c8eb111d220e475888291b3259446c485192ca2142454c965115124b64b58958924f25ac4b4422b925a08aa474c92d11d124664a7897a922f) (q (ReplayFast.packedGroup 6 0x25942394363a0e63d2c42d8f4b094e025413e812905120b5480d80450c1e11841b18259043a0074011874d13aa01c21b1cedd06c642da915c60b0d0e1d14230485b8506410a39cc7450f8d10ae144901a844f1a1c2b18460812b089c7a58095143d078e005809a812f0104154808a812b089c7a581531f4602a404a8481012e05cc0df922b112a471443f847f0086060476e80310092214c0f0901b12924cb4821418188f2015c0394097812a129483784a720e6089c7a58129085641b4241848120e2447413e8097245622648658a2712361ce493c901b057a4c8c3008668812f089c7a5911d04fa054c7d180a9012a120c23f8099012e060480d803903c2215c45e82748303025404b8099044e3d2c0a98fa3030205fc88e827d090641c40f682a920861b5c39c893d03c6441c9484739a0e20254252906f094e41cc24d82271e960aa482186d704fa010c0a9842b20da120c03e885b0cca199c83a85f70f1a256c3ef85d108c2447c24985310b2e13c427e846508ce1cfc3a680b50d76082c423821f080a08d416e41e3844e3d2c0a98fa3015204a4215906d012a120423f8e331c6e24f44a08943128e213c92291011192078c93c82fd05fe105c1b381db10aa038446680c301821ce419853498fbe164a9a3c0a9026e04229a2c7890729036e06b80db00554d0e867809ca683471443f809ca67b012476e522b8252054c1378fa2812b089c7a5804320e21914915809502e6287c88e812902a6070413e8fa30a4a02a48d88109127a229c8e2848b0026001c006933d058e0b2482189492036180433281f7267f1af411d8318a67b028c99dd0c704e94ce60b08090a66f1e4c36d866aa66b078413a4095844e3d2c4cc8094a667180431c4095844e3d2c04a8a1ea66316842a552bb896643d24f1c033109e21840314241858e027a04ac2271e96010c12089e31dba447404a92bb008e12c423c847108ba01d4039861f041a43b2997c45b26371d243095315807207f493580c8a627015c01552bb812a410c1138f4b13c63b7488e827d2456054c7d18525008641c432282c9216621ec051818320de4aec0098275220e11e436b893d24fa117295dd0710c8a089c7a5911d04fa48ac7d185250086090403e876d11aa22fc49e891b04ea49e40ef885b20ea1f7c2cb92bb25f7124c4ad52bb89661264298805709fa02d4015485b8f261b6c3334095844e3d2c4f18edd223a09f40a98fa3015248ac292804320e209044a4901b007219140f092bb10b61db444d88bf0212025413a52bb844e3d2c02192bb096211e402b845b00e64bd68a1846e93c7089c7a581531f4648ac29290710092278c82191e9850a47a24f1c2271e9600c402481531f4602a49158525008641c412089492036191442d92bb20de060c8d8891b24f216844f152f38bee07da95dd0710a7a4c6c95d87c913594aee378895b088217443ef92baa45710ac83651e9859242cc43d809ea16722dc32282c9262a236242dc64503c2216c3b64a0b859243dc8f649c1896647a247bc8ff123d23ae46a893c8857089c97d4241a0e610ac12045e798e209d226ac91b0a9510ae35f90708483089c7a58999048241cc4759043059e0b845354241844e3d2c71b8e3320e241cc21588eb208627040a98fa304823b7401d82cf05c213543808a0a89ab02a429282cf0c8238cc71b88d90eda235447b894b113622fc49e891b0d321a6c983917521e2199c33292790f9e0e241fd906f0bce1e4c3cc85f70b2e1f5c23084f312ea139426a892c848302a429282cf0c8208a443d8881034a224c46c88c712a2199c983810908a2113c17f82fd0d361e3c3cc83fb02fe0d9c120821a938341cc4759043050a41c2475c2271e9623ac4ccc129143d23ae21582271e9626644e08edd0076287c1138f4b20e2054c7d185250c82252480d803905aa07844758275001a31c645f876c9383089c7a589c1143f010c04649c1809241c421582271e9626640a98fa3006223ae05486411c6638dc021894920360b540f08275117222ec88388b710a6471449e894b08a2113c98391750cce1a6c1c383890f261e643eb88eb12ed26661138f4b0e1709f488e442b844e3d2c83881a120da48440b08edd25e60b3c114887b1102069421586c50c82199c3328733245510ae13e82970116010480d4229809243e2113c22720da41c41488bfb20e208a4215822720da129c83984830902129483786d720860534439910110e2269443a8a2705224c6c334854f09ca1c2c2fb8601203611e450f470b9dba00bc024870a885741c4113906d05222fec97a9071044e41b41488bfb20e21914439910110e2269443a8a2710da31c4838822720da08a414889c111aa001c006842b0cd21c2c272814d0a9d1c2e2fb86012036287c23c8edd0c62018a215d07110da089c8368c7110e644044e088d5000e004c43a88af04520a4432e870b08563b72385c05708f200fc36b904300ea08ec12c81f7203510ae838822910da089c8368c7110e644044e088d5219e017497f931307fa42cc71b8e33089e11443c787990e16457c3c9907503420ba4220842b133127064e090750f2605342da931898e331c4114532b85aa09d292fc8f1085108a6113906d20e208a42408483094e1294839906f05224cac821925f02e6063c7d1813b010e21b486790cb0212) (ReplayFast.packedGroup 6 0x504c34c8fa312a6056c441812302e60282a09c175094e028434c89511101503e4279401281d5046226802aa79b01249e6540f9f463b7404a8fe7281b00c4024929b10c6218444990cf2799502e3b29130a81305d4988540781c600c44cf5405909e02547f38e39093612c4257907320de05f407285ad28063b7497c9043059e06dc9ed80a0a80701249f052f98086252488482b125f150060ad8a1ea7ff471400a45f18086252211bc2370be207aa9fec5f721e5439632090e489ab432c26a53fb8e86184a9fcc4a311a94fde4478924a7eb14140db50cd8b4e43329f9c6870aae12629f8c499024a1e1c1c953ef8a5215929f6c86325620b629f5c17727d3149c084536b827e4dac94d53e78c8e09d29f2c2ab00394f8e9cf84989e97449c2ce484f9e9600d442753d98a4a05d408490b7a47206da427d3d91e96213c83680951fce051c0418873220247f443892450b6e13ac072854b036e147c0b990b6a7b3213c83680951fce3d2c7d1852502ea10b294ec04925394d0629281752682042285bcf4b012a3f9c836814702e242da9e5c023043d4f0691892baa77b1914148827921b6021a923c7df0bc542de09080a5203713ac923484f812a3f9c7a5813f109d25fe86380a0909f4f0485b8f4b270e00d480d884f277a491443882890111213e71c8e35278242dc9ec8a430c1600fc22d84ed273e181495f80951fce3d2c01a80e5270e406c9f0906f095e126403f93cb1f46059c44281e1015225fc42753e182fa16b49efd3c927bb06dc9edd1fd10fd4f6685b80951fce4f5e07293c2a7ab218486793c8a7a700f403953d180b60d7a9e4c4a527914f3e0798a44a79b05d48ff809ca797006403f845b1f4613949e3c0a901854f069e390b71e9602549e08fe6a78f42dc7a58095278e059a9e4c17d01394f1e03f8035012a3f9c09f912110e249149de80951fce448443889a5006a4f1c52180e500c23b729dec0951fce00240248edd007e4ef29e3c5f7012a3f9c838912110e249144d2813f006a03940308edd007e015c22d84e509de030c052802b0bda184c1088205236a0a4496f8c59184618d465653c581c64f0e0798a54a78304fc53953bf813a434404153bd88b6139492353bb814a049a85bd0b71e954ee632692bb80fe4aea85bc095216e3f9a9dbc56b024a4ed620688f8a767038c52253b18c1e4c8a85bc13f216d03e61b880f8a67b03ac98650b788f24cf404a8fe708f242dc76e53af90c64eb69589120a16f00bc94e90b6a1ab269494d45a58b4a15221b1c2c903c2435204ac363143e02529d5c03b01194ea61c38389043502de0f0827f03ea02dc42953a7856e010404553a58c9a4b9a9d1c2b101214e4e4458872a6e70a5404252638306258a444c741067509762528183014102569c993731e960d8c04a8e351c7200fc521938708b617dc80d84e5006e0974070825520860a54122926320da05345fd90f310e2003c444526380ae290c3058605007e116c276872b0f52240485a847308de01d42588d2e84ab498c12a425d9e9602549c9938720364dcc52185f704ba410c98bc295048a26ba12ec095270e406c9b9803f1e960d8c71a8e3900f201cc12e92d90862074c14493168c73185431c53a18bae15a29cfc651273b193c395539b8e960cfa9ccc0a9026645d29cbc219043a183419d53958dee1ed4342539388f24dca9c8c07f0a5e12629c7c2892657191c0f0932aa71b1a0c34387b50e094e2e11d8062a6cf12949b35389805208729c3c60f25494e161b9833aa7070a541219381a3b64acc8e4537f85060212963d2c723b54df600590f2a6f70a0c0445377849a1b2c9bb53798ce612629bbc0e7247a21a4463828305960bf29b9cf4b1dba00bc02493732036092c031886325623b7414491daa6eb14dc39553739dba012404a802f0c1e4da4839932320860934031886325624db29b4c049005e129c9b453718d024dbe3dd92bf093109be099826ea6db0a0c8ed52c9805e0534964536ba566020a991c64d05564c8a9b4c2d525fe039c4cf536783060272981c289225b476c861c86d08ff433c9814363812a38d471c847f06c600ec04791090562015c23c807300ea03bc076912d06a609824b2c8bd1119060601f818086c73d2c23f8363025202544b290c320854cee3da8680a18711e49988a43203617dc01b81e1048a430c044497b90ea21b445e90cf12f54cc623c860f1485259623f80951c6a38e44b292638dda12c43268057007e11e40c0845b00ea11bc07780ed228644b43f382db0d6d259623f80951c72095602b803f08f20604521845b00ea181412a862112c9278e12180e700c911fe76e80492662054c7d180a9012a0d8c09493632086498c80d824300920b240f089e308fe121c99d809ea6cb0dbc3a6833aa6c70ac488e53618d7a1a029afc86d01114d76022860f08c14d6e426884b0ef21fc29acc40f0f0a1fc29abc5e90c414d5686992fea607129c9815353891e1a0a998d3311e954d4686d8274a6630d8c998534f90e24d364d2923ea697135c27f53319dba00bc0948049258e0222996c64d26471bb4341529180764422114c4a704510d8e3858362a4c70104018860f08c2139412680e724c549e63a689d4a19b14842a5485b81de4332215c52126610d8e7a5809506c610ac326827d0c1e1a0c376885a92cb)))) (q (q (ReplayFast.packedGroup 6 0x3040ad80a91f9154969268461207e00b40218f712a47052ca90c29f011101ae3a2874300de01ac22f551f8aba1d143e1551d82ca022aa11d42309fd546e36e86d92099141627f85049a4b4c9c9264c5f9a4a318c3148c5eaa330aaca48550b8092519403154ff893a16a425c4ca5815200d4a7f810c99430cb46fd4c9f9b26060c6d84c9d86460c84a854c9b82c60faa64ccc99194a32741ce8ca09933326464f83a9193532661d183b51931545e068819e819f034c067802aaa2b128404f55138942267e024899f013d54465568635166d543e0248d68aa1b058c3dc856caa17058c21d87b907d12f7686590cf094a2f72a84d1c5121107f6122832d03f9541e3749490aa0b231c12286e305f9540e06c802aaa03186c23a54ffa38a21cc0444d1b8eba1d6c35d4d178e9a0cf268ac773292e1e7c5d3c92712e914265d385091752141c5d645098a16142468d4ba79a2a2e9c2898d16a9fb128405054fb86861dbaa7cc5a929ef127425f54f5894212eaa79c24d048a3b22a78cb89170a19745c154ef892653b6374868090bb21744b754eb91ba259a692c6350c563492a74c75d0eb61ac269dc04900c534d602c84709a630124a494d2d8dae443a690c0a90ead2ec605481350eaf0974287d0c922e914165d887570a1e14242828d348a1f34c42878d3a8eaf14443ab850b1a59347e96c807698bb31746908d1f0c66349a690c6310c6a348262ecc6118c618bc62e54e7895a1bbc26454e589d65362a71c641093e2352a70c6dd0979196e32d88d4a68701249a1886ca3871f7c8e154df853a1b1433354dd82e6076aa6dc03b00e553660a694b329af440c2a554d580ae11baa69c521093a2362a68c5b30971078e14282c905fe230c46088b7219e078c83954cf85fe230c46092b1219e0214000809aa81b04aca0654cd825a0a7404354b9a562433ca5c8082a99701cc03a822f21d9532601d82cca98f1f442bf54c582ca0ab404854c386f609928c9d193011153060ab87cca68f14949a354bf89d610aaa5ec391097952ee48184b8a973000404e54b78c8a09e2a5ad2b1296700d40a68082a79b038c09580a90186221486790cb279952c6039807501a231caa57c659057d52b63f787e9068a1c3c8c854ab8d4e52a611c8620a94f14d4091477d8ef61df424c54a587fe1f52a51c01700460882a50c2cb04ed527e0b08566a93b450489a845ea937212c424873b18dd50e601b8601287152663bb91c6a92f1dcc3ea54958ff60fdc2144d1d9a3a318c62f862518b93476a4a86330c5a3472a4acd250c4e3482a49c4a10976514c04f54918c9a1a123bcc7790fd9523e294948d89661262a45c03705460212a44c49f0d9212eaa43c6df09755216151860121e5520e0a392cd2899520620a87f0a8ff1e342b2547d891e27ac2c984150fd551ee3268680a76f4edc090547989261a0aa3bc15728eb14bc2b353498b924d229d6d3ad120951ce094854ca8e321e4988546fa4064562a36c02f28d7051c0415469a88e12e2a33c9a500f54d262599348a8cb4d0c4304103916e4ac4322829111b2021c0428103000a09e2a31c48b28c344042a4539d8d121a0c3bd939ca8bf461400e504388561484821545d8aca516e328864f09de5166276872aa5a300c4968545781ce030aa2ac4410635514625094510971514e441890ca8a3240c8679310a8970a2ca25544f82ea0272a26c5bb0971512e36a86450c021994a2188b19162251aa24c903096d511e435890ca88b0a244d7536b805e4daa9f2c60f27c9510e0f081f6a88349b42a8543f8c8a50f60d28664a87700bca1cc665218a0212a1bc3910109435601890d4a86b12eca19c9c3120950c617e80a1285f433c460542d8bda17a4015847308e212bc4f4542b8b9215a2a14c2c9219e441c76e9427801641caa12c4af2285508e2578470a8430dc407a541f804201daa0ec5350339506e32686b69f47116c237884f89da13fa04ac84f1332025244dc00b00c51db6322876d113622fc7d1541984760c52a0bc86b00c550562f4872a9f473e8c08454138a6614c492354118c8a0a144758664846b08d40f5540f8c8a2352a01c0eb28054fae32288d8a76b15f4279846ea2bf12c491950f9859e0282839c645050a09d2838c2c920df191413a506d824a4ed40904fe7807623327d1c00f04e93b7625390f89c6f1e4c2de85509c6738cc0614e358ad2159c3a2877b0e5538ce0048060922702a49f5491185aa43dc99548cd82b6023204ac8cd109e010c04a847908b6447c3a480571c6a12c4115846e919b213c021809508f2116c88f874900ae38d403e84f109ae136ca08847289ef249c3ce42cd85624422115c4d709e1025671a80951db902ae07d8656812b02547f3906d01c60124a02906f095e503c7d18535006238cc71b929b10c621a443384eb0b6e221c8fe89170186032c0db82230a2a147400780ab014e0d840b9817b09e613dc3b287630b3a1654488891320e223348af88db20e60cc4213823f059a185c115540f812a3f9c07180a90b6e4f62a02c17d0b4e4f7a97cc5390a6e491e302860b0e5541c604a9246a08744042454e39a19a4f2444189249c6b213c021807d012a3f9c71a8e39280a503c02b847925f2447c22d8471208613bc27686150bd24afc39584990caa19443c3863f20e641c436282cb094e) (q (ReplayFast.packedGroup 6 0x59e609f9402acef0124b078edcaceb190435f8664a90b0784a4256738de657f623e90d6a7bf05f49ef553f895657f24bcc1c52a7d1ae64bc87d48d671ae424786b2a60b016c982567181aa03d2b37c7ef13ce10241f5516380fe458ab36cf7903063faa3cfc7750f3d59ae09981371ec54ae603f807d230f4a6495c48f380fe01f48c3483f892e124441f82e0833f03740cf442985f2205c112436b86d61cbc1d18775085223cc3ce566980fe44ec1cb83450e1e1dbab33c731066120ce4198379231d59961458f26acc7058cb26566184b20872b2fc73b0ed158c603f9630acbb1dd48e3565b88261fba3ebc7fb0ee61f5ab2cc40b073123be19888ef0851595e0c19082acab102c35b5653804e00644ab911b043d5946164898eac9f12849a1d34305b14af688390cb04ee09cc24492bc92ff129c4bf932aa18343040fd55ab8a4a56ac8d78086ac9b1ee42b4564b8eee1f5a9f6c02f00924fb403155198dda5462b24c36f0e96083c19e5647804e0064307821cac8b0e4404343738e820dcab1ed63d0211590e027805111654d5643690cf10ea22f49aa56418dc612ea473c0fb22710dce1b9876e86730dcc3a08338877f04e41c28089077e239c439563f8fda1ac2b1ec481013958ee3a69170ac731ed41605637892e58d637b87b70d0958ce144865eac63102c89d562f8f821a12b16c00d013d26864d0802aa4cb0ddc0e59264a9ab12a4a6a562b8e7e3162495c23905c91f8e3f181930b311a761aa84fe8af71a74495857aa9432c44497cc6b223601e2441c883125d04362928385021a49eca50562987ae1122b13c12924ed58960a38086ac4700f4199825b0431588601d95ae86cf0bf41b382feac3f0594aff561d82b6022ab0dc5b309794dce01b9372ac331284024824d2b81585e3df872aac2314a42559610ac2b21c44d29240ac2731640ee56118b8e1662b04c229059e5822b07d46710f9549e2529526ac1b0b24b05c4e92c1350bc17e55ff808257fab03d231291d58162dd84bcac0701041599108ac0310740a48222abff0acc04550dd82864372adcc41f2b71528632394a0abfb173c26555fb918e57e616482fcabef0dc419b55f58b8257a2af9c0e5036d57c602b8074abdf0e14323931cabdb02a4af5c525021949b6936854cabd34eb42604179809e05e404e55e78e822752a32d46500c157962d98b0cabc7012401784bb120a240c48392b1219e269416c809d00c204a4af0c17301c2075aaefc049254d57760758b1118d62952aedc7d1162924c600b8930abb3008c2268470abaf170c59755d58fa2351aae9c69912a722fc4a955d1895211ecae7c05708e15736144938f21b62fea695c7d10eca34aa930c06524c20302ae5c7651621572648295c7a56256f2ae2c32d15dd570e25080490976511c03155c18976511c8e450d5a1aa241aadfc0372b7b0a24042530190c2433c98055bba21a021aadcc797077956de2d984eb0a96246c865810c890b12140088487021a0e1444c95b5917a09e2ad9c15f055a022a086c385027a043204dc1750372228444f8893219e028404d848100120422ad8c0b103160482ad7c15f011556b612981e5043156ae09d8108ab53440c04355a784b20c6aad2c60d0c0e1caaad1d4bd296553de2d194f6ab430b54a89559f887610dc382559d8f3619048c9559b86e203daaccc49f0d8612f2acbc6e3098156562e080eb28d1564e24f84ba866b087400e81e7066a1caa245c645051e0e1424588d7238a22f4086800f296d564615c8090ab1f1074180558d8a4a04c4084558b8292169c29090eaab1305140445587897a561649f8664ab0711dc22c53b58a4223ec86785a7279205f402393b4ab031e34331557f8b8e132aabec29d0109553e212954eaaf718143059579a57e1592abbc29d23a155d606e84feaae711dc22d557180e611bcab7c0d5177555b629a84f92ad702cc27155698b9a1bd4264556784c6308aab2c6872ac71d1427855618b02132aaa0c5c101d65504260555f8f6e1a22a6bd4d7010d55760179468a7a301649e8547582b651d2aadcbdd10d9556636f84c0a6d701249b54bdb865a0a4c5ed555782722f72aaac04308c1554ea2984bcaaa31af425e554f8b8606f2aa6c4b904fa50da484d1fd121212e2aa5c4350105552603d9547a88e12faaa2c04900f5550e09f81411ea12d3e1968b4eaa83511c91e553f86ee111aa9eca7d14f218cc533546980921284a348060a797005c9e5553b893e1b4425d5539809220a60178828aa6f29f42868a76aa67170425c552f8052087aa95c5b1097154969e5807080d71d1c3a1806b0e7654945508aed0c662ba2a92c7b10f761efc843832d25d640fa572c17526221204084406b8f7e1eec3d887470e8a1d0c387806b2a562b9401d8460a52f039452b4ae5a10e3c0c94b900d02c20234a978041207e0cb457280bb149d4a5e01890870282038ca9288632562221c94b552b8f7e1ec43dd8f712a663c0c01790870296020c43889a52a5554d61cf8ae2aa671d143a19531807e1182a97ca4514da02f453a552d894212e2a95c0e72a4954a64328870aa4f060c9885525847648f2035c7bb0f6201ac78180e104761efc84387450e8648f443192b12a494a5e84380831ee2549c196903f0be20104834808d02c2056c80684491f920e5c94b552794da) (ReplayFast.packedGroup 6 0x18e483a82331dce11f4521969927be595c7d6817d1fe2055c3bf8122a1bf420c86f969927be05f4b2b8ff129823eb29efd08304663b9c31c907508fa4f7ab4cc63920ea08cc773847d02e64f7e9ef84a924494f7e25f8f550c7241d41198ee708fa00d401f845b09ca3fc42d680e527be06dc88cc0091142221c061477f8baa1dfa86fc63920ea08cc773847d148612fc7aa8129027e04cc7f88fad0baa04943bfc4d10ad21dfc88c50878b8e133a826c03d21bd2a2e1679110938758141c896248c73270c48294f50c721b8c826463993862414a7a86391fe208cc7738e4b1c921b5412a9086938712fc7aa8a8b209a0a0c25f89c31ea92a2e31c8ff104663b9c545907d256212fc7aa8e4b1c9200fc01a808302663eb403f805704aa11e4b458075148613bc12c942d0c2552d625094d0951712fca5a8f548c731284a9984bf275a3d5225fca8b04663b9c25f847d20e912fe25096a1121a229448282331dce18e49d58129097e589e2e095f2897f12fc0ba8fac8c7347ec31c907d2d3212fc7d685252c4e287ab50c4b92a665a6631c85b320f95a3e2e09596aae312a42374a8b897e3eb41198ee72ae2484483e968f275654fc84196570b422a2c0e18b0cad1f12fc7d682331dce55c4908907d0a4a02542d984a1143e12e4094890523f649daab8c2331dce00ec7f89571012a170458685e32756157c22d55719fe212fc7d682331dce4eac0ba8a8b032e12ac26585c702d554ae8ac950912254f5615e911c897f287c0a9952b012a056c9ea84bf0bc62c32a95c2331dce287c0a9951b8076015c254847b2ae151c606a846ea84f12bc24c53f19206433c48288b70592509c27453d5846611e477353c7915622e294dc49d0b4612e28acc49d2a55422602493c8a04b10349f84b2580924f5494d49138256244a447c2b70d0d21ae8ac886b111e38ca4a4c12b278d18e68978ff0897f056c0a9907d0b763fc2119c6392112025425f90872a3608cc3838b0e8c7318e40219089012a12fc4a49086846718e48448095008612fc843823312932524812850b806651c2119d089012a12fc84386d50c72447402e904d0e0e09345588263041a446c59b8b3f0c4a2cf42328233164a44ac2858a5ca11311dcb50863900865a648268949204a4474b47908927e60c0c12596a385aa2a7ab50c6392d32413488e830b27e55a7e2898a5aad3b1cfc3b45699ad3a12b412696990c72010c03e84bf210e392c724911d143e09f409484772ae6447c26584e50e9217dc2cf923320fa5a84461969ead4347ec0d2854b09121992b4fc2852bf15a761269699097e421c844969d11820b2c14282fcad3b42248678228ad370b2ca2182fd11562312b4cc4bf0dae421a919c4ed0aa648cab4bc5f721c95a5624f86c3097518e67aa8639012a12fc8439693805e5a4636a968c90df21bc4825419858e5062b46c2912d070214a55d2b1120a53d231ccf5508ee12fc843802f2d1a409495280450bee116ca5590d72d1e1af4826824d2afa21d442c86392d0552ae23b968d204a011422d92a50c1252acb41c4a908da34d426b84ff2a7e5a0aa55c4a9099a4224a5582d515a15a3e37990d6ad1b12fc843948584965212b23c86700c957062fb8458a8e3092ca255467934a241ca684999a8ce21c225fd5c11eaa12fc83e9471012a16cc4cc935d204a092c9b1904d2b2e571ea23923e933312fc83e9471012a16cc272899922b221ac447803101ce38ca4ccd5c113323d52ae0c4bf20fa51c4ab3c0952aa316cca59814d09d651baa38c4a908ee133423b9387204a1be4826827f28e21be48268477270e4094121805d2acd51c623b938709524ce4aa893f388ee12a426653b5894a4ed225fd3f3095211dc25f93398df2133225fd4711c96392425f84ef273e4fcc2548477270e4ce4ae084c90aa6126403e82baab834fcc23b938728e2392c72484bf09de4e7c25493392aa319ec88f82baa6734094073805d2aa21be48268263049a308c5b9829501e64ce47aa55518992157434253f381ce00c404a93f30962568484453f3a8e212fc7258e4909de4e7caa8823b049a092c82690250c1e0aacb2393f2aaa302547258e4909de4e7cae084990a5a491c91f94472aa1570603e807f2b823d540998facaaa314a42ab90830d02551e24e85a92aa151c69ae90250066092ca3895551eaa48fcae38862a8e34d74812824b006612fc7258e490c161814923939f257e1ea42b585650252167ca3880952b824e9424c908909361b24024954700c5570603e93ed1ea951c625495730032126225fc72509da14ac9ae9025049612fc83a84a908ee55ccac180170032010c23893a509323d5469786750512308a25fc4ed26ba409402484a10a5613b4125803300c621844d290cf120e027c16384bf0d7a1b24844864d274a12c435a80250032138c232845a897f0124250852b09da570425f8f550b3e51c4aaa867f0ac95a2e01f847908b55a2612580332b855a0e255957f2d054d1623b84c8823b04749a25687a1d207d2b42c24304fe0124019967d00c55a0e7f8907d28da21c44d28ff12d0300bc99e544d89425132b3fc4a5013951c699c8ff100fa5034a388fad094e14bc9d29088a8e30124b3f9471254d59fe0b981751f5a056c04987ccacfb21848678863116e0d8a869c2c921a613a2b3dc4ab099d))) (q (ReplayFast.packedGroup 6 0x5192359c75b0d655f762908548afb7131c37e5725ae4a5a52becc4a129ea514c05057d78a423b82beac5cf09a15f4e3ca91a4aebb1b04bae57d1854e0252be7d2b326195eee21b97baaf9b0cb404a57cb8eb21d6c42540d181a20772b15d62b0ad9034606881d8af931d843c6884caf7b1becbde562bac562132be3c7cf10915f1632086c30ccd5f0e32086c30cc95f0616a897b92f60212bdfd375024d5ef62ec84d0af3f021443a886d117a433cbcf809eaf770a9c18d542d82a250b2bdcc2c306254d7e0b981d6a57b0e1409c92bd26bd1d561a380f68ea7174ca7346978ea61d5434b57b78a5e05742b453ef8b8e4fbabdac13301055b4e36196d2aa53090ca949372a7eb14049fa57b3825a06dabd8c38525795ebe194801caf5b055cb8b57ab829a1e4c8c957a9884a06f2b58c6db2d612ff63198bfcaf4f14bc093465b8cb615321c0c33307014436886957caf4b0e8c17f57a386da0d7abd0c43b03b556be02095aeaf3f002c837579d81ce04dc061579b858232aabccc5cb0a522562bcbc78d07d15e5613f9030a8931b0c24f9448af2724fc25b55af856656babc8c75f0eb6165abc7c29b0f3619aa2f3c2cb0c8e07842f3578d920a4a6aa39c79b28e55e2e3cd813d0a995e2615f83eeaf0f1d2c19d578585821f5abc1d27906761d1c2b656e1807a03bcb705781880a11127fdc41f1ff55dfe3cd972eaefb0e341af523b82ee48ec489577b90821122bbcc41d2e3f0394b8f47ef88121fbabbbc28f0ccd1ec63d89606aeeb1264bb9c787072d5dc630f8474adcf04bc1c296e6aedf05cc2bf489b913607d2bb6c1e12ed70cb40fa576983ce17d2914c64524515d9e14090f0aecb16cc26057638b463adaa15c52928555d861c183bcaebf1e6cbaec6410ccd452e0a4914aaeb71f943c55759808e4a9ababc3dd043d5d568839072aea71f7c2e4884aaea302c4015574f86420c9410f574d80065632ba5c16505795d2625d91d505f95d1e1ac834701e95d1647a8f70ae87096c129835eae8317dc871573f8c8a0a2c99a448b8a4a04f4245573d8b62460ab8dc2812e355c4e3239712ae771704792573980520862917c12f245d5cde14d910aae6b1e5433350e3850a438ab95c5252e555cce32294432e6322c4334572f837a24742a8572d801e0322b95c1310a955ca606880b10f995c9e19480caae4b538c48157238162049ab90c15b0a5e15aab8fc141037922460718913025602a4448571d834a230ab8dc41d025e0e1417f92bd11815c660ad97178a5e048ab8ace3509315c4e1658698ae23101c221570f828a06e2b86c133027e5c2e0a68f7ca713006c9c4538b86420c9411052b7808e4e2c498529981024a6495b4b35966a2cdc3148b38ae13149409d854cae0f10dc1f7570589261a127f4c14d02963fa2b81cfef02a24002b80cfc30b5e3f2ab7fc289051a408ab7ec5250a423a92b7dc49f093a4282b7cc5a30b723bfab7bc2af0f821a22a1bd43709755bd675e85b91d695bce3ae8474ade30abcb1753e783c24f9a866c14721995bbe34084930ac95bb624f86c9096d5bae29388d4a7f3148432393f8add3095cb6856e78a4e05dc08556e586420c8c1f656e3864e0c8c09256e184b601c29bac53926e95b7e2498686adbb2414a7b56db8eca1472b6cd4a32daf1d1c19d48bf917e2432b6ad4bd01055b4e042849f10ed5b46199801cad9f4eb4a4456cd891e1a1ab65c3e702aa0e62b64c7b70ef15b1e3e096c582c6240296ec4a325b957be2ed81d8877f0a341df559d827a57baa16c2a52b3907f601c81fc8e331c64a16534182624d029ecc13127b1282e1428a0aa1670a14859567d84fe59f2b37d18b2cdd484e250921292ff0b544bf410d85020432ad5c13b2b550dae406836aa4c7149c9314ca582663292a1cc2a32871445e3629116ac331b8cb0c5653a226594a3f1c5d10fc512160098484ab1300bcac453cd80624f32900c2a52401599e37d92c2a3db0a148f649618dde2582b2bc5f32cad25e62038978ab5b0d94b3347d7807a56b21fbc3f70fad592e1fd964aac6f0abcb1b5569895655a2a80c4b12a015b0e39f876eaa1b175ca86549987f65262992c18f26494c1e09b9306ad83010c22d4d1786e2345a4f4c75f13d15afe2478684ad7b191c13c56bb8fa22d265a38b0b101a2d22b5cc43706355ade29792e6ad6b015c23d904ca1fb12ac87e56b38a5e055c2b456b1884a0bfab57c40505c95ab648296ab8b8254b2b54c7c11c955a9e3628698ad4b14842be56a189525a6623d9338acc305cc09356578f0e195a349c6930afd289651286b0a96300f4b3053df895211ec91252d78bd234ba86fc88b10ce01ea841c5290b96159a83ec5b9097941d636a84ba9fe317dc7d6c47914853d562e984c89dcf14b49234e4b8a5e05742b54e4982aa0e340c6811e98e731cc03992d700e931ce02a805310b631cc03c477f831e14d40aa81208c730ae488444bf8c7241d43bf84ab04663b9c23e84bf2a7e132c2e3907d1c9205c4539477f8efe41f47249083297e12fc7aa877f20fa249490194b29c9312fc0a68f548eff18e483a82331dce00fc23e845b0efe12342a984ca8eff18e483a82331dce11f4521803f097e3d547258e4921be00849ef8129027e04cc7f88fad244a17543bf84d1095a15a40918679031a52c437f53dfa106) (q (ReplayFast.packedGroup 6 0x574c675341a5a212e2929cde306860d4419080f5126f039452748ed9bc64d0447685c1126d488639b879e926f367c6f189370252105c9299120926f29dc0a3812d1c32633c6e348ed9bc64d046cf96391c1a63549108e190b76051c53b88ed16620f8c56089372fea38b43db98d38522387abfac7230e2a1fcc3e186790dbe2cb249bcde3244238642dd93411b3e051c53b96391c1a63544768b3107c62b041908ae7064a2cac0f98dfb044200f4c6948ed86422b9c1918af507e2367c6f18e19028e29dc38a834311da636449b48ed8eea23b446e91c701fa05a2910cde32682367cb1c98d51c1a0c8c190853d0b822bd457397f50eea1cdcc6d9221126d636e38a834331b31fcc4069191165d5fd659887b90f8238b470f86d931ae2414bfa58d7834a4532c6ac5c1160158e66f1934106460c841cd98d515e22b8c58083a5075217142dd8abb161238b4b1c8e18b1ab378c2e0832306422bd41ce8ae6a6834d04706834d0686110c6f183230642635470c85bb15ea2b9c1ce8b00b1ab0d341a19341088638346f1814127660d44191815b31aa2bd457881ad032a2a1ac6ac34d06864d042218e0d1bc605049d9815b070a371a9d9c323064229bc536839d14e14d066f1834306a24d040b298cf2756371c6b680f102564eca9a0ce191bc6066c1928327143e010c0158159008e371c05484a12681634e6f1834306a235b407880e314b1634615c808ab19f14bcb7156e582ca1f0415c96e4b19b1ed40b858cba19657aac64d39d0f761a22c63c24b24795f5ebeb8edeb18b0034a715863b0c63cd2c61c89f036d63062fb84e508bd49fe865828f24fe5672c4ac149312962fe3c691a4a0df030c007906eb17b4d2c2b558bb8bde1882c5cc7130e4a135c3098458b16f06dcb5288fb113d62d64829074ac37289c485961aa207440c2a856d3805e5b4ac59d3631d715b76a6996dcb1634d8c76458af855a4472b93d35d2e4e4f92bc1c3712f055c9e2729726b1471bdcc5158ad8f6a62ae155860f0dee1a22a3fd2eb008a11842fb86090cc64afca3f58a98b76568abffc0352ffd629e3da96eeab0317dcac04ee78a563b9ac52c07b288e5a52c51c7b50d11628695f85c90aca212427687dd0e55627ea2d8680b13b54cc75c53bb870605cc9dd4b97972e0cfc305874d08b1626e2e286cd09815626ac492b3254d5af614383852d795f8e3c997e2b1330ab40ac8090b12f053cc4ac79b0aa1624e3a3833ea75b4e7cc0949cba75a564a20dc41b1395572601b95c929fd62464588664b11f1704c464965b0ee2594a5b588d8516561ac45c5f72885561e32286010daa561ac44d121256224148ac5887829a2fecc36d86d10e5621601f9198b10749ec92158818bd6195c387861287230e44a44587f893e1b24a1a587dac920fbaae9c6472ba64f9ac3dc63103e94e562479394b0f31c843e258598c026162c3bc039028261d619680c0ad7b0784b5e5873865a07eaa99d3ad2a6543060a5832d2182022249fc93f2f8561c61459442affb0a3cbfe586fa4f6041ac36d101297d33ee1c28cfab0d736546c9835eb0d300f4c0658678b8a12dac32c2871b4522b644588acb0c71f4479d58618dbe3dca73dc1331f4939e673c8e7b06bd5fb636f97ec94671c4c519585f8882175c0ee585d8512381a6f8cdef1be20d7ac07c2af301d5fde15786f72fed410636486df2081616e093812102aa0e4ac07c6f7301d5ede3e097b6b0b30a8c32086bf146d615e09f92deb0ab1ee4bdb56178f5a585ac29c15d2e516076148981cb0a319cc2b2584f86ee03d2691cde1028e380262fcc5f1a4e348c3168c60b09b052c0998e9e8217041c085800f3097122413c5849b0824e22c23c5bf2db56076146981cb08b16d4b6d58438dbe3c0ac20c25704a20d7aac6c18d071a5eb25e6c175179a5632c1fc08921b7436c995557180ae11ecab856b982c610dc15787c107de5bdcb2496b8b07b02cc092583b8f6a175cb775817851a605ac1cc13f02963ac2c1bc28d097d60ae1a3982ab06b2af41868afeb0670a3404a583182ea0282135c86304d62142c17c13b17b949fe1c2927eb05b43bc41981dcb0570d1417356f9adf23bcc2d78ef8b05317042df8ebca4ff1204241927eb04f0abc34487bd273943f62e390fcb04b0abcaaf5823892615aa9afc4a12a5a4d7c04e529da53a020aa0cc4a1283160863cb8550b03f1294a3252a38b8e4a8ac0ec2892041606e1449030b0330a247eb581785123b02c0ad4f50d7a50629afc59f26bd604e3e08686a83334eca0c92fea98f129c2938183298d604620486b6ad5b4ac4b56580f88720c6ac06c321064a0862af8c47b2be1602e09280b30e5560261259442a31f463c8c8873f0ad55e8e19097a2b00f269499e5805810a4ac4482886d219e12844689311035654b2c01c5c926416006153815d27121f32bffc2912da55ff61c294b7001e041abfdc43906255fe625089051206241c95890cf134a0b6498881a326195fde21c8316afeb1b648f557f3ac1e4bfa94ac7cf252a20044038b2eafe3195c24c535b82a204e47d74c6fa6b6526c637870f0fe15fbe29d8498add30a9cb7457ed8b5e12da8bbc3eb22ee0f92bf5c4a511a95d763c9975cafd344042a757e780ae11cabf2c6d529e95f8e32086c10cc55f862ea8568afbf052c04a54658092) (ReplayFast.packedGroup 6 0x3822610c8df00c2196c174834d0686110c1a78c211bfa27846b9825f2bd3090ca5cc2dd05922a7a610c061083a30844f08061083a237c174834f0686097c6b4824d1549308603088df05d20d3c1a1832104c2308455281f115c5308614086e3048a3154610867b18a5386e03190e92885196e6f2806105d20d341a184431776011c32d8de111be37bc25082e9069e0d3419082dd14160b24567839d159537561da83a319bd237e02182b7280d196e03089e11aca00cc37180610486570a04dc4890a9d018603088df0136196a5ddc07d008646625cec02f0daa50da479c2a330b9196e25088f30cb605d409696ab120a52e4481465b91e62eec32d8e1b1ac1196e5dd88f309425074094912110da21cc95890cf23fa44044828dd5052243545ce800d0cb605ccb13465b86460c9c6c081271afa147c2dd865b2c092e7619183271739435601798049bab3614024964f279205cc4d84bbb86a2015c01f84791775360619183272f4d2e5625082912c4a4ac4c5a49b186460c9c6ec8b951ce523ce4d889e111e5308e1549868937f13942fb955491e757a48678c2311e612844df8d7d0092375498849bf9362308c50f95e900fa1284391871506860c941a8832721aa056407887cb137e011cbac49bfa19e0c8c193809d279205cc093851f0a6a360471e8e730c8a1e6c07189bf11a943564798d6100924354a2655e99846240c250944d20ea39aa929c1e11ccf00e4c394c23936223cc94b89e124a635824f0c07d2fe926c647984a11b2663b403f941d025263ac44f962691e7128447989b11b5a277ec718903289926c61a6835101fa0654095817501fa2994c57816a91e70d341a880fd032a23cca62807d2fea05d425089b1070a35cc988887f23fa275e0959626936305d4c7748f3825623cc1a6835101fa06544b8c17514c923ce1a6835101fa06540ba834311e625c4af48d5a91e70d0c1a8832113ae17044f088f313be03d405e89b092e3015cc42409b91be01841a6835106460c846118e6701fa0654b5684a102ea63c4c7982af0f820fb41f38129082e10e46de85c5013606e4163889f12e263ae86798eab1e7368c1c298eeb1e305d407e8dad026205a453258ef86462a1ab56c12d069a0d4407e819531de09f4b568086b1df05d4250812d224221b486790cb01420274004810704da2a0ac71d0cf21962f32b71c2ab280d399e611806111be638cb7198ed22424ac44828e67289a3742733d12110e644040b98323064e507409381710a6a0abc28f813f094205f473385bb315263bc2a658ed82e60c8c1938d9302fa049c29a8db0adc75b8c6c98dad094201fcc75814331d963be3c686bd2e0963ae988809d1ab6011cc4256e3827e63aaa0ec34d06a20c8c193811f283a5b8ac74c7b707cd638e46f8c23069a0d44191832731c601fcc67852f0252049c0b9819d277263a2c75d12131d621cac74c4a131d236e416a80a131db21fcc75d1fd2c4d63a625091212c9e21b486780a1013a011cc4282d51b15639e16a864731cb0a344bd58e3869e0d341a183512dca61aac6fc2ab30d15b96b569120a80f0c94190860f0441386e01795949847237c61180609bb70e145284dd5a79205cca034c238942010c03e9199008e0ac404894c906460c9c6118dd51ac2056c6be944d1206433c5ced3c9013a2e746c04dd586a2010c03e9199008e0d341a1832301fa05d40ca809d219e240ca268d7d2dca35cc078838501ca2d92611c04300fa466402382b10122308c98894092792027c0b98e1b134a241ca26940702b6375429482d5274a376aa03c323064e37445ca8e669c37010c03e8e1a9847010c03e9199008e501a46fc0610942237c03e98df1bde0ac4a648d650092010c8cc97f31aca0d3c1a18323058e0b546f993b10c9a1bb42588de104ca1ad41258469189209b461158df8942637cc70ca27121641d2c6fd11d04fa0aa46f0864531b3180436a8664ab8b1e6cae248df80c2365c46f98d89bdb0a4493148df8e2a0d0c3b798df1bde237c48289032562433cc7048df89425224a7f94f52a5a521c6f98ded0d7a167c2d98df70c9a1f7c4258deb11be523ac70d8e104fa0a24c348de0b1c30214909803705aa37849d88df2b1bf00fc19283210daa5f9448292b1034a22dca458de104b261a410f98df04fa0a9c2fb8005010e379433583af296d63666cb8d65005e012403098d91bc226f612582891379636601798df0476570c36486d531b237cac6fc045064260349f2827d1bde1b54b415815805e128443688712562433c4d28905302961a612c9868b1bb04a40a681331bd6633c6e058db849648fac6cd3b11bdd6356196838515c15d66021802aabd303c4aa5c0e3148d386ebac919891db00d4aa54435886a0b62030cde311da386caf48de3033601846b697f580764c4e1928327262501864768e1b1bc60184af4d8891b3d0186071803103360c9419380430056011c0308863134a224c48389132536371c4668e18a52f056cc67525380625652476c8ed1c32378c38a83430e520d4427880f509d64a5a5cec173172b14d409348ed91da378c1a683430b92112c71680e524a623b46f1834306a203d42cf832306422e547068b9d07d205946cf86df2bd12e762cf85610f82387c36c95e9143e367a5cac323064210845ca8b9d174a0e9c2b08b50ac73))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad46b9846908ba17dc8604821864601fc6b0942f104235caa17c2af2c6e27f436f8d8ea7670d3c1a68d6d05ba0b249d982c927ce35a413f84a1008e13a4a828880a7cf0d3c1a194071b260aac13353b3931e4662963c32306420abcc74521388f2484a91bc6290c6a2aba909c1fd242548861449682a427266c9894e6f84fa501c2f24ddd848a35b26c9c3250642183c10f4b998fbe36f25cbc4f12aa926f61218a9e88ab10dc1f241fd807e11545cb81fd1b0a01240228e07005a26f2566c871134a43fa0fec045007e00b40fe82c705920b54138c2710bca35b46fd824b139109c61a7834304ca0054157843706261af43768d8b2d1238220fec1fd0942011401f802d069e0d341918b990bca0b74566808512f609c49aa8d69243235b25ccc03f0c9a1284016801506460c8437682af086e5bc4a4883e50f1a04a4041886d10e6433c88092ff1afa16cc98c41fd8942011401f802d002a0d3c1a18323064209940fe82af086e0f94094808310ea21b445e90cf25fe2e9c6b441fd869a0d3c173802d0bca2a7c4bd864703fa38925cbc4a108aa011401f8043002a36d46ad80492fe62e4e1a1834f058e0b541648db91b3e1bb4157843704ca0c4a22ac045007e010c0168015069e0d341a1835106460c841938d931bba36d46cd8da309420cb407380f728ca2e4c5cb817308aa2e6427583851b5a5304c354ddd9b26011401f8ddd2a1e37f40a592ca9bcb063c0934ddd8512364c024802d258d364e022803f008600b46ad8d691ae60a7c196808510ea22bc0f08d23a18207d43189682974f4e3c6c54a3f82aa047a4bbc32306421f040b183ec8fab43c416588b505f91dce191832131a9179614182891bf507f6022964e80c30afc54e401580c20b2400a41ab920a240c95890cf242506660ba98ec802b066400a806103560a140d8c2831b6906ae03086e3002a01841748199069e0d3416e8ab705822b640d588c7121606c43f984c10bca0e6c03082e9156e0c8c566832115960d0c2dd85b103fa2b3c1ec858515ba2b7c9108ba72c9507f62f288c1219e06b4a7e41b18356179446192b100c20ba41a7834d05ba0d0c2258acf036207f22f2c8c1219e230c95880152426365a0d8c01500c210940d880871b7906ae03082e9069e0d3416e8ad90356018417484b503321c1a0fec19900c2179421281fd1bdd17960cc80611cfa07f625093f1097906ae25a806105d2066400a834f069a0b741908acb156e0b041cd82bf03da2b6417f87010d160c8c56683f105fa263c3f9824d03fa06ac569882b107620d456f8adb15ba1dcc3ea95ad119e25da0fecd65007a4c4a0d5c7f30d1601841918acd05fe0fc41cd8ab706422b2c1a68351036216ec0d58a6b033a0f8c3ef8add15be1cdc68a419980c24ecca179651147e066443a88c705920bf456c8ab70cf61c7456a862715ad06ae17f81ad150906660cc85e5276607f403082e9010e4dcc6918129025a58e40d582b51b8928fe030942f2ca228fc3748d92947f06642f293b303fa0184174834d06860c8c190844b147e1f04b1c83e90252021c43690cf1bca377425082c9306137969d98199010e4ac4482965123d607f251fc1fd2ca2348c958890500c2379451f8e6e9bcb4ac448285c52b2d348e0cc85e52766348c030419980c21b8c0308015033207f46de84250b8a5fd4072923683330664a1780611b270b2456c41998bca00549d981fd00c21ba46dc849f059606646d69605120a22dc9f38de48333179400a80610dd236e4165942f03fa58e42e081990b922b4a0cccd93069a0d446d8819902ee2a12bfac01503fa04a4bfa98cf0256364abfac01503fa050c6d64d2385d2021c9b981291a460ad40d5542f869e0184174834d05b9486637191a885f750bc17d45e580c207f42f2841d05d248641a6834308865ab433e8b052ca31b8c03045e5802a018417492190576179401e82e9069e0d3498982dd2ca1179600a8da300c24ecc6b991db10da433c25085e4a43301849d982e9069e0d3416e9218a767005403093b305060a046d153b3802a01849d9827f1bcb37946cd53b3850601820fec01500c2365c1418061002a365c0fe93b30dc60054b418d969bcb01146f253b3805a00dc6f08de5856a501a0fecde500c24ecc20f8df7002a365c14c98dd010e4ac4482953b1be61ba43268875115e55446f587b50d0217dc30781fd1bc14ece00a8d971bca6374030829905d20d341a184432d5a2aec9d9867d160a1b94c668df6abd30adc9484c21848609fc54e41ab869a0d0c191832107ca0fb43db844a802b06acb0189e1035657a400a8c212eb237aa610c06105d206acaf4801506860d3c12f8c211afa5d660b28a1e984301841a8834301e23082af4c351068603c40308de11ad2038c174834f069a0b740d4c2c9149900561a1834f00c20ba412f834d002a57a46b24015943e0d441a180f100c20d3c174825f035644745dd804702b20f5c6108d6103c200e412280a9154a262c52481a9002a47149a34c21848603ac52441ab80c230840d58e430dba2eec02382c92925196e1648ace8357018432d841d18420ba41a6834308861c8c38a81ab0f965ab6191832115c72b8c57883a9161106ae030841d069a0d0c1a8832306424a5c0ca80f5143e2b8c5788a8914a60ea40d58b090ac22c02b27cd8b0486) (q (ReplayFast.packedGroup 6 0x3940958ae5036e167c254991095cb04ac05481a11142227c9588893219e2b9477091212a363d3ac88c0d71f4e486ca068ee0b173157cb6050bfa226213e3b28a5e81af035c23b807f0a5e12a424c884f08de005cab9855f217d213ec5c801700b2213cab958b993d201fc29784a9093211dcc8881270f0e62e4c8bc4ff06aa0e4ac5cce3d1c821e1cc8b8045095211c4c5c87870c9a0e4c1a998bab22364447f580d702b63d3c71e8e4108ee14bc25499191dc20394094817301ba13fc7d18045203e646c2cf81b711424ac4144964ab237135cac184a90992159433c98b8b23301fc29784a9093200fc02b99171f4611bc3c380b1204b037409340d79c8238f403f852f0952126423b80d70f0e645c00d90250f99645e23b845d2ae61d242f5945881af14bc09181250036008406b8fa2b22b11b469a934ab22711dc25490bf09316446297807f1c8238f42ea81570ace56c427684ff095211dc24c846d0bde38d2bbac1d52eea0762c87cac515921974561590d8eca349ababd75704391aae35584130fd5642e00d802100e961660a698589aab0a5414e90308fef2d243fb91311aaa642a3fbc7fd100a1fdc6884d55902e20046aa590b8ffa1fd46864d55901a3552653ccad194e14445bf590986a21ca427f5177868a10bc205917685f70b2417d84e8abe716b4af959078bd638d2a02c143280961b6a59814d30d9641629094e4b20743340a38e39124a0004901946ab20314842d494e4a35f3eb423c80570e325e9a137c03504de46bcbda58ff898263f648398fb934a5512c7cc13f22d24482c7bc15b27454e863da93a0b1eb632c48d58f3aaaa024433f856ab1e317ac309579f853a0b24bcf58ef82e2529ac76c53500fe509a435c4eb10d52f3644990cf179963aea2d8498b1d312bcc71c05708e24b5c03a58d588fa54fac67c01700b64d5c22e58cd88fa55fac39c6410d8a5cdaabfc4ab2afd61960798a46b0bb063ca605831aee647e2a83c6f327e54c862e89320a82b14c4299849309661f7c37495070d061ac43d79414b00b4fc425d5255a4aa523abfac7b72a0d5fce2e694e6af53167ca7357a79f5a4c6cb45577586ee03dab71c6eb27e55b4e37584ceacff127ca68565185724472b27c3970f125dd2b25c02f011159060ac95fe93cb279433445e784fe179ab1bc73f0455344e3b487710e220d1c3104d098c1e497240dcd09103634144028d469037200c40d8d129a13205c40a87fd1a113c367a681371e1957b694a8b32ab5b193c2fa475586b21d52a89d2471f592ebe3078baeaa0b1ed4a8354dd8276020aa5dc139053202222dec5bd2f51036626f80d9016950be024967ea7ff1cfc8c842f395622a941798a9ea76700dcb414c7185225b4a22ac1fd0cb20054391871506460c8421b8455054e058c3e183e682031284081887b0c8a0a4496d8087000a0004003809d01fe040463894b6a60f4c1c48292b103fa4d7e148842282074ac496d800702054c1ebf281fca5ff1b5401b82a32872120ca1b410991260422507c32d070a283a965c1e1070a00e4054848527fe4c1a702c2431c094b1ea9d86d1120a50dc45b9213800a43c2739c4a125fd379629a8323064e3792737c4b3242d3816024967d1a75380648595929bbb092c6ee4dd982be56426e2c157319d364e326948e947f54ec48288b7138b09fc995445586460c8421b82a707c909c61918321055a11520fec27103fa1c5439489c5147e361423c84f108b528fe1388a3f1c3e32861648ba6938b09c451f8e1f059227145d38d84938b09c451f81fd138a00525d3c03101ce544a4e2ce1f069e0d344f093131b6a01fc0d882dd1bb20b244fb81330582058c4e24a3f84e207f400a8a3f1bb22e9c8ee8db5015200d4099808310e226949228ca109ca030c07080e703023612650d68b2a8a36125d3c2711cd613ac1388e6b002a07f451f8dd9194236d4a598871248a00d409b80a9250e2e9a650d5b30be2390c3b98e06974f09c40c08d85009228fc6ec8e6b0a4a128400a94b329b221b42cf85b9219e39f404e844129b92e4e57a8ae707522cc251fca3f04e207f403f93131b0a0c94193802b008e00540948153259636d251fc27103fa01fc19283270056011c25080150646047cc678173031e39ac04e8e73219e168ca5d49bd82a64eaa410c323064e28fa138c1fd242620841388049049626f41449380937b12841388049104243fc43090cf013e218c454824b002a26f49b1803303da2e4c0f098652ed6368a4dec82103da09c4024834f0686097c5d389bd1cde2b3656691da937b0d3c1a682dd1b3e0b244de4ba7904209c40198049002a5a1487f824b10c6224c4548ba7012205840a9815f1c32371caf68e0c974f07840f6827d057207d44bbcca11c1920861388049094220844bb93e71bf613a486789032c8125de9b196e31b35208613884a1002a0c8c190882104fa39bca03828d1bfa10dc4bb83e5258e38040948e0b0b7223b2410d619005e0124250801506460c9c9c091db11a250dc11d886d2562038435e86c90dbe364c86789051c12382c6fd809f013a19342588441058e05cc9af86b702521f7c7028bdd25363714bd38e0084e34f9c6b484a1064a0c9c0f093b305d24d8c6ad80370512021443a886d117a433c9c78ba70c9a1bb4410802b008e027c25882c704e2) (ReplayFast.packedGroup 6 0x6b42114febaaa241e27d3c0491e9f0b54a8a4ee18a52527a3b6c2c9094a060c859876d10f600340514e418b9e59ea71ec4a5219e235400693c897cf244c2d8812b01c642da508c4b32385272e3b28be6835b0a4414190488357000400290d2817312f4272926e813302e483b81ad1e9e0264ab340b99dc2026404a84a1007e06ac84081ad1e9e390471e8057096211e4238846f1f465a2c30d914309ae0d2427792bf06761dbc8af89b9145e284428980b911d906ae04c80950d923b847d39047139606ac0d68f4f1c8238f497b8255203e0a8c83f49cb9fd6026404a81ad13963d3a0d5c099012a06b47a7849f035602643648094835712ec16a81aa9f4f06b47a78099012a1b447708fa726623eb480f85f7048a0a5401b969a9f4f3b840d68f4f0132025424f907f053a3e9c04c98e101293e9e7f897c29c7f1b4424f8e3b850650da0d6c099012a3e9c24f992b208e06b483f93f12d2906b604c80951f4e64ac82382cf0da2447413e849f1c7638fc15b901f0c8e25fc99588bd220e22dc440890b1182252c76e84bd05fe0d9c34d81ad100e0fd4b21925eb257447413e8fa70132025415482b1203e41fcbd4d32b220e24f430097c29f4f447404c80953256411cbd48ee11f4e3fac047907f0942484483b992f0b6653827d3d92d20ee64ac8238099012a1704acb890d114a64bc048812902b63e9c0ba9626b25f026404a84a13256411cbd482b727e241fa089c113093164b604c80953256411c77086e30942581448281a508f2026404a992b208e3b84bd486e314864e1c2fb90e320fd2f364828bcd120564ae2f897a9a102407cc95907f203e180404c80950daa1284bd4864531c21992c95cee12992411c1228099012a3b84a6490470dc600ec884827d09420b24b05804725eb5a2c23c84b125ea06024f1c03313c5535e12694d6b253079cc93c61b2b59648e37b87b52e0a4e82c0ac4bb288e4c32aa0c29d0dba5a0a957c02f286d3b867708099012a4abc840847fa91211fc48152afb02a09f488e8f4f2a824abc82393b10512407ac0ad541255e3b84c918f4f01320254017808510e226948238049302a0aac87f901eb2474abc82393632a83026404a907f0daa550483f57a984fa0a8c88e8f4eaa83026404a92af208e3b84aa0901f0be23d3c017968caa833b8404c850b01294abe04c80951dc24abcb0c8f4ea55f3b8412692af1fd6026404a8ee129af1b8caa052af943e04a404c80951dc244bc83b886b806216cc073886a91d7190447590e4a2074eac948925d0e9211f401f807500e608340e6992309e21f56392861281af1b2c3ea409981ae12fc8818f4f00860264554c47d24ba12a49f986ef31c5026604c8ee1049a5ea48818f4f05d211dc95740d781ae41dc3f98aa9324e41fc3e4879329ad649e55480992f52440c7a782e901ae41dc047901f048a648c23e82630b6a2aaac91c4d10cf6447abd4d1031e9e0264174929122523b841318c21203d2aa604c86e122063d3c17480d720ee5ea43c9907f011e407c1228aa92522098c55884c7154d2aa604c91031e9e035c83b97a90f2641fc047901f048a1b843f9876509d6648c88d969d1551648e59f867b098e447abd4c0990dc21fcc8818f4f3246023c80f82452f521d9488e867d324b2cfc88d8ab0b2471fcc06b87c92f531fcc06b907709d61d94590969d1689535e2da8b30a62f289416e52758d62289494f5103a2063b8401780810132035c83b9317210249d483f829d0dae55f443a8a2708ee5ea402292a508b617dc272866b266e535c25f8feb323f1764a7357a9813241fc36b8ee1049a0ba406b9077203e098c162860118564cdc37784bea4eb4c5c84084ad22063b8404c824d0dd6647480f97a926e61b8443884bf134a11dc26485d924ea3faac8ec477270d5ea698b90810dd6440c7708099049a0ba4131847718c15a5e21284bea62f02643658477262e41fc9c3991f203d4c5e04c91031dc200bc23b86cb053a1904abe943910ea407c51396972549440e04c931722064204365992320fe0a74a6f8641127a4694867921f80023b72881d92322063fac4af84bf262e020404c82e901ae41fc3e4829d15920b1423e921f0ee26472881d10320fe11f4bd4510381ae41dc0a39317013216dc23e803f1a12116c80f84e522064dcabd4c099053a4c5c06b9077028e589443a8873144e4404bd454df8c82537abd4ca43007e17dc22d866909ca026a98bc47d007e116c2728a430bee0264c928feb29ae41fc6849317203d535e06b9077028e026414e87930dae589425f8875144e1994872848921025ea4a6b592588fa035c83b992320fe1e4c25f85d90952132ac91c47d0132342486c901f21026486365991f859e46a2c88c48f0d01026604c9046af7b1be49f9534790ea22f49c740998132035c947c4a908ee4fcc26586fb0bbd43a637d93f2935b019487498088133035c83b99111e9e17c480f8a1f26c604a40a9907f1f4e1494bde84bf0f921e4c94786450a4a248c48d88bd21965cfc9a38099135a2352bdec4772f791c46392871109e164763b28b44b22312a401a80d720ee053427599111dc2039cc8dd7cf2965644606b907708f65ad499c97bd203e41fc25f82a30f2616d48818088a56b21e495a40d781ae3fac87cc4a908ee4892572c4a721f1035e06b8fa702ea))) (q (ReplayFast.packedGroup 6 0x4fcc5f380432ae634cc76d8fe517ce010c2728b73119a3e84448906523f311dcabf4b739a6603cc5f3911d044a03ec5b98477223e1d24889867b09e21c9426c84d70a121314bf84b739fca34cc07980e517ce447411284ad2d3a2dcc5d5c477223d2dce2298749255a2eb42788b7309b218b424c869f175534cea8d8be79fca415c8fc906b0e0a1b245f3905f0b76178c07284eb177a346469980f300de31ac2298c771a7e18cc59b4be7808623347d0905723f241ac36487051fca1704b5b96d320ca17845f38d192e7b11e476d56d3844a509e2949426ad6f415c02188cd1f42287c0b284bf23f241ac3648705306147e682b8a1f00863f9411296b7119a05947d084bf2a564194a478d932ee641a438386d523f15ade50f812920ae3f9482f85bb01ca21ac27585e31db62c645868a5908a65a740378b2b165e18cc555493f927e5662b4dd45b2aa9453eaa88f489c5f00c4c03891e9c570a2c99540a7a0be52cc439910123fa21c4922886d219e00d427281431c5e38ac80d80e50b6e002405380cb29ca15440db81bd090205ec1da8361013e109c47882d1116529060be95f29413171c25584c8904f136c26c81248f4751b443889a5248a38ca3d0d4eb238d1c263d087090f451aae41386aa93eb29048a749efad3628244f782ed13e9282617b82eb14115a6e4fe89ed05e227daa05c81b2815595e02b8479007e060403a914325ae5f9a8acd15928a64f228d7c03f235d591e23c803f2d163eb4a8984ef0e324c9c30955f1807e11e402b8076a94309341228ec097cf05dc5f341ad851a06b2554c03f15514f9e02293e6a80f00d4bda53a9895a5b4a930c07f2d6d224601888909a630684b9e43f18daa34c21b5c3f106d5445e25391169dc3172c77051378c0e64a2138c15f04e1421e09f98dca10b0114a035049828a6372810c4ab210d3fb637b98249fd7064cbcc4de7802a379a72cc1fd1cb10c7e18f93a89f535f2c89b4f5184fe5a6a2bdc4a30af53b8e01892609c6700c47194335ae9e0cd271ac4931c69390e3c0849893932164434442b815204dc3ab40dd81ba10ac7a88e43278521961268864885727247a880430856025422d84e51c860374771808d0252054ca9f8fa9013200c405480c3110a433ca934f518856305623b809493933fac82480dd1dc609347a88c15005e2722722c243135d390e06e80e71dc530567f581ac81bb3fac06e827d252206b47a840dd8856025492e803f01ba3d4403e92912be246ba4fcc0e527c10376215809501023fac8248e451c86528484284ad20423fb401f847d08b649743a480572ba211bc2f4861f09ae1cac91882c10592037429997f30fca126425f8449222627e206ec09909fe05f41aa80dd05ba3052a50c03f0856025423e845b24ba3fac34580572ba217a496b93572f4e46d493c9784a0433fac82494a1210a0b3c81054a18856025423e895f29414086215809531aa02642528feb2092020492e847d007e1b2c8108abd2be30834af85021a09240841628245156e582c02394caaa874a8c04c54a1897e49de3b294a0a16f039428e50798de6421a7f5cfeb1fda10ac04a84a908ee4fcca8386fb097e1d94aee8ee3007e638c92e4feb9fd63d442158095095211dc87c84cb2a7e41e42cf990501313fae50f911d225e054c83c8fa91fd6559c7714feb815217c4810803909d6039cbce80491116092cb2348f98b6649da215ce451c8623e47f690b71dc600fc02b842b2d16139427784ed0b8203947f58f512a8600d489098f910e205cc922894901863ea4052807f0a5e049c015915f2cae63b40be80989fd742dc7718feb29b7559c88e4feb885601f485b8ee32d1613b42778e451c8600fc02b8fad08f21c6495f915f210a412436884b505961c041708ccc885742dc77188f91fda41e47f58f512f9e559c82494db120a47ec0a1842aaacf01f401f82a9235d10ae23c96c109ca015c83c842b2acd5f3e7f5911d1ea1559e04c84af08de135c92f54db91f23fb42dd9596a16f23e47f685c101d642dc26084a1289a41e436486df210a12fca6d803128c9536e0b9817d11ea026285bc8f91fda241495890b722423d4285bc8f91fda03ac48389a5247a093482485f101d6241c4d2923d0496408280fc153143d23e680f8f51216e3b8c47c9079293f287c094886aa16f23e483c90b70132168ca4f901f1ea1527e23c8057013226f450f94db1f5206fc0e681831521521e95889052b2d42de85b8ee300ae12bc23c846f09f223e492fd68b1f5a470e3a484f0a16f23e483c90b3806216cc840c0e728d1407e7f588f9a03e026447c801b005a00fc021985d1dc63d447d4907781ce5f3cbda48f9a0ee407c04c85cb0a5212bc7228e4311f23b8c90884792d163eb47a8847109de13b42f484a1006a1cac83f859902e6063c0c98fa918e609bc82481ad09120b244bd507f88f23eb43f298e891f3407c04c85cb0a52039c01884af09424c34a328863134a05cc958890723ba3d44bda82d9290e3ea409484bf2f5a15a43f188f8a0ef407c04c85cb0a5212bc7228e430042005c00f804700ae617424c8ee31f52128401880e700f65194431817325621654bda846709f23d4422e8161320d407e2d4912f1ea2127425c8905120e4ac44d2901f2092411caa28ee2a08f00fc02b8479209a266c8d7501f85d2) (q (ReplayFast.packedGroup 6 0x41129e2c5cb278901ce23c805701324e6479e89091fb600fc03980ed30da4114521845b1f4612c4b2b426f8a4e09ba26ac52522ea168c26a539992123f6c01d921100ae497c23c968b24e73eb403a84d708de5f9c25892d6a1b305d45ee98c2925363a4b2b490992123cf449496e50129383e01797f8925343647ca9273125241140d08e0f1c1a11dcc8c93d6a1b349cc04c90d9122549ce4949273208943664848f3d025a03f44949045034222549228167006a039405490d9018605dc2729542a1b3225492289091e7a04b407e8929208a068401a80e50152059c06184e525460264865889f2be524264949045143e010c48484a9155311dcab9855f099524264949045143e056c7ca80950b8205d4250890913ad27ae36a80dc925327ac49480950a7a068455480990956436406e93991d9e03ac26585cd097e1f243c980f314c14e66494809515520264255805708de57440cd90d9099613342e6858109321a7c37f50d9895655a486c84cb097e412c9cc87651d9e24bc17082d5199d2aa660a8ecf0ade24a404a853d034212a42658aa90bbd30560be85a7211221fc8fe90dc93d724a460a4413892616744f586af082617343f5544d8caa126298fc5cd0dfd4a9e01b865e9253513448389a5254e24a423c931ea54f011c02b92a71d9d24a6494931fa1663b3a494c1a1007e060403a80e106f624a404c84af28e203d2494c1430b7614840be98f9036e3cf445096c123f64c7a349c17d0a4212842dd887b120a24a405086932c0938e60a18e38a9c31204a7254d58b6a1e4cb84548d849638c2a37d2d120e95126a2d98512aa944660be93e1223257ca9f1d8bf27dd4f16aa89044a73312fc2e78fdb0eca57729afc17d303d434686893c8a4e7171c0cd8529322549462978fa0a31f1da4889873b0d01456ea36814724a1453e25093f129c12b960be8ae4a27b2414958935ea207457c37e422d845a00aa864c5ed00551e063c087e8a0ff4c9c692872b0e9a0882835c379231d226e01988c3118a22a44d2889aa0d34194809824d1d894196122824b1da5415e1c296e703c249eca5b4fe582fa3f0276dc70f227935262f681ea99cf339c1ce8d0693cb47ec0d289e4990b00ccc0447258df63b6a38fc0dd070a3e022f9c1eb0e4a1c7c2f997ee8633526c18c462b8c56320a314c6291a9232043128c849a9318cc3168d488c5318d4314862f18fd3e86254849888d727a4235802a9db71734b3d4e318306542a716d8711162438a451d41327c504c609893d902ea000c0db88a32679277e25089de96db069433548918c9a52323d1d6b728d919ce09892728bdf538ca244225880e1112053c5ef08f2029c3d1905f0bde00fc22d84ef09da290c71682251c62015c38c92bf22be595a053c7a320be17bc01f845b09de13b42728a430ce63d2401a80a71c5a089471898d52c0e415c250889116da05cc0c78fa1015204cca03886d10e2433c922809d0186011c07084af08e24b5c8da4b6d814e1e8c82f85290b9612bc2cc48918bde38c41128e2d0f46417c01f845b09da015c83f96468f4717bc29e803f0f46415c23e925d08b61d2427884d729a91e8e8a786738bde029c3399057137a3e84054921120be149450f815f097e04a4adb46738bde029c908803f08fa116c02b91028bdf029c5b6905f0bde44bc7a445ef96da417c33984ed014e22443d185d51db638b41128e311fca41945b98fa1095214bc0ab95b1093238d427f85ef08d93f9644887a316da417c33984ef09da38b41128e31095614a450496070932516c37f4673814e22443d18b6d20be175476d82252d821164a3b8f491f422dcc83284ab0a524fbc24c86730e861df48ad4b73a7324324a934891a0ae3b6c5b988911e912db676d8b6d2166415a5b9cb731db52db676d80e70a7a1e8c05384a91fca3d2402196c1223e442404691cb01f61d2426584cd2a7e19ec0af81cd03863e843e3906520d212fc0c1879b16d93f9676d8d3381ce00c4c8d4b738062029c021912f143e472c82f815f1f4213ac25f80a92f3a632c44247a38f463b6c5b98f49143e029c094816110d6417a5b9c47720ae2246073889120ca16a4aae4891aaa2417c01880a71c5a089471885cb0a5212bc24c92ef20d2364ca2d906b0ace127c3648163306e50da053d6d3014d1e8e23b9056814f3f940728d33007e38b41128e31014e290c22d87490f466334a378b728f47029c27684e50f4612fc7f288911e9204fc01a8e2d044a38c482b91210b825b3c438887320d649148fe960701965c7c2f083b514ee158c59840a78f463f944488f49027e417c0b885b714ee029c2f14d33a78a3f923d1cfe511223d2409f87a320be34cc82b912110da432cb9e90650b62244c7d0815d0bc229dab9ed6d31fca5cf49e2d3c51db55cf669990572da622447a48fe50f46417c71682251c6200fc521845b0e9213b4b67960720d55b4eb9e88911e924dac7f256b790e22694b404d338f46417c8fc847720ca1e8c82f8e2d044a38c4699803f24ba2dcc22d874928df12b491984ca9a671e8c82f8fe511223d2409f8edb01c6448443690cb12263e845f3c15d279d2dce01f925d2cae116a3d1c4eb1fca22447a4813f0f46415c89085bb28dd1e8e29e8fe511223d2409f80a71db6038c3d140a791223d247f2803f08fa029c22d489197ce) (ReplayFast.packedGroup 6 0x13dc036872d01f20c541e983d5161a29cc589838b038a1e7c330854716711e7e39680f9027e3ffa1c5c3d307820e6c1c586610f3e048ca53848d213e04fc2658fff211a10dc21d85af0506417a3cfc0810a850e2e59c8af71526202c3978775071653ac3cf4543acd63eea27bc741062a0dc427b406d862a0dc4036874109ef2c848c841e589426052036c06d062a0f441e983d506e2079473d84f683cb01b40f28bb30e5a03e418a83d107aa25bc82d8abf03a2178c263990e80db566c0f28f0d0a861cb407c831507a20f4c036808b12de416c1488f4092df0dc44b745478a1a2c6a2a1c31507a60f542a041e586e2079407b44f789ee151c2a18cb88a8f151c2a28cae83cb0c54a10842f038a07445d983d107a60f041ea806f00da2b1c9c481e5023e18ac2b997a2958f0c541e894212c42074439680f907a60f5455f85411aaa2b1a5d9c31506e22c8621d80f4958f3d8c14b8f328a87150c6594abf95822b1c2868abe951f125c015499dacca3c6a4bacc4f04da30fa471c7f51a291cb6786872c91130a0c4fa472dab360c541e983d50ada345c1e8803d0e5a1e8612981e48e5b0c541e983d507820c843159421038a10bc42d843b2f5a15cebc8857281f30c841b8831507aa0f041e983d10e5a18ac07c80f52dbe07440e2842f10b610ec09187a10ae503e6396862b062a0f541e896df07a60f0407c81d1038a10bc21d81230f425e8c2b9c7590ebe15cc6eb8e7711c62222396c3710e5a25be18a843701e92426744824b1e59150648485408e5b566c18a83d507a21cb4326868692cf04dc0998f6691c7238c4b380ff14ee202c53f496795fa202c57a48e39522202c54c488994fa2bec07f8a968e5b0c541ea83d10d120dc41a9872d01ea5b34344921b2b3d1e86b6696df0b311cd60a694b32726032a396c1d11082112a18ac37117d20c54afb825301ed0ebe4d089a90a1a267218ad18506e2222439683af12ea2bec1b8831517d20d4c22181d112ea143457a43af8e5a0dc418a8be906a6110c0e892b9088a1fcc0e287a10a8e1cd41d787750f3e259c46e833b0e960e2c471850d182618cc60d48e3862a0dc45f483530886071454b438b87f20e2a3d0c371062a2fa41a9844303a22cc4547872da4f22c841b8831517d20d4c22181cb03a249e42b68b1925720dc418a8be906a611143f98443038a25d493c85450f42306467b83f901fe0ebc3ba91c711c625bc19d872d0f3d1e8695c854506e20c545f48353088a1fcc22181c503a20d6c4ba927906421cbc3d0863318220ebc0398245049a407476f92d9007a0cec79e87130e96321c5d94c11a4f20dc4bc38cf48f3f0ebc3cf47a19822312c1fc80ff075e1dd43d0879ea573579c18a8be906e20d4c22181cb03a249e453aca7514ed353641c844894eb4ae453a4be997d20c5493c8d4d089207440e58a7512ae54da95cc50d14f91fe640587f9181135361b883211a9a0d5c8cf80f4a54303741408f44a46f14bc2b251f383a25dea5f4c3711cf62fa28c1c5a92305321e09497832bee529c6438d4b0116080c0154be982523534203862b12ea49e41b8833b230a5e0c389890917d2047ca53801b011a42d42b9809902963d828d3c2c915a52fa609497832bee412c6a5490982522fa4484517f80e6054409e8f0a98171d947df4a8f8a1a2d122b9cc0b0ae62a6c2b88a8e96534a8404c4575897e02642d780948ae715cc2ba8b289a9b0dc46a697a2a08b0a3495e4c8786e2321a786c3711cf5301602d84b12ee12cd659a88090fea301273dc1d101e907960f2821c9a97352c786814d1cf53c366a58f0c9fb716fcaae4f3d80fe01f46a58fa502663d32767d1f30129302e5998b230af22a42603d7e708de12c42264b3d8eb21d6c4214b359806301c3fe8c0a862b0dcc18a49d5a572273218ac3712f0e0c52315c75b08125e8a18ac37101ee0dc419d870d062a0c34afb94b103ca5e8c21880f4862b2cf4afb8b35062a18ac10a951113a92cf64ea8b3506123b3c79e86350c5a2cf279ed23715613b3e202875d04725e8a4eac62b13aa1d2c59c4b35abee096407c95f7041e0c3c3158371064210c485d8b349a9b1c3419d4d4b829604d48bf4c8786761c4c05a462b8bee57dc93c924c8c5318a46438d4d0c56352a5f4c5470a8a2c625f0c403072525d61b8840306761c3c1c94541921229dc2a08a74921329fc5908543166113de5f18be90a822f82116c23104590fee3ba83fb292e25d414284f686ef00c4275979c80e724247ed80731d9e0ddc04c8f3d225e287c822812902a63e5401880a901ce13ac0618885219645d279ec0731d9e3cf48d3809506ee02649ccc02f0b5242028d3c9091fb6469c87c9044a34f3cf41bb986d013145263b28c62a0970104046437780e63b3c4848fdb0062412c04a80490942039c859807b28ca411443181730b964ac48978f3d280e0b647ca812930ba07540ec83772291412e25589091fb6173c23b84ca80e701cc4848fdb2096635404a504b88f24e6479e89091fb601cc9e2904b0d7a53d458689050b7e4ac425f91a712123f6c03993991e7a12d48258701264a501c7ca51a780e64e6479e89091fb62c342d990450a5216fc25f904b0d7a53d448292b1274204a48d3504b92123f6c03984792faa02544cd8b0f0d921b7c36a904b097e03746c985d12bca)))) (q (q (ReplayFast.packedGroup 6 0xfc621786eb0cb207f41f887a10dda023c6ff8afd00663814709442f8f421c541a78343085e396457e86f30dde099c8c88e7d1c3e0934561c765156510be3d083f1085e1bcc56180151aee17c45dd80471bfe00cc12586011c352b0e1a18715085e1bc48c887a107e21c9c391834f04e217c43e282650c262b0c3008aed1c1637f43ca8ab495870c8c1908ae915ee2b0c59d8b39061a0ea458f8b0295db0c8c19086330c022bec5768b45075237f20d9d0e3036613a2579c7290c26555489784f0885f10bc1a1834f0f42099c1f887270e2a2e5c5798d7717a600545908a8d0c262ab2590c7230e2a0c9419183210082086415991dd1ae6287c6be87cb02a61e6c8fb8d6095e71af41f887a1085e2e5c3838343069e099c1918321049a2a745508aa315e62c841598095073a0ea4552883715692c8639387150c262c846ff4af3849a1c9c38a801503422eb43098aad15e60af25d6c07d008226848cc85f7008e438c0189222972f1c8c38a83231c26005450f912f02be054c70c87cb1c1a371c553c79b23ed10be3d083f10dde0d0c1a782670e4e1c542178aa72c06184c6fd8ddd164318045564aa7814e1c8c38a834d06860c8c19084450f8a38343ca84f72d5910be1a1871523220d3c1338723069a0c845539603088a1f14217824d15662a845528ab5076a2c7e40684be954f2a3423b8aa6940f184c5d5442f9b1e10bc6b949b1802a1c9c38a861324222c5a3d0c9e107e111563098b168207040cc5a43f188aa1af43d083f113622c7c1a7834d05d20b745034b1f859207f425086452f3e001400082751453431ca8a4a0785920c8c8d48dff007a4c4c03f89f7140e37341c28095056a39647f88c109363369c0fe84a127e241d40fe43f188aa1e844d88da71ab607f416483f09363115435e8bf308aa1e8435e89b10592443c6bb49b18d7a11541a1834f05d2099cb0c8bd3182111563d086bd1362115470985418a82367a22ac9b10f422e5c72c86bd0de228a46de8da71ab6142c25086451b36115425d4a299cb24c1c7308d770c8a00bc8ed9439175a46924d8c7a1172e396435e81010de226c472c8da709422c7a4d8c7a11cb219141a187150de246443d08e590d7a4c1ca1c8b211bfd04067098d9f007e11e49898a4300fe17dc6e38645145204023d0c6bd0de61bac3d089b11b3e387c01a808510ea289c32286650bee49724d8c7a10dde1bac25686bd13622efc60c823b18360b2417e88c311824ac445b90cf1815306635e86eb0dde1e845df84ad13620c941908c19007a087c2fb8c11183736f46cb8199084a078a60cc6eb0f421c543938c18977f12b43938715177e3066309925c982700d48e8979e936336d473e82c92352381c4d88def177f00f438a872908fa116c91284f093630b2421294cf02e605d40be89b08f431bac37986bd0f422efc6da8bf397662bf25dfc343069e099c5df8bf31ab63046871893d128e433c8839203181706acabe4bf3849a2fa25f8d60b05fa120ca1e88c297d30b24871971d05f92efe5df8bd38bee18045918d68977f17dc3008b231b362ece164910e8f430d0c1a786f304ce1bac25a86bd1c3e367c3d091db10ea289c32294390cca37ec2fb8b22975b21d46ff8795144e011404a8665054e17dc9c54b978cb21bb40fe8e12964f19640fe8325064208ec1228dff007a45bc10c4b23808a5d3a590ce611cb21c8c38a8323064261a4153830d0f8a02543ca876519de34041ce8d10963f19146de85bf311a12dc6cd8455920a11540d297351b452c6e39392f72f4d2c669d5921b08fa62e258bc7150e522e5a57ec1fd1aee1bac6c24af38c023784577c15f143d2a3612682451ad129d633d911c93430104ba748a3975a131c5df47a19aee1bcc6b6462b81ce07922b9c4a1300915066b6850d89424aba280c15f057913de577839d15f910be20f96ac875f16fc05343158c16228a10bc58b253d03fe5978b310fea2cca036ced3029a3a22034d59b1e1a01b418a83d307820f541b89421038a10bc21d91532c92085c07f83af00d214021d7c56d042e5924229807481ff01b41b8942122a6085cb24874b062a0c8407f87a108a6015403a40ff862a01b427b8f0d284210ec1b89153040e085c1d79649085e07141e983c107aa150428080ff14e9140619080753216015496c811f0c5615ca07fc0690a022a3458f8b1915e603fc015850718162c6c58b45018a022cbc4d08af51522140c07f8b231636302a280c5010a1a2c9c01580d91637137ca5390b4875f5924012801f00ea114c1d74b1397e62f4c31a8bf0958f19b4c784abf852204cc09f8f809527608cb174a73808a116a4fac4050612112a4b7cf0b05123e1a405c2d51fb11e7e20487ec83a35c340e88f1102563c8a036c06d2b351cb67a487931e8901b618a83d100da345c3a6872d06e20c843cf80f50f4310bc42d871b8e3613c23cfc03d0f411cd6250946480db0dc403680f483a3050c8b5406d862a0f4c1ea81d10a8201b21c5c1371e1503e614289f480db0c5421b80f907161cb4036879f2b5e1cd23cfc2851e8101b618a806d07a22af207cc38b00da1cb407c831507a250840e88abd086e0f4c1ea880b2b5e15043cf480b8a823d8a3cfd79520b51cd6142828b2025198601a87348a8f0a44c0c438b9e1a13dc18a83d1157e0c541e983d50a82) (q (ReplayFast.packedGroup 6 0x9c437d86f90e461c5434a87c30d2a10bc13b827d136261a4192830704e20fc4b1c827704fa1be437d830303311c2e071929514c506661a8834301e210bc1a682710de609dc1488db91ab6365c071819503320b545b04695885e09dc13e832306421a54192830f07ce0a444d04325864a0c8402282188d2b10bc4d88276885f1c2c13b4309851609da138c2770e461c541a7834d06860d4421789110cb21bb437b81fd0e3a39743f591911cc237fc14482871b4e0254a6482711aee09946f380f10496038c5ba8b7b16f21a544008b6f06122dc2488c2770e1610bc72c8277122226c61488d9a922309dc1458e58860710dc181442f885e24424d0c28f1b4524464888e5904ee09f4c3485f10522356a488c91104ee09f435e8045301a08ec01895c29223396413b85f10522369a217c27704fa61a49f343f18e461c5437c86fb0f890c0e391871506460c841f383e502c61f0a13bc27706060fc456f42e786861c548c88c3719a618b46684277860626c413b89e11b4d09de4d88303134210bc35e82d504ee37fc9c788bd10ea0b9ca458e5885cf24444d889a105aa10bc1a683f1069e0b9c38a83430dee46447308765192924464d889a10d7a10bc18182d504ee37fc9c79107127a22f443a84a72ba6185401b871506860c3418589111cb21bdc33d919108f23472488c08106460c8432c92d3229a0b0c094979684ef191cc6f825930d2396457482a70bee0254332893d128e441c901827504ee00141c2942d011237347268dc520910c0e4d889a112220c0c6bb8da714e64c0c6ff4a73885e26844d883031222369c6bb802f14e60fc41a7834d05ce0b5455b4a73894e0aac72c86412f810c0e48889a1085e0fc43918715069a0d0c19183210df21bec3f5919115da01145798a730bee2bf457d8d8f162a0c0c18682a71ae61f143ca82d5198e33041ce8cc2962b268458a842e95fb0d0c38a9191069a1c8c1f887eb0e3a26842178dbd15fa2c56c068307061e0b546488c971002325257ec9a1094e36f41a6872307e21fac21786bd0e2a0c0c18582a70f8a368c16a879515fa336c3168c3c95f710bc5768a730bee268457986410d7a50ea579c42f06861c5437d9191069a1c8c1f887eb0df239f423b98351622200458a4aed869e10bc1a182650df21c5439386130df646441f8871d08ee3472488c42f0e4e1c542f8891108ee447c37c8612922310bc2f889b11bfe26842538bbb008e2442568c08f1bfd281e02482d5292526c64d889a103fa005421786bd260e281c2fb8aed2f85281e5038d9b14e70114591830b2715281e8978b1693634c1c0f681fd0cb20054393871515e61af44d896891ab526c60fe8659163610ba4d0c3f1134226c46c549a187e2268472e8a07260e36e2503c3f1134239740fe842f0be2142c70449b187e2268472e842f140e4c1c6dc81fd0cb226c2503d307184636e24d0c3f10e3a57441f8842f0df639fc1a1871523220d3439187eb06a20d3c37c8e790e3a1af439383250642362c4d097db098a281c68e86130be201146dc821908b600bc153830d2a3e391c32b864513a21e5424c91930aa605447364a0787e210bc37c86fb13425f6c391834f06860c8c190830f06160994539951f07ce326472349a187e2362c2178343069a0d441a786f91cf21af4192832113420c2c13285f10c8a36e402282210bee50ea4d0c3f1085e1bec73f834d06a20d3c1a186f91cf21af419283211342092c70485f11b7200bc0228219054e391c32297d293430fc421786fb1cfe0d0c38a9191069a1c8c3f586f913420c346128c2f0ffe30b24d0ce7f069a1c8c3f58351069e0d0c73c871518ae26843c687c50f8653146dc802f140e0a9c70486012e65281e61288191859268662b8c8d0ff620344098d469183169cb52442f885e0fc457d88c11c4a2b4458f8d6d164226848968d9e934317dc4d08a069643230458f8d6d00920fc47128ad11c3e190425386bd1606027ca1e887a940f1c9c38a8a06963f0fc456f842e95fb190434c8cd719aa252c3fa8b6c95bf1c74ae84ad191820fc41a7834d05ca10bc391871506861bd438e87eb014e46445818ade91830fc421788c105920d3c1a682e508fa2b42460cafb069e0d341f882e5118209345818a9e9183230458f834f069a0fc4172842f0e461c541a18d8b1b0a0b3c37a87eb2322363c56fcafd098e2b4c56d87ff15bd230657d83f10d7a23045908d8b17a6356c3208665127a251c86792031dba00040424b21849a01243d08bb31b7123061f88afb069e0d3417286bd1642268402085f7160660345dd82b3008e2c9c6c58d73094e50a4505893d11825e943354b27849a2fc2590c3f10d7a2a3459086011c12543c3d04b218cb21c543938613151a0b2461b4b1f87e21c72581c2c905aa389257ecccb1926333c33d862519912bee1f8842f0e3a0d0c1a795d104cd1e8616784a72c1510be3d08e1307e23974217823b0d7a0b3c253960b05fa000402488c31aee4ac44f080851b4d1e861f887a095ef0f8c0ee442f87e21e842174ae9807a5d3a217cae9085e2bdc1268d7695ef0fc42178ae9164e1c02576ca271c012ba61f88ae8885f0fc42178ae98f42384a217c3f1085e1e860fe86590e0110be1f8870107e239741f8871d0e2a0d3c1a6834305960b7c60f8c390cf630dc312876f1875) (ReplayFast.packedGroup 6 0x229ebde8f8127e61bcc7c18641114e3dd435e943891e71afca1c48a7af7a3e042f88f07114e3e0c25686f305221914b5a8e99005e11dc95284c90bee4b6ca1d887510da1b4c5138f850cd2174cbf98f7d1efe14843cd97eb1ef20a9c4fd48a7af7a3e0432085f11e0e1afcb5a8e9908ee4a942fb829128752086b858f068ee71af436f86850f6e3e123a0c5b92ab11cc6aa88f7c8e530a0c909937e8e3b092c7eb470ba28611d2373c0b130910fd625986e9242d0c7618e83f521c20cc234ac37923211a46204929e86631cdc1da8330845b00fc11691b48cff0f848b046798e824e1206fc0df2a0508c626b9422822b136c08a80b4841708c410545418f02462c3424501a74e183c9ae945b0ac6223a22ad11d2e96287a217c1652b210fc6220932087b314842d0854c86ef02a49ec430985aa00dc144897a85bf0a2cc43401582020054132c03f03321ca419183210612099416f8e5931be37fc989925f00fe125c6e696f1141e0252184c03f03620664b39847d099a116c24884ab2332011c18443518a4a5362184c723069a1fc40cc84d10e2a0d0c394876f09e217542e9855f0aba421c0cc8a7d166a37dc4fc8e7484cb4c1c0d8425fa48a03c60548376802b04040d8834306a20c8c1908309002a097c6f38d7707b204a413283f102e610bc726963901e202540718a51149e0e941ce964b22ce06d2217c1010f4606c21f8c04906460c9c6c081271c9a14d4a3690d11ca50996184801504be35dc6f3834f069a0d0c1a88dcd032a05d41f882651bfe092c54043f186462a1c0d893e71cb20a441c297d115050f6600a8de7069a0d44a0e8dcd032a04b44b843658e5213c2184c25f06110c961448acc86130c240d893071aee34cc7264309836237149838d771b9a00bc83b42e785aa2b620d8c1b105ce097c6d343039142227c8fd90cf22ae0272173c19905ce447415482ad27e639346ff8095252e1dcc6e642e78086442415482ad05621c8c29e87150f96066419093f3012a37fcae28e5883631c9c38a801503fa19640d8912f0be211520d8c2e70362356a173c1fd05bf196458d41b1809206c413bc86300f506c60d882771b5a00c4840804909420b7cb07809c85bf167c02481fd02e6327c25791f1314a16fc5cc8db884ef16cc1a1834d06a20d3c0d8986b0a4a01242508d5703fa066438a8323064251440bf84b91206433c04f86d50ede4fac1688a3d08a2113c50d8a130e620d9418f41b18092128400a8dc51bca36b46d881b123f609dc0b9809d219e240c94d4277802a37146d68de51b6214842d181fd06460c9c410811f28e6368a0d8c0151bca36c46e2978d1b59040612f8e1303fa19645cb825f1c2607f40d88dfb06860d3c0808267064a09f436a85408203097c70981fd13c2367c14886d5020109c6aad808484bf06649f941ef8da6029a0d8c1ef04be2b7c0f789e1036207b41388e1284bf07bc0cc825f2bfa384a12fc25f036207b4138d4af03f9097e0f781b103da0664afe8e13002a07f450f86590a0107be0f681b10e4e1c546ee81ef0c2619fc32c81fd1c2611dc38a87270c2619640fe834f0686097c0cc8323064209c462f871d0d1631046248c6118ca318c39b877507522024373879d124e2552138c71529f507be1a781ed0686097c0cc871503de18040fe8e1308ee1dbc62e41ef83de387c6ee8199069e07b41a1825f190235b40d8827d190a229c8838271057609dc340863f0c9a62ec99a8e250d2231fa13bc19919021c541a187b707b246440538c53102e320a138c321188606c40f682b912ed07be6ee8199069e07b41a1825f190235b401981b10cb21b5436986bf1c26029c71284ad057e61c490488af1bc621a45dd8047241d06c60f687270e2a0d3c1a182610362387c309860103de37741458c2683df06c470f860103da1c54393861303de4a446cf82a308f632a20f7c1b11c3e18040f687150e4e184c0cc8e130daa0a2c65d41b1868607b41a782610cb207f470981b103de066438a834308fa1dbc62f41ef8cb207f470981992bfa1c720d8c1ed223a367c2f281e106860d3c1308ddd27fa0664615834f0d06309c32698bb0c4630a20ccc27704fa06c40cc81ef210a17920d8c1ef033209dcc6981ef010209dc14e81b083df07bc13882e7033209dc13e834f06860a146cf82df1bf50b9e0cc827704fa0d3c1a18e071b6a0b7e192929104cd09c60f782710332367c0478dfa84e307bc13886eb0e3a57440f782710dd60b9c6dc82cb1b361bd46de83430e2a46441a687230fd6066413b827d069e0b7c191832104ce356c00e824d0cf225d461d87f518790b9e1a187150dea46441a686eb033209dc13e834f05be4a44133808f1c12382c54682cb0eca30ea138c65903fa2b446d341ef833209dc138865903fa0b9c0f7827f1c250b9e0cc827704fe0a1c70641ef84e20b9c6ec81ee85cf066413b827f1b3d07be1a182710dea0d34375819904ee09f41a782df0e3a07b413083230642112c1f3867916060c8417381ef03e630c2138c19904ee0c2413f8e1e833309dc13886f9085e0664181828b1b690c0e13b82710df206640f688f2833310bc13883430e2a1bec8c8834d0e461bcc3f586f904ee09f41a7835106460c840cc8e7d1c0e36d4c3483251b0a0c3c14680dd06060f9c1f28df10f861584078870a8333))) (q (ReplayFast.packedGroup 6 0x37446e9825498431b8c36a86df1f323eec7df84371fda0abc3db987d301d11eeb39925d007e11ea60dc14d183604cc1198ea31ba6374423e925d007e116c07d87110e921cac60fc4d72ae1306e09f813321f20b3260cd0cf0c8223540068edc92eb5b7c2b448d185924442119c8d1046604fc09982cd029643e44ba4c11a57e5c52605c75f0eba11b25f8cee72dbd25d60738035012a25d45f88f8b25da3ecc1578e051f2d2fc613e82a7056a3e5c7d982c91a5925d66e78dcd01ce2fc497689751f652fc602e8f8b26063ed49768fb30f8221947cb826318412efe3b285ab0a3523461198133029a00d40408faf177e3e640738bf10a860a744684bf19f320124126923f10c2433c76e96e31f792a0e14a8a82977f053411981331f5e02045df86f925de150a5dfc133029a08cc9f98fae846704cc0a680810466352c5df8bf117e60abc3648fbd0c9a58d436f8fbe97e7039c01a81e497e304cc0a682332c323e625e9c295286d2efe119814d0102150c36a8233029a00d40408badad1a150a5ccd5e1013921963769490846704fc09982cd029604a4119886516f62e5c7d58f9f04fa00d45cc82911f8d2e6607396c732465c04a344b9781ce00d4ad04b7b81ce54e2432c0e7006a0a0c042886510e108ce0738035046623425bcc61b2ed12dd695f92488467039c0998035029608ca4b7c96f0c1e604a119c27d094255740f2930d28ca16fc2d486bd10c605cc958823316ea23d496d8fc096eb0a447e442338c9a5414b17823290530a0c4144b71806a38fa5b7c349068a0672549c7c115252246a09889088f712a423d98e296db0db41ba821e967709f4a1b4b358912198a2d2c5210f261692453c2430066229a470c77d23cd22761a9834504cd1636144897e87f31634aba418987f2471c0c4889d11c12c9e203819c89471484251946296470e641f44b178a52598a045c2b101151cd65908ec1162e025439a949f20392c86a6494da962f1cd458b928f162e2c84079936301ba1cd47e780e5203a1c9425f87c90f262982590d51b162f1cd480e8b1709d62c8476093ab137a04a47c485250152152c48d90cb31aa45d404c4b178b422c5a590c735203a13ac0218a1f239604a47c4852501e2491448f854b297e2c5e2da8b168e6b2c840d094011f121cd404a940d2a363b0239ad12f1f9e2c8c7c48fe702b62334760801b005a038c39a4b23a25e3f3ca068ec1007644248978fcf281a3b04a649566964344bc7e747358f9a05cc39a4b1f8a6a048258dc07d235d2c5e25f872501312c5627295c091e719044794b03853a439449e8947219e480c76e80012af92bf6c90807295f7168cad14af38afe0b1c3e786b6925300fc4944aeda88e34ea574c29700e52676a2d933a8a8f151c4ce450f8a1e549a56fc0fb2aa90426a9381830a4e02a4084887a95a309f4141911d1e4d2b3627c8474950f12ac298849893f713e42ef42cd859a3ddc4fd82831e0e09fc7ba8285011e3e02541c6cb049a58224fdc9fb1ef60b347bb8a831e0e2a1c7c086d7159a27ec7bd847715063c1c5438f81059a3ddc74c8ad1254a3dd43008e4495a32a0c7838a871f020b347bb930f10ea289c36b9740959b49742fb8c10951b098c8c64a8793f63dec5438f83151a64747ba4a8d894e0b347bb82cf0d962a0c78389fb1ef6091401b96092c160bf474c800b1186497445492f2950f27ec7bd86eb13f64fcc7bd4a83808627ec7bd82cd1eee11dcab9911f2a363a641268a83150e29cc36b8f81270e5a147ba4a8780920b347bb824d13f63dec35e86ef0f423e0a541ce99059a3ddc1268f852d3a1d9463192ad195929ce65592ad18c1284e02d861f08e127ee4fd8f75059a3ddc3718a132d123a62509c4a1059a3ddc4fd8f75048a1b8c509960b05fa002c00088c311524bcc7d64a13859a0b247bb4a0fa4de12da4fdc2cd1eee27ec5098f810dc6283c53989fb08463c1a539c8752562289c48284bb0906286e93e8fac942727ec9988a0f9e0e0b347bb96191d3127ee4fd8e992bd23e041668f770ae71b8c2b949fb89420b347bb824d0dc6571c25d49f9849a571a4d8c74512ef136427848a7809234ec43c8edc8ee751844a142cd92ee3dd44538f7b059a3c1c97f8f81007212844fc948909763e0c36f864d1f0a26c42118875115e07843b982af1ef20cb4691477392ee3dd40f0864d114e3dec36f8f8513624cb43b985f71cce3de24fcc9771eea0b347838905256256fa166c9771eea229c7bd82cd1d321284a648f810c021b5425d911d120a09f4a1f49b1859a3a64a648f0712ee3dd413e829f2c6a3de24bbc9b112ee3e024d8c5f11e0e00d445396911ef5268606780f492ef0b349988e988e63052c47642cd8e623c1c2f882cc92e34b4425d48218c8a0a3c885450b80926292166c8a71ef63dd43988f0700860b342858f808ab3157c2ac856324951cc64538f7b005e1cc404292b1120a2084bf28f809043229c7bd802f0e620214958890529123e0c43889a52762636c7ba4731914e3dec0408dc31b8209f43988f832912241495882d9104225c47c08289051a3dd47bc89758c1e4d74a2d981292e3229c7bd873118e23e0a398c8a71ef61cc4148828d1f023de44aac64d0dda5bc2493c4ef2465229e25488a71e0e11dc26596c1223a287c156855f02d5244692e85e92f4d) (q (ReplayFast.packedGroup 6 0x1c4cc3c4c918a4a04dc47c4c8d82aa321e0c794a6990716e4c104c7f82ea58f2639c18b2e4531c6c7684fe98bf1274bf64c578dbe029a61fc1291a9614dc8364c1b987e050460d4c53958a2a741788ab6989f224422e4c4b889a4d5c10f4c4985b62842621c4a50a4247a24d7c6c5053a1e84167800122190e2e4d7838b1e8116161ba830f0b09310620b86bd05f20bca61fcfe91836053c7914c3d82863d02616c2911fed306e60d813f02863d3260dcfe91e3d014e03f80532ea12f361b081f106612eb6388931a95eb158c89c4a8f87e6109a1e8c36d07a2110a4f3c5290ad121de43b808692df0124250960c929f0de49ff4889a3665c4211cc6b104721ada349c60f0d051a3e01b95228d1b148425085bb0d26534c347868d0142220c2bf476d89422f3425e461d8dbe12f2309c6eb0c2509d614e82c92f3e1914002800104ea431c27445f58c8a50e22b3c353033903e607c8889129e3cda218c03f08b50fa6293876c87bf1d94aeb4341856a1a2218cc2b5275908ce296877d0ad503be2d492a6817f34fc6a0880d1a0501d61198133183601d4c2689af027e0b3401a8129017e1f04b638ea501de10dc15783ef1936648c432895713ce3aacb5d8ea881df3a8474e86e3006a02fcb638bad1d4902fe7508ea70daa02fc74e829d286e1274abb83411d4902fe7508ea70daa10dc05f84ef01de147c294852d0aae154c75294f91206241c47d88ff06323aacc2f962b18b21bc4423948103b10c662d4849d09ca1fcc3b298472d3a34140708d450ff65dbc0eb40ef9d4e3a8405f84ef09da1b546b18d6103d23aacb4e85bf0eca03bc75285cb1a7e28d488141e98bae5932077cea11d4e1b542d4849d1ac635843f987652d3a03bc74d82a7052228048818cbc81df0a8cac340bf9d4e1b5405f85670ad6172c3c68ea529f2635c48240bf9ac63584295852d1a4a4bfc74d407598360c6409980ef029602544d7813f059a04a403a8fb72a1a10ec3dc85d7017e4e8429681e907be211c39f83730ede0fa41a2839887bf4e8429696c72a1a10ec3dc85d729024d640eb83e919360ad468b41e98dd207a205fc43b0f72175c05f83df108e1f7c3f081dd2a2e07621efd50d0876175c1cac73f2c2507a62eb962b03b902fe21d87b90bae1c0442688492c560dcc0eb83e9082a45f203acc1b063204cc0778f97029602546e78dcd135e04fc166803502521fcc03a85290b965b1c7d9957d0db621d451387070eca00fc4808567185e1e343df84ed1476537cb038fb480eb306c18c81331f6216ac3f980ef1f2e052c04a89af0dc21d9401f8c2f00ea1f047d98707053a34fc65e855d07be34dc05f8ce880eb26bc3f983190266306c09480ef007e30bc3b28f970dc2373c6e6807503d230ecb4584b10ad226a449341e99f621fcc7da87050fde4b9203ac9af063204cc60d81290296025407787651f2e1b843f9803f185e11e402b8c3b00ea3eb43f9964907de0fa410689e713a244c48d793a50e0903be0a58c1b063202544d7813f02660b346e78dcd025203bc12a839481df00fc21b8dcf1b9a14a42e596c712022c5c2b381dd03b20344c168fb31f6e13b407781930eca1b4cb0b80b525b2216c63981e9151e114c01585f51476187437e4395807e11e402b92f7030246bc07684911f450c660c08129029604cc01a813f059a26bc4b782e9002a30b46208319072a31040a58133027e0b344d7896f02520ba400a8035063243bc21b84310eb6377c2df95ed0aba5a2a218c96f027e04cc16682e9002a30f4094814b026600d409f82cd135e25bc1748015185a310418c8395094204fc09982cd183625bc094814b135e0ba400a8c2d006a310418c8af5086243bc3c68c3f1f9216fc3b2865f162209f40379177062130fe148808510ea289c36a914c95eb10c412c82a72f760c4416d86fc872b037425f86d9094216fc43784bc8633175c3dc84410f4e07641ca8c3f0326104420a8099063216a435e8ad315ea09b4b414c418252052c099813f059a26bc4b782e9002a30b4480805725ee060461d968b1f5a03b4c5e84ef2cae54043094c3f9b9630f601f847918e530b661687c12d8e5ae421b82af10ca0fbc64d86f726b20dcc61b8ddf04a930de3b28b49168a1fec5834c2d9b96095250dd4bd26e525be616896f135e306c09f8133059a00d40a58129186e175c61d85690f72286c06e4c3bad1613b42778fad00ae11e401f848d092a14b460593130e321caa61cc6a5108d30de383803f185e30e450dc6dd053a55f461b88750906289c50d4c399f921b8c9714c378dba0a74a1b4c2fa2265a742304c2d92de04cc01a96911f3930a621d9320984f0a4432f496f826600d40a5896f1f2a1b8c611c2832d0525be0948133027e0b344d78035184625ba612c08525622414a7f4c23ad8e308c13e82b5010a21d495888af120a3eb42fb94ff1f1e0914a214c23ad8e0a0c04292b1120a308ca7f8dd698471f0432c81fd17e215a42b5859f28b658bc35e8c21894212f24b7c13f02660b344d796c70f8204a432c81fd006a02046e48f9b093a16a432f827d17e215aca2d896e975b127471d49af826605341198ea318363ebc23c8035175a3e646108fbb270e3e345218295048a17dc4d74c21aa823e625d6c14d046604cc7518129027e0b340408d4b18363ebc6108035175a) (ReplayFast.packedGroup 6 0x5bc425f4bd3806e1b8c5e951b597e215aa8d5c52f20da157400d8460a353176c59651998b7e3c128c8c52f03d14636196814b018945f603a96d481371e6c04d91a2a2ef1d34278516f834a47ec3cd9737029e026a8b5c6d930cd41f6372907ca2cf0e0ca5b43f58c9a0fd2737d2fb1cdd370e1268dc2a2af14842d1926d29ed440e8818072a29b00c49af514b8072577c8a3c24b2d0d44f6c468e9aa2630cb414381f493af48d44eb4e279d7e388e322828b31b103367118e27019a4062896d2551dc13e5637185c11f2944462d89111122543c617490f0a24717c48185111aa12565a42bc857091256d2886c47f20b9192632586490435442e448932ca207053c43550fb8daa1b248334cab8072053c149832d19560a4c19693148e971d2caaa489983c200e405483852bd60cb444c88af117a07d41788272866f0d1419b4e799cf212ea878caef27a938ee71d929a912b05ac0464853826a02a40f0838510a62254921410b82ea0e14097810aa1df43fc81950eb8dc62ac271fc13d1c7d32a62598ca8a10314cc24c4aff8892108457f5049ac8201ca59ac4eb210126fe59a89bf31292cd63cd8b3520910d761ae8357032a473a2e2c5c50b623db2870c893116e042a868c64d26752ba613e951d15d1431e17484549f2b10747ca84c088433e14053842100e543064a992dca10f014c1af50858f3616ecb02890523f606948a54e759cea5812840c905121a47ec44388a50aa203141da81bc9ccf003c733507782b2287a82fc79b1c0d23e60a188f8a0931e6c8f2501b81e6039452e4ff18c9623627f4c01b283d3f3e259877d1f053e8e30589769f2b2434452971e9f1f178c52c4f89865a13ac07280c49f0b1074b4b4e0b83c2382c4314f83896653a487d84989f033bdc3688ed2938f0cb44e34f7f8506128437194349ef31bb47bc499d88a6267229fc53f0cc53df636a829128693dee155935d0c1e13b4a2d86870f5237c27bcc2af0f5652427bbc5a90cbd3dd689e97e49e9b0a0c9634f498c8a5cfc90398d89e7b249c9254f0d8fbe17722c7c58f1b951ca695888b70e513c1ea3c906c9dcf0a1c9954e99a4a6189c0fa4e7fb0f6494a703c645050e381a73ec2c9090d39ee0ad80b3276d387eafd890a890f0e14293818304ba21ec44988b71c3e043a0fbc5f72b09004e0098487312207da73cc90523f6324273ac9051c9b06944104e47920a240c45b90cf21e2002c76e4e45920a240c45b90cf1dba002cbb34e43920652d271fc5b324de52d271dcbdd120538963cb85b924da54b270fc00f04e5386e094808c9c33586c4104e138f120e5a706c5210b461532245c4850915382e454976a9c1348b4be24e07ae62494a702c91f1c03491406246b38eba1aca6ffc2ad2a3937f609a810895a30a1c514492d850e494a42ac52b09da55aa428c52926911dd61428ad08bfb107c18044d38c1e1a221fed4472535091e0a890ea847b1e6c33391f52f25033602484a10066570c0f284bb292608f412389051206069445b90cf013a03341fe885503c20a2c32294b70cce19943ba87330bfa24b4227885109a64faa6fdc6c92d1128a616a8a2926551d063718741083e475a6fbc1570ad537c610e801d03ce1d34395436f8e9a0dba21ec59f0cb207f437b87b50c0a182c59e92bf0aca13b4923843d28b61a1413e96f10ad204a430785c10bee021c43a88af0b5202646f892531fa937c643a88af088221243ed839124a640e221ecb3d314210f43ee876f108537be922972c9bc71b7c8f54de1a65e290a6efc07f0a72457a6eec7492509375eab895d124ba10c496b91432be1374e292842c8197568c24094d8818b032c00180c49ba34b34c4d43a787520e9c53f47f186a6284c3f84dcba53e390c3f64dc7966e18cc59f4dc3848a3b2a6e0d25d175a10c261ccc39109936f6254847708de633c2364db9849a092c80a479d876a1e726dac43b10992ba61508ae89993051c664468d82fa1a326d8d81b1ec5368e1b683369b3f08bc35a4d9b8692496a6c7cea71dea277c75c4d8186960d5c2224d7d8b7e16d4813485d83fa37fa3cec737066221743ce4d7382b263426b6c34b2dad35a6b7f82871e71358614680728a7f14fc46c4d578eb21d6c4224d5586920d641334cf7807233da67ac13d19e934b6249947c928b0a944a24c7f825a31fa0f4c16303d10fc637883f0962f0abcb1a48df8b922c5a280c8df0a01301e02b8c069a470dfc8a3443188fa10c21fcc4dd07f1284e2588a12816f22ac05b4d1d8b4e62da67bc29f218133d6883927e99df00d4bd54ce98286406a66bc12b247533560c182cc99a7100c1b683c108890dbe1b7833c99a31014c0842e3882a0b8a667c34722450cc61b083308b0b16141ba89f50d751c561a187152321332e14493b2999305f49df4cc7912622dcbfe4cc3870a042a660d12723e1267e017899e997b1d3419f4cbb920e32ce4d295de995f00cca324cad8eba0d5c1ad875b23551db62dd876c9957003c0fa4c7f801e002c86590cf18fd32a6299944c84270a2cb9942038406084c01547d986921f6264fc2d529f9326601f85311486470c22d4c979e1e04dc7ab4327864e172c64b4327895e0c9c01280ed007e290c22d8c9709de136c2948499016a47342f581571821325e01f8a4308b61d2426d84f0992b01fc29793a49927)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9861328bd304c109be3b28f5e84c3271c1328c9504de098478f8ece938f2774132826f0cb24bd44e3885d13aa3cc24e3c26525ea364c4ee89c712aa066c12289890592466c4c749c7a5ea09bc04a82651b2632541308cf702ce271a78fc95527fd277613289dd17a701f461d93a493bb09841378de704ca32544ee92991d9d2776130826f1fa2379c1328c9518764a6467b8167274a271c04a426584ca27845e9426593ba015c01f84791e3e4a6400a826505926214a65898e9e3f5a2c02b84792612135c2588c0b14263eb4130918702da06048a190ed04ca261418a49dd896219344ee48c190e644048fe886d11f6051c0be84a5118243324eec07f00ae62144ee849884df09bc32c81fd17a701f401d8bd3096211e46058c4e97a7193403e92e72992015cb45847909b250ec98449dd9f5a11e460592f893ab32541308d93253204fc9d949cd80124efa4dcc29523bd09be4ea826f1b2611e44cd426f84c2275464a819704de26e432c81fd253126e64e680572d1611e461d84ed26124e9485a89dd034626e24e6cc95187627349d2426f84de3c7c4ea8c9504c219640fe929900ea364c64a89cd88f2059c4e6426f84c2275464a8f1f17a60b347ea8cd504dd2f4e78f89d5192a0984166807509422f4c01b808310da4ac45ee89051fbe54b48f18fad087a402278fc9d5192a0984166865903fa11e494c8c3b02ce3c7c9d281351399275632c81fd25322752580c4a11601145607285149a6300dc250963293ab275432c81fd04c212c4326803f08f263b4605918702da261462749d593aa09842ee8d3108f228ac7d15461b01e51768a0884493ab19640fe89d5253312c402b968b1f5a11e430293091426302c6ee8f79030243b687692f093ab4bd413089d50cb207f4258864d007e11e4c768c0b189e4a640b6898493ab19640fe84b10c9a36647d6847928ba27544484fa389621934b458fad1f46126297ac05725e9517695e8faca8b30504af954558b6e03941bb5451884229c2a14c347088523069fa88c084c3098490889e128511386270853b09ba3012a26c8c70bf950f68809318a8630b24a184c57a90e4dca4f7c6e318ad274e19483ee860b317c79d4261a87a11e402b84b12d1646b461d93091426302c64a84ed274a5134a1a96c71fd60aec18282dd2a260d0c0cc810104c227ba182c7a90c9a0aeca4886a50f160c1489d89d30d3951361328254984700d4611443fa1a21ba48f585d70f6a182c21f845aa87f0a247bb543d88f2015cb458fad2612182c115543b942650d68a195f104c250b61a484fea4df168c290926f29ed13567a18f0b01521352a14cfad2d1611e402b93090c0a12c460580fb1bb9508e37088d0a843091437188d0835753fc14189052562240c86788b703560212a0fc90b118e505613f95f8a7ff11e40c092f1142643b29fec16f1a962612963c64d29d2126444892c69c7704f471d4def815237ba9ebc2c9070a4f5a9f8c38323794f6648291fb24454f5e140813d2b725ec44724a0f8a42053c50753d58c9a12cca0a8498a78b5b2cb8352c78a624b1c23053c18b52053c29084eb297e283c49188af1cff0784143832d007239fa6f7d8f5192133de19f874d0c1654c2614c32d0d1e33dc6f788708b731e5c93685b88c3b1ba43db8c288b7316e430e5161856a5b42652c77d22c1215e1c2984b1949214e01c81e1070a0a1c42980a910ad0f661ec8ee8a76f14bc22e84590036158c83653b382ce26129c9c13d1e1d4e2e1408e7d1f154e1601980b699ab05f466a537f9f164d9c81453498bee4342997c2bb2a094c5eb298a2e8b3735542cd531588922a92989c19312b102de12184e92cfa02dc43e4f8399523e0a05bc0b700bd4c1e0af8094a5f70784bb58094a56761b482847c78c9a48ac34186870dd21f1a2f9d2b32c9508d611a8bb689c314ec2f984e100554bce39c935ca5cb4a5c1228e8693ab05b44ea42f99312269c17c89969957221c4548caaa5a74c5c35a52cd8a6e4af4aaa92c7aac61a0295ec07f25f212622fec6e10bf93feea50807297b302542108ffb1fb926c64d8955497af053c8454bd597ae2f543178bd8a5732ac4556862f15654a9e9538ab4a53f4a7c76882451d851f1e3be87c6a54f2a841d48aa2936326c4340529f849a092c8085297849a2422947c7112aa94a3636f90b0a50b483c18c527faffe3bda93ed7ff1db10d0630783409ac3108c1418d60a4bf1b8c769525b8f2a4a32929d645097149260a3814520f52c0601a948285eb2aac17a8b0090ef0a3443b43418f820d0283fc52f008a0a9c0ae98010f9a048c304802901660e3c83f52438a5201fc9e092552ad548ee259852910a217243dc875f249548ce3269232a46b0ad4c0952338f820ad430786868f331e642ff8662a3a30ad48e850d18dd24342916d2eb008a1184bb49458a3d71ba48f552238b465f7290bc5252f15484e0aa838f0245483e276935ca413006ca9750818ca24202903cc5f28a6549a898c09903c244c28f1c6df23c542de27590b68ec71d9c3b1821a9fe3148c7f851f187065c5a8f5c7b521a2175c305860508a655e28f4cc2f25c5479e376843d21a147963e086f708722c5c5498d5728b5210e3da85d72e0a2cf4a2e8684887f13b492387db1086212421f876ea3af526ca2a51d18dd2557a8e3c64d2a0a) (q (ReplayFast.packedGroup 6 0x54042887510da22bc45e90cb07b23bac95d8ea1021617dc448988b047e09240f081fb065e0254157898c865f07847508d751af200dc19792812bd6411413c80ad015e0b4c324421b8c96086a085c13b006e0214439910110da432c43a88e9117a35d46bc86ed05d219349968681055e1e3404a95eb208a0efc1c29709021602b4168832b077a16d463443d990e644044368ee907b260bc75043d99dd212c432686ed29d20ba400a92bd265a1a04157878d012a05441ec424185120902182c45309c509060258037010a21c44d28875115e092c87f800b21e607d42fb932d055e5f32026c61b26e9012e0258c950482013478482611d0e0c147968263252e1ad44c486e91b263cec9038f34860b09040268d9d009619640fe850d219e240c30f8f3502ee0c12286c26104820134743865903fa012c02486ed192a3c249b395151e6a10fe16385b8809b012c1208261009a10fc7bf8ebe887f32541308e9b1ad619640fe89551d8204e430f98171d8e556c043404d8482012c64a82610c9a1644131843f0d7a1ba4286827d0c7601346c9801913120934053922b0eca1da44d4463b893a12ec48190cf2c32549c7c3443f896219640fe864d29d21ad421f827d2a0a1a0c4f78605134e18ea21fc02f0cb207f4b4190d513de10fc7e646b5849a43aa2c8c4b10cb207f432686ed29d2164413e950510ca4cb43dd87a90c3e1814923863b257e13b4012801908b6138c2328a252c7d1646258864d0dda53a432c81fd005e476c95889050c3e5a0ca9686df23ce53fc81d42418b22090413086b51d121b8c97282630096325474189d913363a424ecc9891b25266e0c18ab115021ba44b98e970ee22b0a46dc41f0b5e476245dcd93057627b235ac24104c2164432c81fd009612844aa8e8b192a3a0c6af81e1050e0e1430f8e910306149c35a82c704e622ec45e91c51102043c00480a28d6b325474189551d1619640fe84b1070a1bb46af864d0d6a506c30d90b90c76276450c8a1525fa1b7c8f58e968c7712c432693a526e2182c95f461f92aa1bb4326863a8b23012c64a84b1048219640fe82610c3e572446d8d930a52266c4ef96c706ba164435e8cca8b231f046c980250a5219342c8962f08a6182c302856b06d20f2cbad49df851224ce15d898c91b7508476a461f806e012c120865903fa0984376895511b6605c612861e91b712c432694e90c77364c29485910b720094b18860b0c0a0da43d4975a8c3f2554c0b84a1286e197c36f91e71dfd090630f849d00963254120803304c2236c94b863b1c62365231dc49d192a00cc32c81fd02ee18ec4ef8c5e91b7187c025824111b510fe868860b0c0a10fc95f80192749236e258864d0dda53a424e8c95006619640fe824b02ee18ec5768c5e8c7738c478c41778ade3254868860b0c0a4afc9d28019087e065c8c4898702ee465a30fc2410096098430f8263252e26246c996851e85187e32c81fd0dda255412584a1009200cc69d886310c222a4867809f058e16e48984619a47e511c8f142418096090414484a1049600cca1b8619269227ba120c241093a00cca1f42418cb207f437682410b2217dc12582890c334df49c045b98b22364c01284b10c9a53a4a0d86b50fca186c30583688b23364c013802509621934a7486810f761ea4c9383698a521cac27c84ed09c509064aa8099034f1a3c30e88708097098402581a71d8a554474341a7809642cc79981a7048240bc1b486ed205e193481a85af19910da632684a1005e2c5c80e828d1eed069e02590b31e66069c120d6192025069e02590b31e6600bc32692bb1f1a03bc6be903507ea2c5c1639045203903be073955c809b586480a404b84c209042c8804b009a0a24779849d01dd013601b804d1da6497c14a9682809b19640fe8d7f0c9a1bb4250804d1df2463c36f87651476224459d8682809b193495d8ea307ea2c5c16390451dbd012e12095c90482164401b84b104c2193434584a10092092cb4490ff27da542c9c086bd0dbe21844d2812902e609f414f90cf120e39cca9682c70b3e069c35a861f00960fd44f79003097e10dc2dc404b8096428c58b80988097092c7328e6920b24dcc14a86e32432315ca94938310ea323c005804b009a21641b483f321e6236c2fd89330a26186431d45b983ae530c1894591aaa209021fec59108e9090613082411d1e0ff47b08049094200cc6d784b10cb207f4326824b21fe542c43089a50306433c4838f11013e317c03f82c71ece126495e86e929de14e429b8cf687fb012425090ff10c226948678907013e0b1c1fa91e31ecd09062dc8a17049600cc25080492b8634ec1fe86e313de21841208f42942f098425085b91d121b8c122826315621ba474b941f20f916e62dc824b00661284a338d3a93bf241c30ec9a531b516e61308bd31d221284258864d0dda53a432c81fd27723a0c2d989df1d0a187474b918f0dbe16e43b28e8b14760abc88545b98a4a04f42dc461da7723a0c37684b10c9a31243ef861d0ba20fc489d86b11d161ebc1c2861b142e3f3a579c4a1219e23ec57994fc99ef1ebc395861b0d692f4e13085a30ade1bb43268bd31d2e332636f8765231e176c69f4bd38942193458b93c11d1527760248cc88483433c12083f487fb0ff487f49d5852a621a4e3c4172f8d0996814938b2021) (ReplayFast.packedGroup 6 0x241445b849d04fa0b2427482ff001609cc1d083a322ad0ef676285a300fa4e9428f84b10c9a1bb415893a310ca04a43c68e0d12362f745798e9b02fa054c756436380964474025805b04c209f41588363202641a481786e3093a0124b0643af883a16c48ec436380960ac413e91030dc65d941268e1e865f16ecb7a432baca2012a02dc04b2ca2016a180c0e31ff90b4e3b280a68493193403e84b3093232a437682b129d209220f8d3d9253507ae024915881b70e14551405b809607ac02d804d04c2010c9dc807d274a147c258865903fa193465688910f8e09f406d90651dbe3a8c92f8ed303c20b241c29415116a09ca06dc07d00861f1c13e955509ca098c06d81f1048a1b8c55887410dd238fc75540db80e61b8c06d91d5296908d637482d28437029c09e8e2483e33b4c6f78e9c83d7098402681eb04c6016c0f8821b048a1b8c55886e92df2176c555421b9da63a7471d8ed483e302640398e9f1ff61284371818304fe50c20f5c04d009601f49d2865903fa098429b8177223a1ba413180b681b73feca0a40b583e23b4a031d1272caa0e4a02dc04b00fa4e94026821b00b614c4258865903fa09843268cad00862244627889504c655543e392c709e21c4439f8235180a07ac1258c050dd219f403e93a51c2614c401984b10c9a1964197832b05ba018c2cb86bb01b611a405a8bb680c71af413e81a109621a9423a804700c621a44d288c7120e13041d7830115462ad41b58ab2846b12c423384650b16036411a86ba865f1af4019859f15da1302195c1930fce165a182c44915462ad45528aab10260e8c25f4249a7aa0922169c4b10c9a53a403e93a50a6232a41fa87df0d6208e430d82dd0e5610143d788450e7a1a0202dc261009a012c02d86e90496086c03e93a504c60b4c02c85db065614ec27f870f01f60c12195c71309ba1364182c769177107d60fa8c5085a7012c10d804300b601f49d2830505a5016e130804b009a086c021864d00fa4e9425889b10c16098c195805b25a611a44bb96c0865712c416987830efa1ac411c86b7046e0b742358345080a4c243b78453108a176ca0580a704862ee2182ca7515bd0b4e25884e084931a0c8bc970484370984026821b04c61ba4025807d274a14dc29a911d016f19ecaaa91510bb613c43a680b68437012c32c81fd02ed07c60a7807282ef12c432694e900fa4b349d240b795ce2aac0f88b2a815f16ecbb1404da6c6012e130804b009a3cc4761802f015e325405b9011009205dc10d807526f6404210dcf8b10ea21b445e90cf26fe5b1c1418fd118fe434a0bbc261009601347618049016e3cc480880af192a3e2c017809529760a6443690cf26fe24cc6c940b7809a012c0578c951f163cc41308ec3005e196442e86ed12aa0254c1980490272022443690cf2f6210fc9bf40af809a012c8138f3104c234cc76140ad8fe6176a026c04b04c201340568e8d0066092c057895504c63cfc02489891316364c7ac84a5016d02be0258095050e012c13080ad1d1a092c019804d0096025464a8f0f1b5609847468da7015e098c79f88bb1eb2549c0bb8881289a3d7a057cc951e1e36ac7468da70c3e02ba056c04d0096098405689550f824a7c1318989274a086c14a8e1704e1086e4aa84b10c9a32b410d834d069e52e400a421b93124e94295852d1b261f0455a8037192a086c92390d100ea2a740448a6710da0f5c2aa8249154a204c555427184fa17945f8421b9d4201d492740ad806e013464a804b04c2025414f821b253e098c45d8989274a14b429582410272022443a886d118e02b42fe932f04932f7484b4241992a3a846e68dcf1f2e491c8688fb70bfa0cb444d421b809602540268c950962098432682e90dda0054a74861f04360a7c01b824b1d423bac11fc13904e1086e130804b009a325404a823f04363a8211fc095053e00dc09c808910ea22bc97d421b853e00dc0fdd76d115e21a469d40ad9da23e5c09c924e809b012c13080ad009a3a34b428f3e83eb31ec3fd8c7c809b0984056826300964a7c3268037009a07d40fd8ee91da23a8414a813b29ba2a74533887507c622bca2188d10bee4d820fdc03703f6413c14a81e105924d5404241fb83f60a548ed887510da22f4867804906c507ee7cb813b27d9013632684b104c202b4131804b253e262424c81fb1aee35ec76892bd009a1af446841fb84c202b4025929f051200dc0428871134a00dc69d404d955a193455892b90d02188c39d804d155d07d6056826104c6012c94f828905762a72085c39d07462a84c498ab4815b12c402582610c9a0ba4376801529d2042c7468033049602b413e932d0c0a182c0fa88912826009414380952fea3de4137918f0e5628bc27c830483eb012c32684b105d2005437694e9265a4af478782611d1a02be7ac8183094a542a056c04b02160984746824b00663d5c258864d0dda53a40fd92bb1e1e02bc0568d3a815f0ba400a86ed0c9a0abcbfa932d04de463c5008890815b218c45b88a91126218412580331b4a36a404a813d03c20e1464297b12bd607d413c86030bf60b4416980ad015e0cac10d41fb8096042c1308e8d1eb21294125803303f638c478741fb806612c432686ed29d20ba400a92bd265a0abc69d8e0b0129042e025826104820a2477480370962193437694e905d2))) (q (ReplayFast.packedGroup 6 0x193415c818f0ef208e2219c04b06fa12c432681dd03a651ec85e823886fb306c0b884e880c7018c0dfd3310045018e1be86e9009612c4326806322560dec44e834f04e5018e02586e906fa138c258864d00c610cc2708825062d018e011804b0dd20df427184b10c9a53a489b806302de07340df807f27ce13dc3d7846489ef1ba4a77884d109219e43f087db2412616a031c02300961ba41be84e3226e12c432684e10f5e13dc0ec82b927ce018ca8b93fd1f05143629d84d926b913de418832a89c7306c0b88a790b36138c53d437d80464cc4270837d02de01fc3d784b10c9a1ba4a748023226e4f9c9ba849886fb0df427086e9009612c432684f703ba075441282398472281435b44f786fa138437484b10c9a208c41c82390d6e074c0258a0486fb1ba402584b10046193460d817127ce29e453d84f7113a09cc1be862f14f913de37484e994f629e4271c63114cd138632694ec89bb0c146798ce307523432234c019004e0872031c64d29d21ebc3d2937500c6602a08bc07f0c9a080c08b92e688cf01fc0cc91370c9a1d3c232d37525cd10fe06c802a885f449cb2a913a817f02fc2178d45102e341a217c811101e20246824415812a01cc2ba86e51a8110461778a6687c744944c6919507c508960ea822503b910263198a7c87fb29bc53e8a7f06d629c21fcccb9196e203465143f5896213e429884750d4a16721f6d15107310f8e0538281097d0f66299975a842f12c4352821708e90efe25886a507f90ec617d83b085b729fc3fc8a76827b12fc09e82da877b1d7cb7943b1874e12fa1d7c4b119590e9e94a8b48874b0e9c1d29534874f2b841d88af087330e646738cfc87330e641da83a919e10e6666e83a319c10d8e5828b070ffa2c2a195d2b91b8e18d43188b3886471b8c587431784720b7435b426584ca0252182cdd519d60e7467f42fb95c613dc1d183b515c1099613280988483090404a42739aaa09cc13342db94da0e9c53742b9882a104435b4273a176367a09ec273027a3d9a139c15102723efa132c84d00e612fc37285af017d09863a2915484834d6c9c98f568433183c011404d896201320fdd375024107e6013821883af1f7c2e8884a833f206c8998d3f1002340a09ec13d1e31042e5ea810b0c6a2ff2085cc010c622ffa026c0230556013206dc14b029e3d9a05bcf070d11013637682db2836102418b404ba762008e025804d00fa4e94296864d24c2008c15c81650f82604c05b8399016e0d14201915307dd02de1f683eb06da454a011c02304c2012c02680b7253e098c326926100fa364c9d2809501b63a847758ed10306384c9408c0f059230cc5028411033e301206dc023012a012c02680b70c9a498403e8d9304ca0134326804b016e4984011809502160134326804b016e098403e93a524c2384c011809501b6008c025804d016e0a1c130929f04c601f49d2852b0a5a05845e88385048105de164805a821704d4b428f9681b7025494f8263060a2a8c3da810b254e368c55240b785d20054139404d80965944011826101b63ba4761804b012a010c026929f1da20a4c05b8ea11956230c44c9414816f008c130804d253e098c06d80b71d85036e1958023009a075c130929f04c6012c03e93a502ee3e2c04a8e1301b505de01181d7009601f49d2853520521294024804d2022196442e809504c24a7c14082c92c161af40bb41d78096008c130804d253e01f49d284b103f232a4298864d195a012c0198023012a075c1b1827d03f507e6025807d274a0bec130804d00464a7c19185f70066025469d88631152078419681f886472b7c9609554860b2f6498a42fb80460984026929f04c602de025911d04fa01f49d285350046025405b832106460d341a7801505922eec72982dd008e129417d8c33073a30c205bc04b223a01f49d285370a6a05dc37480b683af5a1400a405b8092129469d8879013d008e025805b085e1934130804b00b601f4930865903fa09cc0eb8d9300463b1c74d8ebf1d820ac61408e7c8047012c03e864d00b64984130865903fa09cc0eb82631b260ac41268022856301cc80a8dfd1f0d075e025805b085e012c02d826103ae19640fe827304c601f46c9864d24c219640fe827305621b8c12293a51c260c141498ab10dd20ef41d788db225e3af21decea51dfe0e14897841f0892311a182c0991d3e44bc8888eb085633b5474e912f2a563aba0ebc04b00b610bc130804b0cb207f402d827304c6092c011c04b00fa4e94326805b24c219640fe82731c2612c4656852b0a5a364c021924708c243442778559124e155c95f83050d02186cad680232a0242d41fc84ff0d52075c1a497810d7509ce03e93a50962364c32686ed05622194a74950526de186c93a424989d649ba02dc32b00b508d63de868684371e241c9405b809609cc32c81fd0492016c130821b1d8a3b0475f93b91d3608d49eb8ecc8437016c025807d274a09cc298865903fa092465484b104c2086c701901320d21b8c250804906c609f4b06421b80b6012c139865903fa092410d807d274a19640fe82490a6232a4258864d195a0d8a10dc07d274a4ee428f865903fa09f411a89ef043609344b7421b80e6086c7c3436380fa010c92387c684e709841b1805b1d8a3b1c760804b077a3afc371911d29ee240c867890b118e) (q (ReplayFast.packedGroup 6 0x334418b42f78096008c97582190c9a012c3408023264648d486880db224a00741769137257e45c48bd93a481b7008c10c801d00963254326923505da4c8c86881a101b60d3444e82f90f76451417b42f981b60d14025821921a21dc40119323113a0d3400e864d246a0684975810b8046012c64a82ed226e4afc17b93a5217258c44e8898f1312265c17780a681b7008c10c801d056e012c99190d10c9a48d40d08c950cb20be41908343069e06640fe8da70e2a099c340807501b6156c08542f98046086400e804b0c9a48d417690d1034244dc17c82092236036c199d2eb257d036e64a913b0cb24e944d48993132e26441b5839d135612fc33e877901b50be60118219003a012c64a864d246a44ec176932321a2068497582f78046012c89b8659257e1da49d289a9132626244cb842906d6269c33e89aa803b008c025864d246a0bb499190d1226e12c43418687003a06649b78019004e087444e877907c50bb61ab82ec83f344dc1a1836d257e4e9400c81f8838310bc95f93a503820be403942ed896219341ad94e91a361bb416e404b80464cc4025422f856a19341b18684823312c402b83bd1426216c03b40ed81da01a43eb885a80b334fc08c8d408097008c02c82b5226e1934117804b05ee08648e8801d0d061a1c0cc87bd0f560dc4176833286e30df427c8531180a4b9c13384688667193401182b50d0e1eac3de868303324ee489b834b06661caca51853107ea4b9c1b88589232903fe07f839f1022205c5a2439f960e202458442f7809608bc0118059056a44dc32682190d061a1c0cc87bd0f560bdc1bec3af0e550bde25884f90a6216549738593003e0efa176c37522c100764ab911b003908d656082ed15a508be02582350046016415a97f5096219349f382190d0e1eac1ea879f003a0dd411742358046016415a97f50bb6012c11a802300b20ad432682f704321a1c3d5850d06e3193401182b50d0e5fd49738019004e01f411082f507c2261211ac02300b20ad489b864d00fe4e941d785370a724f9c9ba95a504690bde025802300b20ad4bfa864d04321a1c3de87ab05ee0dc428693a486e300640138a39043a22743bc4363ad920c5a17bc9570ed6007217ac96700ea3c62117c89d1aaa099c85d822f0d75082e1058c5285d70dcc422420b84162ac41758ad885732cfc5a187f5168109ce6a18d410ff6340a10bc43707ce103c3c2821684cb20544018b4684732cb459786351555085e21b93c484170bdc1768a9e80b3008c047805884070d143b741d58962015c1de803d00ee4c2410080df2e85074e1f68264839321347868844835f26340d7898905d6263a0e2cb0515f20e8c5a041c1932626441d489aa80b3008c3078058837f006cb9c411f823e06fc1db83ab15e106fe55c83a11575047e5378a69073e29c208ec89d06ea09ca08dc09500e612fc2ba86e5082a34fc08cc7f51a85018e0938c73031a5d0a02cc1bf0046018c02c843309621df497940db86c6036c40b8805168d045e945809481b72cfc4008b4280b310cc32680db02de016408c92e680b3036c0b7804b00c6016488d889d224a10cc01184b10c9a1a1c326820925760bec6e58c37097d036e025806300b2446c89284330046196406d8c37224e045c6a5945107f9036e25f80db023629c453f8209076a29b208bd11b113a44942588023022e048ca5396df1b96082461b82fb097d046e25f80db14e229fc1dc8a68822f008c3268687113a44942588209274a0bec08d858f097e082c4ed8c368227025403984bf0dca03fe5a08b3f101a2c1202cc04b0866018c25880230472102402c8c6b08ca03fc93281c523e64a241aa840300d2074c904811e81ff018c02c8c6b01fe05bc03f8239274a046432692bb0096008c1d780590962018c20481cd022649e49ae411389624f2c1d884670d4a1c2a07fc059004612c402580630472102407f96df003a4e2433c953d1a96048409281c7031e449c1d380db05e903fe02c80230962012c03182390812068432c80ff1a9631ac4c283fd1c264e9207fc239004612c402580630812193495d95ef047201fc9d2864d0096008c1d780590962018c20493e7031a047408d858f01fe0dc49e8820281ff008c258804b00c608e42048059038e31ac15c40598472008c08980590cfa517a02cc113004612c40258063047210240e4816f038203fc02c86950e7e4d7207fd6df003a4e24669812680b3012c0118063022607240b7807f0fa619349d292bb023214dc34880ff022e58ec02c850481ff018c07f41c98226008c258804b00c608e420481c903aa085c4be81d2842f0df429a85da8393008c258804b00c608e42048407039211141b68379003a4f2c8bd93a5023a085c15cc1d3031e03fe07f9151172503fe25f857501fd074e6a5953c8227008c258804b00c608e420481d30226076c0b7864d0571044e258816f00fe193408942f580e612fc2ba82f507f110ce03f93fc83a7008c258804b00c608e420481dd03a610cc6a5818f0bb510ce0318985274a160c2ed44098892306c0b88a7114ce29e44c284210866119453f83b514da19e420444658cfa329400e443380e6093475842398472018c635832a847308e4031897d06550df6090812319a6482211cc04b00c60df4258864d086605bca3d823903b60ae695d85da8473) (ReplayFast.packedGroup 6 0x1b7c3f982f50236176c1798cb485eb1a243078ac505e70d6cb7f8f5283970a3432f405983961b7c3f9801d055e15042d782f30bc201620e5c01d03960bce36f87f30b5e46a2177c13f02863d9216dc0751eca04dc78b4273851a330a02cc2af0f825c143f9856500b2253c1394265828a49c212dc7810fd21e0c24c42538592331211cc7f30bc208d62d78b2c84571fcc8d44219a86612f20cfc647033e2712105c2cf05c22b62103c64705aa430477341ff806e26e20fccf41071613520f8c04915a1076e146943683a70a7c86d868e83971fcc3e096f102c60abc21b97070f02255c3fb419f92a61a6a08ec883298d018e4f78062809b023c026411ba6ba1a4c3bd8738809b4cc402640719036067c0388819100e354a038c19f1036343c3ff8d0a809b013408d87c10f5201c400e82e123160114307935d06e213b42b1855d04ca029c08e8677039646146678d81224a312c91641cb80de07743aa912a823b0474c64413d82aa60f208ec11d0415046e026811b056a28ccab1935c823701c400e82e1009a462c1b885db04ca029c8a88235165903b60aa812280e3013403887c10556183c9ae84ed26a6632406dc34b2db20ef2038c2ab003a01348c5860f26ba0dc4349877b0c9e1ce421b95a700e2036c7af909d212e3bc401780ed05aa08ec02d40db803a01348c5935d06e2176c30782ab0d261dec3278739086e01c4b7484e526a651e43c6811b04a234bc09e86c90e721d140e5867f01b6454417a8bf68397528c1158474827b42bc0f890a882370aac00e80ed862652a431440dbab62036c1e48125024600840c683bd06bd036ea5183e5077a5df2038d1510bb6067a037c2f300de310410c406f960a0bbc56c404d809a01bc0b093a680df01341b6801d0c1e4d741b884ed25d61a24340939f05561e046c087f7014e36fc7318b711d0101a615584d280c71b1c3709054809b023c1b6801d00de1fbc4be81d300ae013415596e122a2176c222811b06aa100c03182091725018e01e807100d22e4a026c1d3007a015c00e836d00de25f4b5f86892e0a0ef4c7196e10bb6013412c92d703f2111423a840313d2018c0b7404d8d121834303803d003a1fbc1b6804d00e200a410381cb12f203b40fd840301b604f20e9c36d00de25f426982ab224a183c1954113976e00ac8ae878a81b70b6c1208b290b5e1b7c02c406f86da007403787590eb61fdc6df8e711cc639dc25f8e8102a21b2493784e526b901be1b6801d09a60aac06d8057007a044c1be9911047207fc104825b04a6176c0e98379081a07640ed806f02de573c237807f08d508e600e811304710df600e84d301b6044c1068239a2a2176c11c4379a10e44ea10dc21b244e44ea089d1133222446c4ab803d00ae087c22687690ee211d4389942c81b7134c155836d06f20834104889d3222446c08980db05f6086c1c9878709310de6307832b06e35a749ae436d856a134a132c36d04ca2cfc3ff8b4286db2ccc59787fd16590cbe29e832e86d70a6c92d43698b6e42da1b1c52b1cf50d6e1cd8d68869f14a464c434da4925c0a130c75b04c10d0e3af8ddc86670a2c7a443218a5e37da18ec28517d10c6e1b0831c862f0eb41fd42f789265122178c28507d108b600e938c80ab015411642ed88a624a216ec9112ba1099e2478412845f0a2c82b422586b60d5c16e86b284330bc456741f988920dd403782248383009c10f41af8d4a5da208ec34b06b6099a085c7a90f8235b49164023a2ee482200ec0232662007206dc99713560ed44c8404dadc200f49cb404b8b8a3c942d58f2a803b008c9f380db009600746c9811d0962007c1de80270032009401191370c9a0134919915d07b20da430690d116da11247f5844481b7012c00e802327ce013406d86e93005036e025802325d6047406d804b003a364c4cb842100464f9c02684b1003e0ef40138025192a44dc326836907b244ec44e876902162eba026c4b1009600746c9801f077a009401191370f76013208ec4b1009600746c9801f077a0094011913705d24c8ca8c80150c1a01363d48368803b012c011864d003a01340e0811d06860d340cc8443056a58ba08ec0230096007402681c1226e12c432681af0dd24344a748cd1023a08bc30692bf08864e941bc89a7135218d44c441af8046012c00e804d038212c43268449056a58bc10c81af069627d468d41af8c9a070422492350c1a0ad4b1787c1226e4afc0fc93a513ea06ba10cc7d9113a0dd485d8584838312c432686ed0556255499194e919a25414306844704ae07e2026c02327ce01340258c95004644dc258864d04321ba486895050f6a355c30682b5041a08540e04219809a00740258c95004644dc258864d01b60bb410c936f25fa45144c3899713261084166966d0306458a10cc0230096036c176804d003a44dc3268219111e0ccc64a93a525fa265c4c38421059a465cb368139276508660118c9505da44dc30692bf274a4bf44c389ab132e1084b3683b50772264410a898c81b7012c9198022809b012c64a8023226e12c432682e90dda0aac4aa93232a320054a74842f2a0a013430687a926de1fb43b49195063626348e3820f0749007602580230c9a086491a90d12646036c00e8343069a111200ec0db0046086400e804b0c9a4c8c86884b105ee1ea433e879f05f3)))) (q (q (ReplayFast.packedGroup 6 0x1df417c88488827327421d83fd8bae5f2c0f343d587f2078c1fd83d508260ff220ac89d18dd104e20983491de235ec6bb81e68827369c7af8dab03cd0f5608a83f903c60fec1ea83fd812a0a6c90243d5850a0f54126839b03da06845628ab104124ab45758b370bfe104c02483fc8827323c887836107e623ba17ec24d05f9103e426884906e61f6c59143d587aa3a321fdc6d707f5102621d84030f72058c1b9978887f7078c131929f15610c76300831c83c71b5c0f1424782a2091a0f1c1e31f5a11e402b968b07f64c2417643fb80ae27a48a184092be1078e58d81e307f646ba206c03f2d821c446f04247ab52091a204c211041a0a144fe44038bae1ee46da44018e261f52076c18d071a03b21fecc431ead0fee15f89fc817b31b405e8c4487d35a2c7d6911d25e20fa417643f987da1b5c0798a5d01ca039c75943f581d654e21f6c47914865a2c1dc82ec87d308349ff43e58abe287a1f1c04918850f860a08b4e87bb09f414d930701210f5614e83d487b30afc52543d5b10e3ba21bfc78d2e1103462eb816308761ee406881dd109a0dfc07b43bf832e335454843bb96de10021d7c14b18510e9e44196a486df13ac7ab40779a2e0dbc03b41e3852e0a74798411583c6045483083a7075e0eec897906120b20eec36a85b3077e56bc04c8e4d23a50efe76a968920290eee36a8ed525563f7a1d7ced50daa387400a80a71e8600bc97f9015075e0eec82c81e70bae026414891db286e052c073887510e2120c51389a5248a51fc2728e3287773b547a1802f10de5d921d7cf432bea3f7a1d3d061041f1b541d74115874e078c08a83d51df61b8c126820f077656bc04c828112dd0eee37183be876f29cc88f43ad96ea48c45bc43a7841e447458d92f1041a3eb2107c1e30ae63dfc7b44115874e078c1ea9005076e0454802420182ea48ba08ac6e31636045484f961f1f2a026208ac4a12d1613947d68057007601f42dd876d2c0a3f04482890b121a59048fd88c7114a026420e81490aa206f407095f10476083410782010422563c0488053075a0eec08a8cde87ab15cc0f143bf84c60efc55843c98bd24c6a1dfcdb9048a3b1a1dbd4d71df50e9e0f183a70dc63da4afa9004874f078c1db83a71e4a535c74843b7876e078a1dcc03f00ae11e40c0956f26110ede36e83af88f22c3a1d5c0fb06850e9e25082748743399cc3b42f58522270a10cc5dd23062cb2105c6c50c820b3c2538b03135e189c34c41e3a126078c82890950dae082a0f3c7b925d6011421d81e92a1a175c296852b257e213499381e706e644d410f41e38432414417a83a12126026414d86d703c63fd49088eeb074b093416482fd85fa4d3446241e3883a0a6c32282c903c60bfcb8d817311863ec445b93f12e310e86021905121260594b0f951d205209f4122860115de4eac7fa8eeb01d63214457886924790bd617a90511eb20264849829d0dae108c43a8379917a231c14e864506b60b24bd291bc85eb424c10c909720a23d6414e86d705ea1ee47ac90510dae395c72989a704ea126c61d8f3d2d150d26b0a930e843308641a4909320a2422c04c83a11eb261cc49e868b0dae0b2c67a8fb105c22f5c1bc8bef02a63fd21d0c6410dae468a1a4d0930692424c828960320520e7e14b86012cea24f488389c486933d64828832b894e09d210cc2192116414484986d7069248741959029227e09143008c812f4e098a195d09301320a6c84586d7073e3fd41d08f59104224f44a3910711920cac775824d2bf10e8684980990dae0544022829b010e21d44398a2722025e3c935809a873f0264845909307171b5c1bc437d8f9644e49744379883a0a6c4108947119248321a4c78d20a21b5c1a49029052e1804335893d220e40a4828836d852e1914164933486931e3482886d7069256bc7ac835b853a304a1a4d0510dae3fd4b018f59053a589443a8235944e48a210cd095212e086411a432b937a3ec41c291ec846b424c84580990f36414436b8b408433424c8288219065640a411a85dc865708642cf9093211641442ee82b9ab5e3d6411cd4e104e90866849908b20a21b5c10c8239087656bc7ac829d05720bd65d98eea8573011472988490fc2213423c949d023108e6b01909320a23d6414e8ff52c4a21cc8808875144e051c0f686d71ca2395487192290e6617e43c785b717ee32d42db839b07ae0f2c1ee8d0319f2339420c83311196237442f965d09ce5caa10cd09320a240a410c823595de3d6430082450dae00dc7164219a12640a43009051048a0864a228f5884334144814824521260a5c36b8ff5212640a4300908b0b6e34f465a8c77228207241eb8a1e82370ba400a82ab25d6183c907939c81ff55ecb7740ad9f5a0bb4b45405982361fcc07f8059065602b208dc059046903fe00e80590fe6086407f82b880b301643f9801d00c5016602c86df0471016602c87d1023508663f9801d2226463c3b88769185e64441a483470e26005c27f98bb08e902fe3f98d430fde462c05f411b8d9a1fcc00e811b23162d0a08dc01d0d9a1fcc08d8b4301ff1fbc07f411ba95a2d0a02cc059055609f436f9363093a16bc32c81fd003a08646dd8f3923c60954483861d1d2902fea5680be80b31b7c9b180590fe6007417a811b06571eec3b492e2823700742d7805926c6) (q (ReplayFast.packedGroup 6 0x45405a940120a603447f0849d20b6038c76b80eb29a2241c48689a5114a19cc7ce98c7202e5904039814910d5038e0688fe120b6414c23c968b09ca14842d881431c72152c937800d12361a349da84b120cd0346897905320b603448598ed681a3414c82d89bd15de3e746f78072816b0454030808920a612747a280b52a663f8205ac08900c2029c08a80b520a600542d48f45093a079c3988072816b02240309053022a416c2d1852129ca3d12044c089016a018408a80d101c6010c0dc817d07d223340cb8208837316a424e80430972287c466890302522f7416640e39fba16b41f48ed101d6287c094815b21b23e5a068c0b501a21b5410c40d1816a022403081151c2a38447ee904f0b4e034404a85dd20ee0efa068c4a50b4e1484ac580d11236190471e40d182fa1484ac581491236249486788fb1c7a22949e48179014215fc32181b900a252941ff841a816b0224030811501a202d4107849d0b52038a107c3e9225e3b4a05ac11500c2022406880b52166034205ac3e9253624140d291fb016a06aead78e26816b168c290853d00e61e6c05a854c81c763f425c40d187d23b448978a1f209e04a40a994bf1f2e097c48f408980c2022406880e31e3a0fb474480eb0daa4aa2071c0d1022a022403080e3311216a424e81ab1d5d03460448115093a091c0308015014e038c06885a903ce1b547a084b70a4224141078e890daa5522107c49d001a4faa068c0e3048e018405380d1041d079e3dc843b1aae079c204420f81c6022408a8061093a64041078ed2885f0a445ce420f8b5206ae0178c2681c7083c044c24700c2045479f80891fba0fb476881ab027e4484071886d2196244c5f38f968357022408a806107da3b447ee8f3f0356413a044c061048e029c08a842f0112413a217c5211e7e1684a724429891a07a2123c061014e04540398247051e1b5490243f98eba11ca182cfad08f200fc8d78de1092217a48d64247848e0c147ee80731e7e05141488087075f21cc8fe8a40860b3cfc18285d7052201cc76891db10e249144d28875117a052c073807b1c66002c272947710ae3e5a182cf3f052201cc2eb8e17002a5a2c7d684e509da17dc01a9263075e3e5c80883052d65091e1fc8246882b13ac50743f980e60fe47a0879b0daa053c8ab43f9893a01cc14883f90daa4abc76986d5052211e4bcd42479e7e0a44039904f0a42168412343f9852214842d1824687bb254410543b7ae86046217cd55710da4802104c0e530c906ce0d9893d00165d520d5c4a507b901860d583e90356082417c8061022a44bc2d486e3076d0f569308653096214bc03e961f25d6457c5ba8362876f0edc75c968f121a229475c80f32ef2039406e961f04c653cc5bb43b793f21302104c2f9022a018410486e30b5217740798bbd072b039c191c0e51d71082603086e300c20be408a81ab07f256bc06e85a90982241c4d2890b10b2127410484e524820c8a104d5550bee082458e4323941e3bd2104c20909d63bd2104c24d0c7a144491e41ab864606ac17c8061022a0fb423c8f7f1ee21b8c2eb820883570e5403082f903563c9ca6b8e92835701840d58114872b018417c8115072a16a4acb8907134a0f521cac0610dc6018417c8323022a12742d494f91436241495883b704c653cc1ca903e876f0edc9b68f02876f175c20982c1035a32d2191c3b708f20c8c03043fb859e33321eec02f13b90ede03082f9076e04541fd86e3093a12f448389a507b90fee7b196191de90f7624e83dc87f3098ca798ab087bb568c1ead2411d250ede03085a902290ece386871a873b001cb6e40b9817255521cac5d718ed0c163d3932685f3045403085a9229d0a5680d8e84841316a468c41c58f1a271a05ec05709b6135c603802a80c301841f48115017a3bb403bc24d059200c402d4061817a071403b83ed20563bb41218f5b052a098c03040898bae058c21d8403072a543203bc0bd022a426c0e28209211a3d6c8158037052a0be401f8c3b00ae11e4b4581e900ee0254162814b01122f6c43681572aae3eca17cd02b1dda3d6c14a85d7044a052c03a80dd0f725aca104cf5b13aa40aa0e2c0bd022a07147ad8ff707da59e477641c5817a426c08a82091eb6396472d86cb213212c40e2908d25d6104c04a82c1035a052c1128eed00ae11e48d68fad2d164c2430d84ed06860b2427f8b750fb627dc1aa883e841302f484d8115041242347ad8413012a0a640a582c105922f9424381571f650896126934f2c95082605e81c50229078e14195f8838b61b47ad40bd8dae0fe41ea912f07f60fe41ea95af012a078c08a80bd1dd207144a1910104110856290864518860034bf54209829e52fa0e2c09510423ba205ec3fb07f20f54ad7809507ba078c05e90910f921e6c1268c8b197e2274104912519d634341d983051806054c89d40bd844a09341ee83b7038a114c50f911d039a085410680bd16ed0716ad78095008a2b7c1be839d15be56bc50f81c502a60e5a112c42f0c22182412683dd00fa0be4390839d0e46089420a842918550be612695af012a01141be839d242a2134893837322820be2217d5af008a555456f837d049a02541ce9215109a449c1b9913505f10e761ee841724b10be66228c4d073a3152112c22505f21caa214c20d15610be625892310fb6) (ReplayFast.packedGroup 6 0x23b2031c2c7267d00960b185291202172c25991cd2c2d000e0128063053204640dc806300060a640cc8701076e0c12001c10300060094577806303321af402b847903720c143808113261213cc0b78f4109d607e20b7c16f0ae63d8a0b7c4a102de39e4789416f8b4653dc48188fb2d4a060c2b98f148207009403182990232018c17c800300c60a6401281990d7a007415c816f05e20edc089810309420d6a081c0cb1f321284081435ba0b62bec830416f887606640b187b9085254340f488df092614b427685d72d6632b40b742f19efe000e031802515de1af40018f3f05e21c047ae93311f5a3cc42fb824500723d42178c003004a2bbc031829902323cfc0cc801d1eb60c141db8f5902263c3c64b82f08007018c14c802502320be4001802500c60a6408c904f03320ae41db92b285730074182400380c60a64012811900c60be40318299004a000c08ccc3b03d1000e9ff8063053206641db8025003a018c9ff8283053210ec01f86bd00ae11e42589309235a1a94001909321160d6c32282b90f1a15142cf8a37108e17dcb1b845e80070074031802527fe0a0c0cc8113094a09d484680031f65044e01f805708f24c2408989e91c9204620b7d327245a076461c89732d85000e0c18002804b0094031816f05f306e4380416f80c60a641f4816f00e6066435e801d082a0c141db841b05f23c2c6f78f408837044c97842f980e6106c82d8f9905f2416220dc1ad00e645fc04388752562289c48294f71042418220ac01d08f20fa40b78073007e018c35e904f20a63cfc3cd829102a200d4933919310ea21cc2448a27220219acc60854e82df00940b781b90e02018a118c47900ae5f9c118968a82df018c0cc801d05320fa4182836f076e0b0423c92f10226352c0b78bde822711e402b930913d201fc1088fac804b11e4521968b05da5a2c27684ef1876015c01f8063033212c414c91ad077a175c34f861b0d4a457c3958025004e1e9c3c581132cd2211a1dbc47900ae4c2425884fd069e1f8c1db4409a956501a11ec79b0b6608f21ffc4a12aa6028a1fdc7950f2e416a1eec67109310ede02b84b1077a00f41db43bf865a052c06043798f361dccb9b4247853a091c042436f850a06b49504351944e208212ecc0513d24c1208ec11d04b90a66383801d0e09091e1ee887481370a649344063848e00fc04d87f3185e007403192e2848f026c1a8824720a611e43f9836f13de64321b7c479125d091e01f809b0fe6091c37291e8848f026c370803f01361fcc1b78765048e2cfa1b7c3512056026c3f982450eca64921a8c03f01361fcc193cc2f0da64b8a123cc6b12ae446c8899524847b08f48fa848924da12da105c6db25c50826300933683cf05343c98bfb19de21cc24497e8832316d4677848929c904eead494d481370fa40f3809b041204ec0538101041638842578479235a06441a790670fc624ac87d82d51999082e09d809b0412029c0808f751b421b5402b84af007e11e48d681912bb228b401583271fd24b5c521413b813608241058e591efe36dc7b886e3095e11e48d68191069e3dbc3f1813a841715cc04d40cb89d616cc065413b92560fea001c13b2b56000c4e641c588de576421f409b87d2026a0c9c849109a42e41b984dc8137026c00e8209095e071204dc2090136029c79f9053032641540f1c4a70c820a4401a97c08327385c08081918ba211e40c98a1310b60d3c989409b8412026c7af85d10322078c46f8529095e04a404a81351e1e063c8b9971683c7174408b843b0812325a0c8cf5b03223d7416786c5095e11e48d6834f0fc624ac66641c5807e11e4c718a42832336ac6d381910876075c99087b318b2064a0c8cf5b0dae4c942578dab1b4e064404a8f5b1eae0dbc0b7879b17ea239c60141938fbe015c2e884792be24c24509949b09fa467a04dc2090136426c0c9814b048e02520c9c2090136426c14e8e611cc6021c43a88c712a2082c84e84b3038a015c36b803f08f246b4984861b09f20d3c0c990910b96058c4e78e3525cd064e27581e301da064c4ac8fb70b3e0d420f1d09b0dae398408c823b03c5071604d909b053a021c1bc887481370efc04d80e32131026e10483bf038a026c123c07507fe21d4985409b8876026c14e85d1010e21d45138951048e237c84741c5812a052c04d829d0ba2021c43a8a27118e254420a86c5059e537c88b81c505fd10560438871248a12bc84784151f6a00d40548479235a290cb4592d709ca4a1caf84415895e063c0ab9717224e47ba204c18f02aa076204dc14d0136025421d829d0ba2021c43a8a2712a20ffc123829d010e21cc8808871248a026c04a843b0ba23ed4292803509d602a42a780c30f1a0384426803f08f25274af843ff917a32341c191ec81370a740a8808710e6440427586d70135064647a8feb032200fc23c91ad0232186cba18de086f3025436b8378877f08243ef85d1077e10ec0eb932129361ecc62c95f0877f025414c82c108f22af212fc087124221ca123d4df0f1a21243e79116841f16cc20a410d81520432104c08903cf007405640ff81fe267468c41b9807e11e4b458fad00ae182c93984f0822b0d64a1a40e3859e129c32382830e5225ec43d921e81a3060c7cb4089822a01840449053016a03447f080e32a563e72071c08900c2))) (q (ReplayFast.packedGroup 6 0x13bc297807f28b61cac24c84632b590c8e923845307f106ae19190cf120606ac26044878b5217048024475805e45f2239c4a109762414958839c88d7433c48182b7098111a62b4856d091a2fc4213c45318150fa625084b50bb601245cc955c876f13044818907219e26941db98db1e690ede66a942e873b01d416c43918dee210a1bfc5a91e6a3c4c125804901ce02641a8c0a9026a0cb4771432f805e477c50382f2813b00bcb7d96d5097a197c094890304fa433c036935d07661c449ae860f005e0124ae1809d047605cc9f293890e9a07ea036c28d00d90c8e7d38f64856f16a47b4423d8b52427a0d5c5a9230101b683d8dfb2039013e02790b300da08f425084b5003a3b5c2d986d520ea24148fd81a5056e3a743b692171d5e06ac03942b7896a007476b86d51c4e3864824423da166013c0368e89096a00741f48ed680db013c859806d1db208f474e8525056e0e4476b42b79d3a010c24f863900e65674721423d9db20c8c76a849f0a7a447413e82b71dae08f43618eaf20ee421403942b7b1da18fc13e8ed9056e3afc36482d5266a22fcac94323893e1b2423a406d809e42cc29e85b31d123b6424f806d11d90bc64f484ff0a6e048216bc2c702e639ba124c4b50d7a1b64044423d82a663b464387870cae17ac94741c985462fea0c4c2d525b9013e859804e818f4ac4449974d28d502be0578e9481730d44491404f809e02e406340e98c02381a065d1e1192102e60c480cb01d208f41569077012204a436a85b3094212f448688a5120e23fc48291fb0a7a12d405c876d01ca13ac0de851d308e154420b87611d561e340e4423d8942062406580e90daa0b5c29e84b50b6612f44828907121a47ec0d288ff114a208475884eb01ca38dc2a881bd0a3a12fc3c684170ec2072637881c88313032c0748043203e2bbc88e827d011a04a425086d5047a39e474f40e9896a007429e80e9031241dc6c74189896a007407480dd02a33ae40a485bb06465aaa074c4b5003a407c5778426819703a436a80ca81d3128406580e91dca2bbc83b8ebb0eda3aa2074c0e91d7616ec178960481d3407c0b78ea881974d8c78040c7809e054424380c7019603a40c486d504910bd632e855084932c0475c4189831212842fa829113863ab41538ac50de20cbcad14189894211aa074c0cb090e3c045ca8eba8197121c74a8e9309363a142509605120a47ec7428143052a13ac3788188818f013c243837f019600540278151090e3a5474984b10942031c74885b3311a3a1c20d8e791d05031ea7b8903219e241444391fb0a4212846ac8d5d086e0684124812905ea09f4322940f073a003404e9515030a0b4427580c70b4a03a474b8c690de2288a17ac5210b4613ac2d28e970de2503cc4689ff054e3a1a0a8c48708e60bd424d86d513d6054475c84a10b760a3492942f5876e3a2c06e8eb109420bd21dbc48b076e3ae4250846889173a4c74284a11ce911ce243848b06ff11cc24d849d0daa1b7c2d994b51e06241499283f123f60dfc753449d8daa3c02239c48709361b54239449b8daa3a4a245c4870916032c745448b8942122c0a884a110ed122e70c8e92890f12d400e8e95090e032c15784a1096a007435e86df1e0a2c5c3db8fed0c7e01a42fb8ecb288a0a2401b823b12f60b1cbfd4487896a007474a84a1096a007477281510b6623b2057d86d1df9013e02798af015d02e664882cc815f013c9b180af223a09f405c86c3084f03746f78ea68173127c2d984bd093e24148fd80b919223a7a05cc905034a240cbaf959d1d4d02be0279363015e407c2d982d70d9202e216bc14f02863ac205cd8ed0c7e127c25e89051216240c48691fb110e254486788a50d2e02e46b88eb101ba127c0bc80e509d6589c06281bd1c6e05ec1b0842711e2590c45982d72a2902e624f84bd120a06948fd80b9137e0c8e1918b3481733ae43cd9318815f02bcb7e8043093e447413e82a9011a04a424385a301721b0c06e8ea703f23b22243c0991df6122c75240b9893e12f405c89050bee47ec45b893f090e3b22057d01f015e127c36484bd120a47ec0d2853d09363ac4beb88f8893702bc24d89bf041e3bea24dc20f1d6d121ea5f8ee70131013eaa8804e890b3b24184c6470611120e2d18efa85d70abc3db86f705d60fba1c8c5b32b3217bc481800d219e3d3a0c4ce371d2d013e1c8839b093e1b242418e91296a24144818e79110e22dc8678e8331da18fc16a8c9f013e002c0008009001a013c13d8ce91fe20622241c49f08eb53dc48190cf05aa58b49fc446bb1523ae21c8c39108d511cec368efa88d73a2c0a7846b1d261e6c2d984eb28825662235ce8b029e127c2d984eb0d9212f448291fb116e15446418ee70f1a3a5cc558e8688d30a344e144439816182c221421b87261e1c10d446795a23f5a063d6dd244600443c689d3018d11968678fa688bf514c7d3444599765222221d39f25790e461c894b2887f380445c443b8efa2bd4219d13f2aa9016625a84bf00b20262214c01b08b9106e0c785350efe473c20ad21301664c9c076c2a70a6a03b4373877e87d31b5406543b78c8a468a1adc24b26650be60a18e0531290bc648291fb034a26fa0fcc5250c8e5af414388bd090a235a0b7c28f091504de09b8108823300dc9a395bc82270a3495741038942) (q (ReplayFast.packedGroup 6 0x12d400e9693022608f40774113896a00745f986bd0dbe429c992811310f64ac42a182d88227128473982d7262101ae010804f04ae01ac25a801d05d6072c7b481eb1e4d01ae00a8257096a0074175806b086e058c0e581130d7a1b7c7b885d7232254343dc8403081e13bc101406b85d6128425a801d03960adc7b498ff0062039c36f94651ee205cc0c185d71e2a5acc035852f00fe12c4bd694c1043602cc1ab915e85d7072c25a801d094255140738031134a5194483817323c65d120e0d2eb008a14a42e584b1239a1bc41f8844110a21f7c3d3975309f2526c99383730382581a12bc049094212d400e946f1ec509461c28994842f092c14f938083bb0abc3e08163236903fe3da86f70bae03fa04ec9e9204a13fa02cd8fb10e10086027802103ba01642578015042e11fc128809d0556183cc5181e5005e565480780e71fb5079629485cb239a036a04ec02f2b2a402c073953903ca0a3435e809d08260372128c049005e094412b95951fb25a2469886df023e403a12bc04904a25b1c1798b7a84a30c9481e421981e6039c52a421783ba016410b8b97214a183c073955d2a7216fc14690a91fda41ea10bc05908fe40cc1448b7a83bb4bbc02c41d991be1104bdc4059802a01640e5c049094251ba085c18f2f590166257810b0a52016423f8f6f1b764d7406d945b01e612640738980834f117c26040db8b960114155935d0c1e3dec08d945b044e0c3c128825703b225a40ee405988fe3dbc79c803300b2565479440599e72078401980492d8e3d4c179807b065a451a010c04f002a0164010406d85460a948114059a5de128402480590d863dac2d4934080b3016402492d129f101662858f6a8097483c97582ab26ba183c1b8939f0d0e462c2ae8d468043008402c806d009502de3af83f8813b1b24946406d896a1af40368219005e1af425081a70cbe09f404e406d855e0d04b7896f70f820c44247865105d65aa454981630bc20abc21c97f7016e59641f3404b8d7a1284025806c813b036c25c406d9ec600bc84f823d29fe197c13e80da80970abc35e84a100da012c25c406d855e12d42cf918322a210dc3db884d10920dcc10b404b80961af406d4059804201b404e805903950c064cc839c8397037401784a10396069e36485a92155036e48389a51206433c017941880b31af406d84a10602016206dc2ab0c1e046c034935301b5016635e8059034e4102188c6892d7e1a14b8282eb0ac90c06017811f2a9a1ed408f86892d7e1a14b8282eb0ad604a421a409d813a08663648f6e813b1af404e87b500d2012410c827d06020c8c2eb83112d660dfa191c6c91e723dac794832180662c92188c4410bae2124426935906720e62180cf2f14523d4a10cc6bd013a1ed43448391272a1a14b828219220a0bae213945a84331b247b594031e510276364986080db1284036809d01b901b602584a100da460c25c89031c1e433c7d3900080db012c35e84b505d6167c8a884412f960c0416c91db04fa01b49ae80690d261ebc10c939e8603012401786bd10da21c486789a51ce634ec163823b06260aac36490ee85d700bc25084b50972197c482890704fa4ac44d282d900da4d7430780690d26013495b93530f5e193c32883bd0e56086626d8c3e80971b247b24021809600820f8c48701dd012e0258bf302270adcc7f40b7ac92454cc1583108097044c25084b5016e06ac09492cf31fe167c0258b1708721bdcc0784931f5106ae3e082af23ca17840f840b78f820abc250843702c6648cb838c9b035600bc0f8859f2daa12f448389a50432483c975860f256e02da10cc1db00e907c6234897483b75aa41c784ef09da0cf41a59247275906ae0b187c131fe167c24e8bf10ad1044e08582af094212d425d890512064ac486782d90252044c2ee918304321bdcb378b33035603cc52c83010fa204fc80041aba14642248014113855e12d421b81a305d6454408941a3a6b259bc3db83ea822710dc17583e8821711fc7b240218042042c06e802f0942076a085cf6f08d63e9a04ed0a51ec600bcc73402180420274085802f094212d408981a3023f167c3da86f7087a4cec59e945b314d044e01784a122f9042e089802f094212d408581a30b3e1ed437b843d167a627c91b410b8a5e01fc01784a1096a5b5425e8129120a241c95889a523b609f41978045241e4bac9c3860f31464adc2f080b702162cb2089c4a1096a047c23a81ab022615d20d5c4410dee10f4c1d933b28b61ed46ab411f805e128425a81570a5e4e8408f81a383b615d208fc1570a5e4e8403f802f094212d425e8905120e4ac44d291db04fa0cbc02293870c1e013495b811f021741b4337802909320884231810a823f0c8427784ed016d0276010809d08e502de34396cd077a4e7a04ec4a1096a02748a886f7005e12eca1b890504fa4ac416c812900da4d743078069016e02ccab140218356008408f81a3009662b40f841a3896a065c1db82ab26ba183c0b380f331461784b4e8a91165e29dc52c876503463caa08fd8ff03e212d402282ab26ba183c1c8804d0aea1274a2d8f7b0d0e089c1879145023d07c62d480991ed607c479a4021804263fc2d4973a804306ac2978157274256c4c7f859f28ee5acc27687a920da13fc010802906464edc245849d9b6616bc6df448b89da) (ReplayFast.packedGroup 6 0x2bbc76f80ff9c4622c449640a18be23b1477b93631dea0b54199404b8042013c00a804b03d6028407f84b5003a12847ba989c820702cc8af40ff896a12c400e8d5f09363a1407f8e870b82040c07980e50bee29644c089272499040e74280f3052a03943788a5b217e3a5a07fc4b5003a3a4c250988f1d0902860f580a1094212d400e8103008a4bac07f80351eea362477d85a90cbe23b4146812900ea037403f852f2b62563421b82b704ba457cc20835f185e13b483f8381038e51da07fc103096212d400e8feb0382080c10d810b309a03fc01a94ab0105040e25a801d020600d4b488efb2b923b22081c4b5003a00d4b488ec905120214b41887501fe22bc46f8e7f01b903fe36a9842814312d400e8e930936357c05092eb0c8a03fc74894f9120a06940818e8300fe055c297915f25ce13b4c1195812499040e25a801d1d2653e448188fb120a224c2d48645008a35646ae84a1030602a429396eb22ea043c2be8451001a113c09a8387071213d41ff8e8b05a209b415b82a70ec630bc50140ff808a12c42e58feb0382080c10d8e97185e3a2c08585bf0eca33ec74140a1896a007474984a11d0e00e4c468333289616a42df82c704763a4474b86f103b1014603a8c0880970054010804f03d6014402580a10942627425a8103031203fa081c103023e60a20c4d839027e01d46b398ed28b65aa207fc129035660e2050ce931d2a0b5474a8e8501e60394526982b0d920a5437b8e970ee2213a025c4a1009602846c68f01006a03fc32f8d31051a3b2c77292eb0c1e4a1207fc11f233102860258035014203fc364803503ca4bac155860f241e0e44a7a890512164ac44a88083029607a41039813063218fc0c48d90840f12fc323818883d3360c18c809883cb00d425081e50b525b548ef812900ea09f4c0b84370f820fac0ed970683cb488476340ff8d923bec12894f92d06191c16a852f12160a344a880dd25ba07a478140a1895e02840f296c7302e61fa050c03509421b2424294f52d06241414692b101ba501c20d8ea6809712846af8e931d2a1b2432382d501423a442d480ff1d2e1d943e892dd0096252c4a68e87116e24640f08207265609ec40e881f1d1609f41c1878d082e326a050c2d5095e0794b638e871d1600e40f082871dce0cb4ae988b911563a62028c0150042013c0f580a100a21284bff8ebb224204fc43992b123fa24148b58f0501e61704072962714b205f42e48efc80a3028474a86c31d0a35646ae84b50cb2128407982950b82039483a86fd14b2260c481890d0fe6172441d884110565c9486788a51d22297c5298a630aee05e49e494fd28b21d9c1f98a8f00a2234a082c9d720e902867ba80151d2a190436180a11d220b542d496ed120a242c48181a512a24b7474b85d7020a3a0cb5991910f1a5ddc7454105a19e12842938183318a028a050ce95095e172c16a83331d0e0284741818f0216106c66040a19d2a0b54361864109425a54a4989051206002c45b90cf318a09ec08280a084a33c047538efb0d92060c16a97d883d73a3c0f58035096a0074b488ef483d73a3c01a81eb1dea3bdc24f82511d6a04fc8908dd110ea3be445e864705aa4e3c4bd8ec5051a183c7f68ede84a300d477b849f1afe191c16a897b051a0a2476f8ec50c1e3fb436494f51df2094448580ed12a24b74779425188123a8a0f5d27f1d1d04262d48ef281170944429402181160084027804303960b6489780f303d62334021912f096a00746ff807d05d60aa404b8257025212d400e80e709420124135810927c200c4aef8fc128ca26940b9890711ea378c7e4410989421704084426b8092039c38f82cd006202a403d8b7d136e09ac5d342eb9fae50347c841eb808637fc89784b5003a23340f680dd009207ac0f082ea83d707ac16642d9896a007489184b5003a01242508033049643fc43188611152433c0f082d91ffe50247dd989901ba0bae143832d22950b66577911d01ba09f4bb542d783ee555212bce132ee64b9a089c33f09de1d2a045c021009e022a084c17527ba5022045c0150396044c04585f10942010c6ff810931ee03ac22280310b825194986817510c626947d58f931152241c73f84c082131284073803128ca05d423f88cd1f8d022e02480431bfe4774045815b059a04246fa900b1fde039c2808fd903e3092c1a84109808647740ad81291bfe17c408441a799aa5192084c2cd009207ac0d381f102123f520f8c2cd0092128401980e700f602a4a3288632cda221cc3a41a780fa12bc294849906ba0bdc2cf86c9034d07ae06e80e70e3a0d447eb408b8116025c805846701b9044e08993632149044e2f88049223a4d8c13e8a29206103be03a92de80d705d47f2402180d600840278015022607acb4984b5003a00bcaca8b7b051a03740f884b5003a03bc07980e70b7e260491d900c83d700bc25a801d2d2656547ff4113802a044cb4981eb04ae00bc25a801d16f60a3406e82b7273242b436f862a856f10dc37883fc84af12d400e825705124e6481b42578092128401793810cbe092c2d4903683d712d400e81eb0406037411ec28d16f5080e97585290962172c8e681632106240427692550f5a585c9189327004e4ca20f5c5cb096a00740f586df16f60a24c0e88df207d07ae01784a12d06578c21b981c8227))))) (q (q (q (ReplayFast.packedGroup 6 0x23c17080b51b860b240d640b5811e02d40c48043004218e40ec8ec7021e53e20ecc021059e12d400e802105d20b8412281ac816b010c03e84b5003a12bc29480b509324424466867506ba5a6a06bc24501ad067e3388ab681ff02bc25a801d035607f4010819f0942076490792eb0c1e062407f81e51abe3a4418c85a91d163914acb41e59e9a00820ecc1fd035602bc0cf8021096a00740ec8e951d963bf49b992b1120a0624a7c41d9835602bc25a802105d214f400e86d1059e0b840ec8ad9156e19ec15d867d15aa0e6c56e82630e0a2a7c3f9870912da233c3198adb06e620f45658bcd159d067e25a802105d20074257852905c2067c9ae818901fe0b3c4c78ad909321c14a2d85c92399067e25a801d0042067c0c481f6833f00840ec84b5003a0ba41708529095e1b44167898f15b20f7455b40af815e023c0d580af096a007401080430c72067c0f28ef6833f0624010819f1d96370c250827f05925d220cfc021147e043cb3f40af835602bc25a801d0042062407f849f033e3d34747419f896a00740c4802105d203fc24f82e10c1e54ec48585b312a20b3cb898ad915a61854382883b033d03fe0108c231d2902be0d581e9004202bc0f58e8f1d8a03fc0ff41eb835607a405784b5003a128401081ab0b66308448288b72b4607aa057c4b5003a008417486d1015e3e020f4c4b5003a008417481e9040e087c25a801d03d2080c103c4b500420ba400e86d11d7603cc07282e1035107a625a801d00420ba40f48207043f3a3c762906915163bda103c4b5003a07a4101c0210b6630840ec8e4703ef3a547658dc311a107ae74a89c51d0d07a625a802105d2007437286d11f023c142e885b305c2469a065c0210dc659040658ea683cb0ba4762906901af078413f80d683b30a0c13f8e868397431c01041c180fa44b20d6c02105d2023c1318a9e809b00742e585d70e0a01320d5cca10041067e56a8adb0c4a2b5a0cac44d1a5e188410f821d068e1d3415a833a83131b8c01040d9ac3a03620b0c2e9049a098c558411f8596179c0cf857712fd043e7228ec0821718542bd40b580fa12bc29484990c9e42040b085cb274234b48e680b48213068c3db86f728c23fb2082c4831de903fe2d9810880170e140ba90e110f6513c005800930de09e2027c52909660d742e4885111ea1bc43ef84fd09f206543d884071091012e2e585290966473407f40218042012c082807d009e3b4c6b784b5002a128408592eb2c3e023c0398ed7051e191436a9075120a069433285f72aaa13b408784b10759043e76c82e10e020b9a085c04b0042128425a810b003a3b5c83a8905034a389a085c02100963afc08280430942013c7698ed902163b5c31c826305c201cc08986c905aa0a1c773832d2ba630c445c8627115624b2085c02100963b6475f804f1da604140218ae92f510416010804b1d1212d42508105003a3df476b41058042012c2508e89009e3b4c6b780151db2041497586c909762414958810b1dae183c90783191ac1042e025802124f90416010804b09423a241848ebe81ff01f4a4786530962058477085cb120238d447084f910a102d627c8e34814309c4c75856a8097008405080b5009503360798a50816b12d405a801d002a12840e58e21019a405cb0f83d500e63e7401880e7281a02a409a94651fc2143c0b989c120c1033602484a1096a0074019824b21fe542c4d28173120e478c05388f520c2551c04440b5894202d4066961f00e6041425a86590492191438084bb011224143ca81a52eed033602180b504c6033407f863900e6044c23f901904960cb455040ff896a43ec380901701121d9412587f3185e3222066c659049211fc06640b5895e02d407f8105811e11fc83340ff80fa14a424c801501fe11fc714901905ee092c30c85c9014d03fe0249067202e43fc2328860816b0124250865921f625c2025c021009e012c25a801d0396416a050c021014203fc25a801d002a072c7a2802f016a56547f0810527324182082c203035a2dea05ac4b5003a00547a28049202e098cb44824b042e1af436f89ef131201cc91d80b481ff008405080ff02160414975801508fe419c714860f241e0c6411e807282175a4c082410782c6420a082c47f1e8d03fe07f804908fe0c9480c40ff9e8e0b8448482632d45028625a8021009e3d04250804b003a10bc82d404b809e4434010c021009e12d400a804b008602848978dff0216007407980ff1d72362406e8141020a0f54753817501520e14b139239020d041606e8113023e3b2207fd12f008637fc25880ff012e043c154961d00fa04146b18e9f0daa5aac322828f0ab20b5a087c07d1ace3ac42ac86d509421914147955503ee12ea07fc0ff0b82010c2508105119a44f207fc0431bfe44bc75680ff1d61042e025804f004202842f8810f0216010c6ff8113225e03cc0c48ee5023e3b2a0c4c0431bfe044c89780f30312047cc584189808637fc06e98f70d92170474f84c102ea275a08fc32d126d043e08580431bfe043c7728ecb01ff180407f410f8b82566448688a5120a22dc0d28641093e623439a810f05aa3824b8f4105894205d4082410f85160a3c39a410b808637fc8978ebb1d5a3ac4c5982a12f5102862f880a1096a007477a8ec502163ad425084b5003a623c77a410b8c02) (q (ReplayFast.packedGroup 6 0x12a40d0868b08ee36f407980e509aa137637d8f5489ab3a443458e9704d21d943e88bcb22262f0a136c03304d9134e35f8e92898307ac14a81a105d510fe2e389e683d707ac14a42a182820cb421f8ee6847b0a8411e41098f8210e4a15810883d71a2c0f58311015a111411480eb256907ae0f584450092129c16a84bd813e12ee659887c83d712ec0d0868b03d512ee19284b9094e1114024803326024cf225cc68b015912de2e392a311c2279a08ecebd023a3ada25ad1130a111286bd8888487cb0f94b60449fa6560cea138c2710b2903467a188a71e69008601080d08483008412041178042045a24ec021253d09be010826e8937008461644918042325a247c0212fbd122e0108d76890f008484c4485804235ea241c0211b9d11fe0108e5a88eb0084727409580420252239c0211b4d11ae0108da488d300847ae4467804236a2232c0211eb5118e0108ff888bf008472e444580423a3221ec0211e4110d60108f0e885f00847af44278042397a20dc0211bd1104e0108eec881f0084815440d8042424a204c0211fed101e01090528807008482a43ff8042413a1fec0211ead0fee010908c87f3008484843f38042422a1f4c0211eb10f9e0108ff487bb008477543d5804242521dec0211ddd0ede010908e8763008484e43ad804241421d5c0211fb90e860108ff2873b00847d9439980423ed21c8c0211f150e3e0108fb0871300847d7438780423eda1c1c0211d410e060108f9686ff0084774437380423bc21afc0211d650d460108ed0867b0084814433b8042404219cc0211d850cce0108fd0865f0084813432580423cc2191c02120590c460108f3e85db00846d542b18b9614a40ab95b1031e5dd214ac29505620bb47918deb06131a2c15c42ed85620a541768309061f1a2c163430985963a3a176c29505771a2c15d42b1852a0ac417642f98fd20ec2176c2b505d90bde254807d1756010c6de84772ae61d243af95d909da037c27f85c7284e28243368ac70bd6066437f961f264e38d43ee87a702b658448d988890ede211a0f8c0e703e10bb61758e850597012425382ca85d71a2c173d5d12d163eb496b85e9035657c208ec5ab02390b5e06b8e86856343e414ac02105620b5c774804900f621848678edd05290b5e01082b11fe6000c1748294856300841738f2100420ac47ee82d72cee3aca16bc0211fba1a2c06b8fd101b3015c01d807d1f5a11e40f48609041a084469780d92fcd0ac601084a705620b5c75942b1804253241588ff685cf44bc13f42e380423b4406b8ec284ff09fc16cc0211e7e000cb3b8e8c84ff008425382d900420b8c6d3827e85c70084253904705b33a3416bc04905974c0403d405b85aa016a163d3f303320ae215dd8d51bad0ae65d58dbd008655cc15bc71107550a56010904f1eae3fcc01085f126c62bbc813829521190ad625480431552287a158c0210be23f44a628295812a0a1e30081b284ff00846d5825484f71afc320888110fa25444d288ff25aa1a64032862d0a3215c428e427185c6164a136c76504b909ae23e840c84bb092c3008065139218f208fc27f023d09460a48f88849301cc1fd80a6835b14bc0d6423d81ca0e82115c4eb312d087e2fb80ec835b056c2b44021804211e401f84b5043e000c02b81ad045608f498441d5896246b430d805708f24c2401f807d223e5b041a180bd1952450c34e81d4847b55bc9e941f785a2027a013c2a7004d0356378843707e2075c0fb87b318b102de0ba97b2804f015c23c930901aa12c48d6861b016e4bacb4580f516ea009cb11423180ae11e498480d5096246b430d80b71876290c975968b01ea0d0c5ba9143068a46e432a87e5043616642ae878a845700840d684b50571087e0d68021096246b430d805708f212d400e904d2f4d07de0fb843707e2174457b420f89d61452103c17d1a39080e73f88ad1f1107fe275832d01ca0be20fed2f7096246b430d97a683ef1bc422087df0ba2475a0f5c25903d35a2c7d695f10c1206aa0c9d6b3032507969cd833f09de54c20ecc1e503560456af892d72fce045411841ab88f200fc0ec81ab2ce203541a38621046106ae02b97e708de4d5c24881aa83cb01f4257940103890766aec9425180d072e0e58491095e450c60396231341072e02b846f2bb2588cb3841b39dce4f1c4964005ac4a00144bd41ad815a0082002c00526a106ae1a389a0831311e488f82ed2d81054623c8057095e11bc27c911f23865b02087c2c90366438a057c22b011100860108573015d03fe25885292c0e492c27c88511925032e12187a0816b03ec278865709b21262057c1fd004206ac0578d89019602d407f961f01ba1b8c0878efb0b520ac42608ea71c8a0f54780410f804202bc0d580cb01fe1b8c05a82c92c3e03746c481fd021e3c041ea81c11d4e5c6c75c410f804202bc37184b505d20b24345810585c21c0456c40ff816a02bc0e580cb815e06ac01080b501fe1b8c77a810f1df6041425080cb041e0372087c021015e06ac05a80ff0dc63bd4250810f1e0216cca5a80cb120a13ac73c80dd23f63a9c0a8814f264a320c781410f815e06ac05a80ff1dea00842d9967f0196391406e40ff815e06ac7648ef5004216ccacb86e329e6507a05ac0af03563a4c7bf8020815f06ac0fe80af01fe12d400e802105d2) (ReplayFast.packedGroup 6 0x4e3458e911d1214842d082cf048a1b2c0098e930652176474b87d108ee36f427e84f302150ca6748868b18ee30d437a965b1d2e1f4463e40138d96091425382970c0223ac003c007002507d679682bb1d0e11dc54641db82c663540e481db03ea0464c6a8d3301c63afa0fad8d504c6173c19483bf03ea229cc6a82630652173c48484772ad2316c2da80a683eb12acc6a85cf1d120b3c12284772ad2132474b85b50eca31e44f98c352cbe25f484086ab03e90efe1318f2d1d0e093423b956918b616d479d4329b1aa0ca41df88a731aa0ca41df804904c6173c25389091e8a190430086bf08ee316c4f890ff10c6069429f43bfb1aa3a241cf8e9286533cb4b3b8e8683b7014406881db2606648476941dba0264ddc76241c983b6058c02881c884b712a423b957308ba0f24c8a41c984b60aecbde868b27e611dc6de86bd0df654fc13484fd0c2a344c1948d33077e0a8c30096751282251c48792030c6e1d940e443bf9e0634ac77d4329ab960ca21adcb3f2cbe2d020e4c1c91e050ca66998ecc84b75ef434593f308ee36f437d953f04d213f4689825b162223cc3b290a684b740bcaed9034848f1b1cc8641dd8d7e1d9449a97e283b7058cbde805102c603440ed8dc10d164fcc23b8dbd0d7a1beca9f826909fa185468981dd0092091c7b48d2b1ee1091e125803306b6505c49d41dd9d2e34ac74841dbaf7a13ac79b84a90c821a2c9f984771b7a1beca9f84cb04d23cec79a98630b3e28c43c984a283a70d44123841282c701440b183330742573421e416380a2058c00182d90326074c69982e283a70ffc541837e83270cbc699833882c70144174801502c6064c0e995cd03b64c0c1bf41db88ea09520e9c19303a634cc34580ad30b2104a0e9c8f307f5064e1978d3309720ce20b1c4a7064a00e40b1804901ce092c980806482c712e4222411d82e600bca324109881a52341ce40d7853e1a3c43a8871115e49148c68b15013502863e8825a8137399c1df40518a7a0a5425384bd0a7a0a5425c80510212047404d80a101ae3aba050c2630d1617540c981630f825b1cbdb97e100ea123424a851f01420b3c12282e1179d02860808d6f1daa3a740c180a112c5064e0e98afc81373afc75682cf0d96175404d96c72f6e3b1c03a8d211d35026e2ea8ec10136105c20f8ecd0f6a1bd40c9411d894e12f401a811d11e6035c76b411d9d7e091c7644109894e12f417140518a1a12e4268853d052a014498186f909a20ba400a90f91ace04243e082af2de25afc16a945b08ee5aa49f784dd023a0b32084c6f90d163ac419684771b7a12a450484dd1d6e3af413487d10d8e1d9467686791aa5014628684b909a20ba400a853d052a0144981835e80a34c0c02840c182c60abc21b87c107de0ca41f581db00ea031406084e50152120c0ee4051890a1a2c1f081630f8210dc0ee82af2d8e0424b3783ef07d65a741ee837303b61f443b280508a1f025414f814b307d143625c84d10a1a14f414a90f9260623cc75c450d8a7a143414a43bf806e0efa286d30311e6104a268c53d052a129c34584d11d5a039c405899e89a3129c87c8339097b039c16a899e88ab4f7c00143e183a602520e2c15b012a07141f041eb852a002c06841d9ad5e1014a1440df81be13fa0e2c33f0e8e1d34b9041ab8282500a082c351281a0e0206cc15b034203940a08b4d159e5ca4c2740bd82fa0e3a005c0bd03421a2c00582e9059e1b2c17b808f0209002e0d0868b001617c417b400b81b20684345800b06a203ac17082d501e62932005c0d9012e056c094961f012a129c03e81a1022a12bca13852906ba0b540d5863f0a02002c147830c83570e0c02484bc822b0454a01940d071d04561c183dd01ca16b486c40d98d16068406c40bd83d6068434580bd05ee098c345849d05c25a8a05ec455008601f40d0868b017a056c29798f309da015c23c8fad0e32076205ec04300fa0684345805708f23eb4b4580bd0e3207140d584af022907ae9b181ea87cb03941968b6283d707ac15a80431bfe025446682f9050e0c36209940d07390be61c8940d0671079601d9109119a37fc9d598cd08fa10c492e81e507ca158c76d84d1072e1bec186911305f107ae345818881a303440f583fd0d1613541fe85058d160c860228dbd08ee55cc27c91c3254907ae06881eb1e82035c79941eb81a23ccc0f580d1052a14147b0850d06423a3a286c3fd0a171a2c6eb450587fa12ac37c868b2d323a3c075804921fe219c23b8dbd122e55a426484f31ece167c3b2851a83d703440f5829489fb12a42389915002e55ca273c2d521ee38aa0f5cf33094e139c7b0817d03d63a3c0758cae89cf3d8c35f8f3307fa12ac0f58e8f009203ac019825d0eca3d9c37d85cd268907ae16e83fc81a307ac27380d089ef170cb6d44e7a3f2138e34584d5895211dc95280451b7a55cc30484d709fe0d643108d348983174cc2a42d782fa138a068c1eb052a130426a84e705ae03ac13184f7006613f49af80d089fb098c2e390210dea229c48480a70b862aaa27bc68b1e5a093416782e1153d0b5e16b8e8889cf13540d084e701d613d607984e9857e03e452544e79d263a241cf8e8689c705d478944d5af7a1352005c12f0015096e4dd825b178d13568fc81a109aa03ac270c477278513567498e870c02))) (q (ReplayFast.packedGroup 6 0x34049844507ba0d44167815f274e054c215838282bf000c171404d8342057c2f8804c82bf00340d093630025047e0d0829501970204026400d801a09ec13440bf8baa1322006c1f9097206841348081052a024c05f800d2b5e0254b3b868b023e0b3c1ee84130c8261cc49e870111fa4b74030400d8d16024c08f81a104d2020414a800d0092032c04a815f012209f43d08243067a310c20740cb845221ec0d2804930e6103c14980ca823f1af43678060801b06841348081052a024c25383dd08260ce43628c43001a047a05fc26903f2068404082950a7a024c34583ad080e168438080890d7e1fcc3e885db017d07e625c81a104d2020414a84a705d207e413481a101020a5404985f1223a407c577827d012a0a1c206813707390b661268a9e8127028c04942a5923e23fcc22410d89d603c49fb855081270a941348dd9012659dc04982cf04d20a9425c809505d2068404082950a7a1a2c275814f021a0e0c0c7853502a604849d382e101660ce45f6832d09e21d345f5410d821a0252049c2a504d2376404a84b904d20a9416c80490342020414a84eb05fe0c1c0c7853502a604849d193a7014a024c10e827d111a22f424f4307a6c60e0217fc2d901e2222c433807b05b34d8c1a8421d829e0872152c0a3054a068413484b90ade0b6404a815f2bfe024413e8307045221ec44081a5116e231c4a882ff138a103a17fc2cf0c821b1488b866706ce0bfca4a91bb07ed0c1e209839f06710b66b3b81a104d2020414a84b9082661cc49e894311fa440488b87cf095e0aee3cd84eb029e08ac2a7859f0a3e14942cc818f07050a9613482a504f70684040827b05290a961348aef034209a404082950a7a129c3458095054a17c420387010f361afc16a82e102de33641c08221031e054ca53878731d90a9604a82a5009209a415d840f203e07c41ce42138c0200cc1258212857709a40d08081052a447480f827d050f1e6c32086bf0cce2504922828701e20e42152c269094e12e40d08081052a07e413dc53d061d07e61a8911d203e2bbc1548383012a07e419c42738c825a9a134c1a10099097603e843a849f12ac25b422d806609720b0c05d02c10886022837c843b00c4a2b420f8b6e083a09cc13904e50536390814c83eb11dc27e41d593c20752030c2e900c1076e174836e827b14dc09e41d38a6e55aa0e4d3a90039068e375801c832b1d443b1418d8ac246aa0aac4ef16e9053638b8dde822f129c60c402389b6008a07bcb392d3e2caa026c04d022e004a06dc77d0f85033eb4e91132499032610e93650441019606780f6809b019400980c90006013406d80e306a1013625384bd0099052e07380ed854a54e2026c0030d160d44245848506fe0b3c36580ed0c1e4d74a2d804d05c248d4116898f15b20254a13867d07ba5acc5d8838281db00d40e940dba18652ca064c2e9002a0194009818d25ee036c699935d0a7a0ecc27282ab0c1e129c16a8647006a05340a58fed06e20dcc3b286c70b6a03241c180ed02aa176c5fc40c9815214942a5891b123e23549228a3d141a032418397ae829700d4c72809481b74da49ae82ab0c1e0114242837f28b6036cc5192350d0e089c1ee8373012a15742d5828d02962f8a0c6c06500264bdc25381e3097a104a0c5d2ef06fd0196009806501a205fe29e81198d16141426a401189d6039c00841178d161354051c4772a7d019600982d901a2019408c9331088a0b549ae82ab0c1e0fa42d0853d094e1a2c0738137086a028c21b81551fda068c217826f0bb65a74aea40a3888a00c49ae853d01f601241f4847305da045c04a817f0a6e02cc26b80a3024e616c9ac8355068a102c07b8b91171e15e45b040a382e6062c0c680a3308221ec443972682ff4d74155860f0a7a05fcab2411987d2119416a92f7088a012425384eb01ce00c413d809e80cb0344345811905aa4cc4222804926621114257935d0556183c23982ed0a7a011438880fb032a019421a818f0a6a03b4c76809502fe1c4c27c80b31e965efa0bfd35d0a7a03ec155860f08e60bb4022939f1be2558c39f80690dee0c1c217826f0f2e336a032c03101ce12bc07880a9110a222c86588672bd6019404a823b12622b3419a411981a2119497b84450d7e0b5408c864108e60bb425384eb01ce00c4008809502fe063c085c535021505fe01880e705aa012435f864108ce14f42538491086a03c444688851116289c4a8940f23624c7443387990d321144227817f00ca185c127831e823311cc176851f0a4a10d40c784eb01ce00c402d8095021710543bf405b9042053c147893d1282441c922906e80231e6c0a7854f1236247c46a92450022030a028c4a709cd004e085801302c6014402d81191fa6142c0e4405b8216004c0b18f1b1e4a142c74280330496016a085c10b0026014408c81da83bb11dc9f9931f0995076e25c8fd3039334cc756410b82c6004c02880d11e36042c78e81c9114e3a120e4c1b905b9042e25c8e850496042c79386f903923cac363876508ee318488d8d26839311dcab4410b849618040ee87251e55004e0b181c903b6004c071805102c607240ed801302160aec08c8d331d7d042e80982bb26063b4a009c1f501a20aec1318013114e098c34589091e86168408585d9014e1f4423b8dbd04d2319a085c47718b5) (q (ReplayFast.packedGroup 6 0x49742fb810e83b310240f1843c80d30034005800500d23c72068c53d028e30f2038c5cd089100f655d81d9156d002e03880d1007a1a2c00581dc800313ac0a180e5280a000411341dd80862eac15c95730c160d920cfc4f7014d057e218925d0e920d9403c40d180e200f4345800b00862eac15c80b92ae61c9c98d4079886249743a4847d27564a44021807d04d61c441d980fb09e20acc102820d09b602d40b58079095626841a28b6f07265efa01ec1dd02be034429e81b9007a057c068853d00e2003400282cb0d1603cc07280b904c63a1c1228a48807b057c0ee8071000a07a4165810103363684744925d08fa182c01e95690ed219b412380a682bf0774038800d000a07a4255868b08ee36f460584f904c20b3c23b84ab1b7a057c9f984cb0b0212641708283033d0986ab484ab0202066c053831524ba1164079969d01ca213a0f4c68b00e2375c0f4422781ca44620f4c68b001a001403881dd01e612a423b8dbd18164fcc26599090dea07d42ef82930c1618143369357257e3e841a3835325fa4674225899683bb01c40ee925d08621d240f480d10a7a07ae60f84f083d3038c0f541dd83d201c425580050d1607720f4c005001a07ac03881e901a2138c11341e9801a03cc16584a703d23a4c748864101ca050c2758983208507a616581e906563bea113c32b072a13d20f5c071001a1a2c173822701a2001416581ea844f00140cd80710d1614f411384ab04c209ee92e84311b82184430480b484c316dc03882cb000a003476b80f301ca1afc08f422780e20b2c002868b1bae3a24c368ed483d7078c76b4071800a003434581eb059e02b434580f301ca01c20fcd74705ca07ce1aa91be83d70014165868b015a0d420f4c1470b6e05f4572990303d221fc8fe93f483d3129c0be83a715c9057e170898e817b05d405e4119895643d2050c01704fd01c61708a4c80d3078c7f04021827e0ebc8904005800a07e405081e905d2003400a802102320aac307935d241e1be41a0869300d2628cc64864f0aba09840678d9106960d5c0384119801a07a401081eb01e60e540af40218142001402282e9002a07e40f4802103e60034242827b0556183c9ae945b01e60394113813f1489001600281190141001605081f903d200840f9800d094e0dfc13d85b70c1e191c16a8005051a02547f680f301ca3e3a13dc1f903d207ac209416388ee13e40b140a1804202849b581f281af035c04c422981d616dc8ad41e980ba028412c800d0d1607a2103c87323fa02da050c20703e60084006868b050e028437c84a908ee13246de82e9002a020413f813f002e11c413d95830c164b5c9ab9115068e1dbc589817102d20abc22197fb13f5028614382070df212a423b84c90d1636f460596a105d2005401081f3001a137450480f303ea028414986050c164b5c9ab9115257e0d641a383532696116c00c8fa126f219d4c118313088e0574114817d0b1908a61148ea4852711dc2548c0b08b21174a2d855300323e82050c68b01ca3b1c76686c701410a1e1038021050e06e41bf95cd06710a1e010803503e6003434580ad01e60ce4072813f148a0a1c0ae850e850f00840f98229070509a604a848f2a4108a60ba858c840f00840f982e9001a1a2c00a820705ba12a423b8dbd01e60394114827f002e00642388269099209ecac1840131023b6c9ab8fa106b21604638853a84f7115c38896371a5e3172114c4dd04521d9413d8a5e840f0084182820684d31a2c37d82290b861d94134427f88ee55cc15b845c84f7444cb4e845884d3344c45142299e0623cc7664207882623cc19c411b80d2183c9ae82ab02365bdcc51855d06960d5c3ac875b1bf201c6223807083e707cc0fcd369004107ce0108081002607cc34581f90a7a02e20fcc1f300420204009800d03f2342437c8d6702363ad20fcc02103e600340fc81e31d7107e601080812d6a004a0f9c00d06be07cc01080812662004a0f9c00d081207ae0f18020839741dc0e1c095036716dc717822a83434e6c19f874d2aa90086165802082c74c9c952415f88ee295208fca5d00a329542638a58807b12ac543831480431a2c01080510a7a00f405cc32109a900f60108051007a17c4222403d8be200f49988464807b17c4006843d0b6e096401e868b0d7e11e4af88093012a0a9c0e5968a812702e411540518be20342010c02100a212e40d880930a7a0c22049c00d01e63a1c04986f9001a3a140a180e509d6357c0d884a70d160a847458477095236f427982071d2255a427c8e97304e1b1c4dd83148127003474280e509d63a1c079853d1d26024c74b86fb1d263a1c2698bb50c021c4498d8bc080a300840068051067211141af80e50b6e13ac06582a10129032e1af907706ee0e0a028c53d03721a2c0c4801308ca0c9401c82d52e7e22e49228ce900120142049c1430c821b043c98e371246247c51392452eba198c0f980c480430a5406881eb004201347628043223a03941568edf036649ac150404da99209aa010c0d10d1606241bf400d8342032c0068021011e09a2010c68b00420684009811f0a7a0b1a010c00d0042023c13f402182be01340d08163023e024c02181f90b420b5434582e1000612741318c350006098c24e808d05b2054c0e18021181907e619e88a70759057e0268003023e) (ReplayFast.packedGroup 6 0x6e0098009000a419c710819b0202002c00d843109ca640c8308ca92ae2058c16e401b802600243d18ed68013411c004800b0952004c23b80f3072a1374a8380051e0242c401785c326be2ea42e390aa8013004c005801b0012002c0098477025a03f404080f3072a05a45a940098026002c004801bace60014852843108fa16dc272990321562c342e6927721610026009800b002a01a408b804503da006c25684772ae604fc1ca827f09ca11bc02393e1001200bc99e87a310ce427c48b97f309ee429a004cef51b0e002208bc013001604fc00d84ad0de611dc264859f0102045c1ca80f316a602043d18ec9006e52cca72828910e221cc28f8b7f021f49148fe810e822f3bd401a933d1b6217ca034cea70f463eea00dc0051e021e8c85240138016006c2568013002a01a492e843108fa59cc0cd8117028e18240908c0b02a904860ba8dd30241051e00582dd00d1045eb39819b0862139423e80151b9204fc890802110e63e6c88097f324aa029c71b8f9880d3002c00d801300d205d408b81f70042374c76a91f91da5045e0058013003601a43798477095a13242cf80e5040e4482034c069027e07a474e4069822e1bcc034802120423a9208bc0f3010205a40e881e91d4616dcc3684eb01ca44845ac8ea510e617348808e371d55038e26580638dde177a00dc01300160b9c005800500c60394010811701c6067c0968175028e4d0c00d419fa75e067a08bc0051f3e503476c40e38042038c2558005022e04b40ba814726863b2c15181d908ee170c26e8f04828f12042164117a24221c44d2814681c700147e1940d1df9018e040800501e603940b48063018f3ef4a068ef680c7001409f85b7018e018c5ac80e330da21cc03684eb2202173408b41f7825a07a6017929c833f0014b408ea8828f001475498db1f25045e71b8fca80db001477e90a11f8603ac2db80628027002c009811724ba10c423e96730bee01b40908753014e1b4cc2b412189ca0394890802110e2416447f97f3033d01b6063806c822f004c173800a816f02ac08c406d8a7a3702009c00b002601b4005801526d6031c0728021016e1bcc3778ed51da6029c06785c707bd02de2568477224221cc8fe8871248a21d445e813f006a0114952845b0992184430484e50b3e030c0db80a5001e05cc08b8d7f016d045e2af87cc816f5efc148916680db0014063936b1dee04fc010801b9dfa11dc9528a090bee1af496f401380360084009800b01e6020403680b71d7e039408b40b784c603ac52490691b72171c4ae8a590b86029a036c0e50de603cc9b58477095a01fc264859f027e448443991fd036e06f40b9806d016e046450485cd0c7e3b1477c86d3287101b6040829105862e145a581710ac21d4c2e3806d171102de7798ec702ba07848f893bc80db204477f401381e6020400980e509d1004e005806d01ca1bcc25680f30b6e051c0ec81732c4a21cc88091fd10e2491403f8081006a13aca728ce90aa2147c052878d0932048400994f10ca64c6c5c0406d854602da00dc00b01ca03cc00d806d03c6057409f847716a5078e00290331dee0a8ca9c406d800a01b4040847705862dfa0ecd169010d06e6002813f28063bda06bc0d72071006e00280e501e601fc040853d0b6e051c0718873118247f40db817302fe14d408c8291310202ac230801b0f462c7c76580130c022e0a0bfc0051a663bf2055c711015505e600287a31df9038ea458ecb28da40ca004c13f006a03942db84eb29665394330886d10e221cc24090cf248a47f4880817919d206dc0de8551001207dc18d409b881e04fc01a80e50b6e52cca72887510e221cc244851f117a49148fe828903c233a40db93bb04f1002e04d800b000a4bdc071402784b257c4013823081c70ee420140c783da02de0a385b701ca4484275866110e647f488081bd036e08ac71b855106c20cc40bd91b681370c14005406382ea031c45080b68017002c031936b0825018e00a806326d60d42031c0e5010203cc4c0800526d60ef4242813f22422914439829123fa292c52082a707ba05c40b3948f25d6490c27c9230801703940798035001a018c209840f027e34ccc6d8a45281a038c005406381ca03cc0348339027e448430082a3148a21d44388a4b115e22f4922809b012a0f5c96f973f00c6511208bc2a307b1043e67480a50025038e431839d25620574134406981ca4bb2009c53d0b6e05c40db83cb2cc100362038351290a0cea005c3fb290a0cba002c00b00d20a54071810f001601a414a808100260b2c002800d07563424757410f801a0014165800b00d20a5404081e905d6078a034c069021e14f40dc4069801a002c165835f021e01a429e868b03b9043e034853d001a1a2c087815f021e002c00684090016001400683ab050a045c034410f82fe043a08bc53d02a23eb41f385f70a42439408b893c82ff003400582cb02fe0d7a087c00d00160b2c75c80051d5e0b3c1af8d6500d214f42538ead052e010c5d584a908ee09fc2fb846d21ca185449e88fd04e501a6005800d002601a408782051a120762102c10f00d200140058013001a34241d5410f80160b2c002800d1d5e038c742406980d2038c08741e99d5e3a141958eb883c710f41d5832b08110766071843c821f00340058f270d8a0b2c74281d9094e)))) (q (q (ReplayFast.packedGroup 6 0xd8c918401b80360eb2065c1652c3e4fec2b54097aaaa056ca3a97210b924fecaff92c480770024013819b022d0026013819b0002002400283111e8e00ec74480eb02423d0ca4785c712ba408405386bd0d42170c08f9611166631ac49c9294807700040138009062200147a384ad1b42066c080925d0862055430482dc804f000401380cb00fa044c294803b012e17c425585c72042039407996670932010c88e8c2f31020c2c07b8a5f0c66292204bc03b008637fc00283bd01d603cca06839902b6025c0e283228077001401d85f1298a3f9c884827d319a121c191809507320e140f080e501522592089c0cb004e000400281150be253140799401032e00140898a1f025204b4a01954b02ea3f0a096c0051dfa3b2c772817d07c904562f894c51fce079424383d50646025411783988197009c0008009013a001423498cd01e6001423498cd1d2a03ac2e384ab08ee2ea426e85c31ee502760028f6b01ca02748a68e94813b375c234404f8de64082013c0271642541c0138001008637fc04a804f2802050408a404f8002010c6ff809501ca03cc00a807d0a5212cc6549401061a0d741cb92552aaa013c61792c50aca02740ba838517462d945cf85030b0e2e8204ec3870f2a032a013c09d002a00040138304813b000400480e5013a3a4c23286f3006211949af90211ed1027600480e501e6000404e8015088a0bb4018940d2bbe26049af843510c60fa44548ca924aa55b469283250c020a2c642409d8012039407980010de6027423b8a09032e0b5c5b4409d8de600ac81084ad00fe14bc24c86550de606c423b84c91816249cab99583002e0114200846f322e0272015d639095a01fc29784990ca611dc60581551c9655cc22c9617008a1002005c7930da61d941ad400180120014005819b00020ffc82e8f41095a00ac031843108fa486c4ae8ca92a3e0b4c4978d290492580c6e0402b80160004769802b20b2048625d9088805700040058ed301d600247a0804307fe001482e905b020203cc0158bab08ee09fca7384b48057167c2e681ef023d000600580010055045e0ea91ae8037006c1a8402b80120c44203802b000a100c01cc1d5163500ae1a881cb02090006005802b0002001401c815f00c711f425690d700c6486a01cc43124ba1d24278871101f613942fb847d252209f49d58129033612ac543921b099a18fc2e6951f0d7a444c053803920ce184cb018765049234a201cc665234238da000c00b005600e476b80eb000a419c2db819b09d60ddc0008f9d20c2046465495df10ce47f448b90dd041e61140b984f3014e099c4b040d18da609b2065c765179100e600280f301ca00e4065800120c5032e0cd84ad014a580c039879b14c202ae3be822080730394079819b000a00e476c940d028613ac7cf8119036601cc0ac80ab16a900e64ae8039014d02960218bab175a55ca015c00b00123d14015925d08620404034c0fb0e220d0cab8404d8da6198a015ce89000a3d1c068940300723d0c4ae80a680170024005802b009a2c841fe404d800a0134b398f648057002c590800b08f6002400083e925ee0024015403989d6050c07280688057001423484b30b6e0c940728377086a01fc01c803f08f2015c8d69309046e13cc01580a519d2221c48a820e809b17c402640138f261d946948a2f0efa45b2005c0050016004c852950707f5004e00580090026119420980eb0b6e04c41ce9899012a052427595df10c6219c8fd888723fa154412880c504461e443cb879c8027002c009839501e617c40028a1f223a04a415680cb01ba3c0476486f3065a13ac1018b9b197a2ed2065c0dd143e04a42db803114aa296498684c310ce09748fe8a6104460e8c1da8a51149e0cdc10d4013801600242db8e9301d604c478a807f000a3dbc0799545023e050c275800110c6219c7b491fb23fa245c65481190aa24374111820f02e62044279826712c23dc2005c00b0012541c0094069b08a23dc71b4033806643fc125860110c622a4c384013800a004c04680691ec9023603e85f10086023488482ad02d6020608c80ab31025552034c5b70026001474a80eb01e6050c27593cd1e2e01fc08c80692bbe014408f886310ce1b4c8fd89171ee615441b485cd08725f22034c1430b6e3d4c0b8879b03fe2d7479c877b0441004e00280131eca3bdc850801b8086386ca014013800a16dc00985f1008602348848129055a006ca018ecb03fe3b9200dc5b7207207fc04c4013800a3dac60a8e9480170024009800b002a002400d837f088a16dc03e8ca901e6039406580950f3607fc19c82a9044201a200dc0eb003611d41fe807d195203cca0695df0712218cc4c8887115202541478081065e0aa41108b7f17121e541fc86f129e2114cab693268103180411e4069851e2e2200dc5b701d603cc52c8a55028613acaef85e314ae218c378845323f6297417a8a5a801700242ee800b003600041bf401b8092500c844812910fa269400d83fd012e43fc197401ba11221ec25285ad0a42268c9f5400b87d20fcc1ee85b701d6002c098838e802700141de8469076e16dc0758005001604c41cc400bb132070a004c0090026006c82d800520ce38840cd8101001601a421884e524aa418401a813f044d01a600480130036416c0058ed701d600bc9af91f920c1) (q (ReplayFast.packedGroup 6 0x4a8c8e682710f7e0f1c26b8c11024a11dc2f5842880c31f640ae852f0a7a0e6c3f78b2702461f341c683c3078e0f042258375037e03e45c38b5f17122e2c397817b11c500f6010801b0002001403080e5007a3f1c0ba847705ce03cc523957f032d00f67b7813f098200f421290b080c3018400080210036058c0974165806a0a740028fcb0f724fbc27280c3001e41c20b1c0e5000a408435e8163053a448401a83f510e249140b2817512c6252424484e527c50596c668ea882c7001478b940d319a3a52097c005003604ae0728001032e02f41748a4703f20b2454240f5800a026c0728f1702ea06d4450889f1126433c8ff920a81b3026c05e81b51142227c958930b1e2e2f747b540bd82ea05f47e1409b827e04ac78b40618042006c000800501ca018421284c11ee604fc0ae82e9148a614c0fc80f514d60dec20840618036000407282e914a607e432d403d82ba29c2010c01b000200142438021076e026c1c58094804300f4002801b090e0004010809500c2105c097839905d20b8406c403d800a006c000802100c2105c1748487012a0a6c16082c90079008603084170036000405e8021000a0e640ba961f0646121c072812b036a228445b836c8043001400d8487000202f4b0f8323052e00841d8864505924cd445a96b0817b001400d8469000a006c030841700020394890813f10e647f4aa781b5076205d4010839880c3001400d84870002018404a80bd07160eda05ec00100c20254002801b090e02f41cc812f825e05d420e80e5036a331c45040bd817a056c00d800100c2025420e82e901ca05045a881f901b30b2406c40bd8002018404a841d0179018600d800105d2001404d80610e060ec421286cf05c2094a04dc00500360edc04d94550731026e002801b00020edc04d82c905d20b840ac814314d5026e002801b090e16dc000823908d101863dc806101360594a15409b803600140108399090e0004234829d299a21d443688bd18fe41c2030c0210a7a1fcc002801b00020f5403085ad013500863dc815d2856001400d83d5004241dc234415f8d3e3e8205ec2e90179051e0b6918714e104c6ae58f66825b2aec5608d4d1591048690b891d040104161e18be0819b0ba414c820a817b0b040ed8aba81371fcc05e8197152220ec41a884110562a5c54c8a8915361cbc20e84191a2900ee03e84ad0075018e2568b1900c5011e03f9250804f2304b12401b800203940138105013604b400d85b7028613ac06680f314ae257403e84b308ee2eac3a484f109b2135c543846d2612029435680470b3a05cc18181208037026c096807d0036041425980270002033477a940d02623eea096c09b00360414259802701ca04b40a180f7028d04b62598f63027e04b40a3c0f3130229140b4813181420462096ce6b00d3497403484308137006c01380e500020fec2db8377073a01fc04d8465022e104c83b8049006202548b29600813713ac0a185b701ca539433094b30136148c43981ed23fa44042de81bd0f3a1542090c1b7037604a4aff8f84819b0ba423e895d1b82580c57f401b8036009c066410f853a21c4439810f1495028623b93f303321a7c23680a108e1033607b80e509c1006e082802701ca00041dc8121143e04a406685b709d60ddc00d809520ee580c1c182f900bf012401882432cfa017a066c2e9223a03cc4c08ca906fe50341c49077012a0af420e82210592294c5308a4d17c210141e880cd0752293a090c0010772009c09085b7050a0b2411c812d088904861bf812107f9041601383b901e6039408280e3895a4fcc23b80e2820b177452c85ad0b6e0fca07bd25d08621d240f5406b85922e3201dc5290b8e473407b4027804e0ee407980e50002260401d83b9020a03cc07281310a5e065c0358a4682630ee407980e51302009c25684990202009a07bd4010226495492595550e8601f4a4786531952171c29480cb12d603dc3e2411383324082082c0e50772009c08280f30226000403e948f01e60b2452686a32041044e0009401032e03941748a1f02ca291c08981751d4a026436b824d083a0a6c92b95de825b1b5c17e411f8dae047a082c027077203cc07280011302041401dd0210076523a082c3b90002009c07980e5020a065c523817502fa0b5c7528121827e045614e8224820b03944c084ad0a5e12641648a4d0d460452080d3f30d3e07d2013c027077203cc072800105d2260408084b3291e010c50f911d119a059404a82c9083a293452986af111247bcb144101804e0ee407980e528020412013c3b90002009c2098465027e0a0c112402780020ee40798027096614a40728101022b1b5c52e402780020394082852f004e104c23296790819009e25880e50202009a082c0bd032e291a080c0e51302126401dc6a30351009e03086db14b9006e20e977e801310943c9972e8003000401380090036001417b84028037000401380090076006c0cd948f0ca632a42598529020250041ae810502aa171caaa93ef01964b143a1896b01ef1bbc44491b30ede5d4a00dc027001200ec00080f72eb2065c07980e500360454089c17d0226174c210844916cd045676a940d1f35044e2d6817d16d503de013803b0012006c25680010056056c0cd810100e6024415e92eb01ee35bc0d58e1c81ef14bc24c865302aa) (ReplayFast.packedGroup 6 0xb40108009000205a40b387c1007a03cc072804700a212ac29493ef06ba260424c811328b501460048021007a001407280f300c1011e0028399281a0ef201ec021015900b650f80210012001404d80e5015a4f3a013c64d003a12b403e84990aaa0722010c00100375b8c00e40098002006c0218d730012009c01080e503ba00141db8095077a00c499e85b709d6050c431886723f6221c8fe8551018a0ed41114027a802006e0048021004e006c01e804701ca03cc00084772ad201fc08c84ab000a36f427c802d1b1634cc736402d9b7a13cc23b8c0b000a04fc327827f08864e7c00b802d2b061cfc23884e51a5e01442db946b10e221cc47f91fd2202145c0de8551101a34cc7824051a15231742e18050808f000400280e51d2a12ac002832108ee3ce402f93391e8d00f600280210012006c23483bd1a660eda00dc02723f20014010800901ca03cc23483bd009204fc522815d00360252013c021001200f401380011b7a642423b84a9181636f413f801708e2011c249853725f231c4ac183590e221882023c4a908ee36f413f801708e227a4605807f1f42194432798bb06b20d1c1a987f109fe067438984d703f6049c3b7958302e20f141e7866d108a177c264403d80020024010802708ee4e1c02386510952302c00280e501e602746de990928b6116cb548459002e035c17992470cea11c40be84fb16be159cc5d4027800a11a41de967907a9008600480ac80370a34ac440098002193400e807f095a126429793b901c5000600d800100420b1c013400180020ba4010800900da006c029805500de107407280f32042294c01e86fe80df0014772940d1f5501b600d8055000a04aa02ac0530042009c03e8009003600040ad8055087e093c07280f300da1074037814116a101be41b902080db001477280dd012209f4033c6d70749015602980270012008400082e901ca03cc02a841d0282056c5a884491b364a4c2e982f1035a2d645ab88330a0e2d6a02ac00500a6006c07280091dca453404c403d911220b4b0840278012008400d800105d2014c02a8067050602c48c3816d007a02dc2db8027083a29dc0368071028d019e02a800900360004033808080ab000402980090036001405880b5016e107402a90a504523c0202ac0010036002402980b1016a02dc20e8005069a0a0c043887323fa015403785b707ea3bda037c34d010e21cc8fe887511d206f4b8780eb02e601bc77b4055800a01540de970f01d605f477e40b7800a41ec3d18ee4816b000417480530012006c0028f6f1eca3a547a985b70f3603acb00841d05360524096972f11420b1427289e50bee4932058c02123f2019c000801b0012014c0588145083a0a0c002808710e647f413285ad07ea3bf2058c283000a0fd477240678002014c0048021003600147b78e951ea603ac20e829b01623dac81086bd00cd02c607585ad02fa42249ed81ba810300147b78f651e2e3d4c2db812080df1e6cbb098ee80a7008400d82e6807f3bdc02f9032807b00147b28ef7016a0fd2004c03d001200fc010801b000200140728053095601bc04080c70b6e515408f8fc6810301f413d406f804200f40048053095600fc03e801b04f603ca029c0050036039401f8197017a6194a8d8020807f006c00282db02d2008407293cf007e014c23e8b5280a712ac16d8169279e470492e843108fa1d2407d834f09e2135c2ce85950b9a07cc3f5403f8036001416d8169032e02f45324009807a008400d807f007e0024b2080808013014c01f803d0042006c000800501ca0bbc058841700de4f3c1eb8a4b016a16dc2758a59037a173445092b129663dbc0048f72816b429414e8f648163001400d803d05de0394029803f0a6a0084000806f279e294c21280b10b6e29642e68f051ee642c4018810f28d902c68528f65022a3bda029c03f003603cc03f803d00a60082037c07f00a702dc218403f807a006c000803f02b259049d580e501e60ba4170800500a6050c1648b4c80a70ba417090a11dee0b2481984a5009226cc9c2403f800a006c01e805500020394029806f07b60f4c1e283d7007e29645308a4f14a2292c2ef882f0e6e1fcc18b8a62807f014c03783c5003600f403f802101e6353c1dd80b101a6049c92e8431007e12343a490c9016901be000801b004200f4037805301ca00141cd8a53084a106406c80fb01ea03e4523817d1ed605e485040f981fa0444a408a5114c61ddc35c949881eb11f452a40d981ca00142188a5709d642840dc8f6480df014c002801b007a000402a807f00420ba407981f907764974218847d0e921c44278853709b6049c1e79359016a01bc2ef8b0c80df01bc2628b0c80df517403740558b5a16dc8504053800a006c01e82ef01ca4f3ca0e803d0042014c92e84310e920ecc38884f109b607ea029d41d00fe2dbc1dd925d086211f401f8749076613c426d882700aa0e340ce8d1f25b2014c1088d48807b008401e801b00020ba417b4061832e02f4523403d80c200f420b80210036001407280d91f8e335c8fc90aa81b3001400d80610136039401e84170042000406c80f5261621d44388873117a49148fe81b52a9e05d40b24061807a008400d800105d20014297815d09821f64835984f01f2039403040f989820574297963900fe12ac2e38119087e))) (q (q (ReplayFast.packedGroup 6 0x8d44914057852e082200fc01d0012007c02b8f6080b30a14b0640579e861b5c000847708aa647c7488f6d00920934073807b0eca08b44348f3500a3216494192a4803f0074004801e80433714009401f800200840288477003e647c0988055ad3a444cac1401f800217542568477181602fc0cc80130ea6007c1318031252e1294a858c5b030616ac78c401f833211dc3a984ad1816011495286092ae613b40aa801f14564c5c238846f0b56144c35390b500d6029a028c0011d1e17547448d5b1abe11dc3a98e970b561d9401b8e8704c618041228c79222631d201bc4770ea612b402292a5019e1824ab98a3502a90086256847d244a36b4034401d801200041f4831100061114024801d18860ff200ec0090002000c222847307d200842eb801c804311cc0008003053200da004c0010042014402a84ad0de659cc4af84cf30da34cc0048efe80ab01540108051004e34cc1ee4055804261b402840098eca1e4c369853d09d6002407d969d2a3e3542028d50700420fa401380510889014e15285a480a3039c27580310092168429084a508d6191403d946510c621844338185030e47ec46c90cf122e1524228844f013e14743c782d1032900f6300824b051626b2010d507004200f4013818a807b0084977803c809f01240738301000246440768094807b0ba400a803d004e0a44026c3dd009a498c1c1404d86e61d94000852f02ae56c403f803506e61b4c24284b125ce004c493863f0ca6608c4a2878d2cbe0a4404a91932c2e215409e82f1079a071c5c380bb196100f600085d70de21104be582e9002a009c1ee803d1bda0e0a01ec5d70962004a010d50707fa009c222802100920fa421784a505da0004174801501ce00c4068832525d651940b98183086a01fc2978103298100de21786d304de111402483e90b56039c0688037064a033c69f4037888a10bc369826f00920bb400080d1064a01140678a3b178a07340e384b1183a249c0c18461046610d499394c109be2152010c3e9004e111400085d705d2005400ec4a505da0004073803128ca060c2588435002701fca3b93910ca60552004cd392cbe34da000c005001200040098463003a3ca401081dc803b000400480050039004e00080050012402c01e8ebb006e004c7f1403780020024002803700860084231808d0be2096a01ec0050002002423180371be6008403c4037800a00040048f29003b0fb475d8009000200140108d332001002600496e30039002600e8009004200f400cc199175611dcb608749008601f425684f104fe13640af846c802f1b5c1bc40138eea019a004c01d08ee12b4010800908ba005c00c846f08e2435c34f84992ac2038a004c037003a11dc2568021000217dc0268547007a1af437786f32226004c15f80e3095a0284c76816903a2272c004404d803a00840228611007a0664071957308ee12b4278827f014211bc00f8a86807b007423b90d7003900de1dc802100023c8c75a8fff006e4bb2009d1131e4e004c795403ba87a250a01bc0e71d6900b63c9804c803b000400e8409006e0eac36b82c90eea00b417e835e805b007401c802c806f0004016802107420074204911d0be20ab419980950c02417a016c00100420e8421e83b91a660d7a015c6d303cd009e258805708f24bdc0c0846f1f5a100485a402180020084002802d08c50086010807d004e523c3298ca91b26000401b8de7083600ac92a80e700ba03ccaaa8529012e032c16680952ee6376a01bc04f007500ae03e8d930055009e013802d856a0082013c0270002039c01883e7094a008402188cd034d009e010802d004e287a016c021000200b40318d651ace03cc256804300fa11dc5d595730ea6444c2768155124e14242f680de805b008403e80010057045c1af402180020084002802b23f2118a015c00500020084794802d1fc6401c0158ebb005e09340bb402d80420004002900700020084002802b1d763ca4017846308ee12a46de80e709ba13cc986900f10ce245c5df402b800a000401082e708c5008601b8021077200ac0168477043100de01083b9005600f4016c00106be47e4000835f095a00dc75c864d03464e44961802c806f000475b84a504ea3aba015c037003a43f4015403780a200dc010802f00b2021455f808280a300dc010802f005612cc29482e9002a01fc01e85c7239a4954951812925c100de01584b300020ee483c835e80570ba400a8021077200dc015804780920c02015c3b9000200f407984ad27221934329807f08ee00ac3a98c0b02aa560cab99113008a0b0c2a38ca6807b0084000801d09362dea01bc00106be3adc379803d059a065c0238eb9023625547568eb1006e0a7c11f4047807a3354000835f0de611dc3a98c170da63af201ec00106be12b46b382e9002a01fc9c886530c9a00d40aa8eb905224b6c43a8a2706be12b49c8864d1d7218fc23b802b2b061d4c75885f71d7a1e54334402d832e3adc7578ebd19aa1b8454a4021800210f48fc800100420ee40cb8f2519aa10f4742847701e6039c5b44021800210f4256807f1b2e36649c8865302aa193432a802127de4a8c0ae802d0dde4b14ac1402d8002408421e4021800210f4256810127210026077900c800300240008021005a00f402381dd00120084016803d008e00049b182f6805b) (ReplayFast.packedGroup 6 0x25401880e709d60b2436b805a804717c4ad7807d195212cc0a9818f1bca14d464391cf163e0e4c05993271a4a2274011401f800256bc04a804900ba0004073801f005e0e2200fc09500fa32a40218153031e4c94643911d163e007c1fc8393020a00a420f834500ca2e92008c001001256bc003807d0966005400880ab00560004ad785f1012a1e6c03e8ca9203e0e5c8fb8380805717c41ff400d801a0024003800105d2000c0158095090a122c0e0837f0dae053c14d800105d2000c04988210b6a24f41b98025264a0e0a015c00105d2000cad78339093a1b5c18e402585925ec2008d61f009500360048001001a2bbc0038a1f0be2025489784b304ba0fc400f80e900fa045c19c4007804a001c008802b004a001c0088033006a1294024805d093a0162019c04900660cea008c02d004a001c02480092c06025400883f3075a13ac01a916f04ed00d635e86db011100462528009000e0094b018095005a00442528049049a1b5c02c401187fe14840188010805f0e1409a8a0b23da1204c41402d803a0022015c33d2d0a0eb2008c64500210096004800115de447415481a1143e025480f912f00fa12c412b825d05f611040e79151003e2cc2010c3890f36084a00fc7950f360fe2003c0090002002c1ee84a5003a0dfc290901f0706008400686d7003e127419c82970c02001ca08401f894a008400f800c8043010cad9816f0129007eb0180951042085449e401da25e0002005c0390013002400580a30001004e87c80008017002c23280010026000c209801d0016000400980030826119400482b1008d004e0058465003e0fec6998012803f002c23f8465001212cc00085cb0042011c009c1fd0825002e0048013003e00ac012802d05320d241ff800b014d00b60009325008d0096009801f004a00ae18880278dae0a141d2401f802601240008009003e009c18080090a6a12cc000818f239e004c00f805d290a064c015814b012900ae0c782e9002a042a013c3fd004e10bc3c985b5005610d41fe8491021900ae2da86d305da0ba400a80e709d60344c228325122a191404981a5012a087c016402787fa110437885d1264a1f7c21a80d5012a090490a828f02de19542998a11112e256a012c0130002002425985290b9647340108046803f004c00080090092007c25985290b9647340108300803f017401880e7007a0c949758045096614a42e591cd004210d47f582e9002a007c217826f185e009404a913b143a03fa012c045185e12cc29485cb239a0ba400a8437020e49542768497262e28e4510802508a606ba00fc4b30a52172c8e6802105d2005446f84410de221441f88095228a03fc0eb8d23070a26d2009c00909660004009801f0006003414e86d7004e0dfc015838300ea021c4388873248a4404a6a83730fbe53541b985d10a4a00d427580a912c60aec0618173012a0384bd0402ba64a06441b940278dae0a7400082b1070600d4985813310ea21b432282c925be22f4a1c91a52f6241ccadd85f706721e3404a81df04760114bab8900803f000400480130056007c017802703fa0a441c1807502760dca017c02b003e0fc40fe878d05220dfc1c180750a4a097a015c4b30a52172c8e681fd00420a441c18645006a108c43a886d117a432c01583730da646944a2878d2d8a0252015c8df11ea02540b98138804f07f41bf401fa64a07f4148837f06e613ac0154013888a07f40014009803e00240138f6900260124000805d08ee541cc8f9061215a015412687650dc24724631886900a2098a013c013003e00240008477323e015401384770002647c02a802f1a66572c853402f800211dcc8f8055095a302c2ea80212b962dcc7e44027ab963dc2009c01f00121194009801d9a660fea009c4b1005e10342528e5908fe000400e840f04960424a85807f0a5e055c009939102e6249cad8856b0ca60bc40e9961727f6063200ec4a5003a2dcc1ce401da5d612c472c847f000201fc2978157272205348af8653003a039c26f811d03f5007e0048001004e007c77d847d12be49dc856401f8012009ca838001009a000400f84771b0a3b5cc8f8f030b561d9401b986d1de900de23b991f00aa007c2ea803729e6098c63c404d803e3a4a013c0090002104c0138002803b4bac42a872a801b000c1a840098002002400f801d001a013402b8477323e01841a4829d1dfe1b5c0318ec7009e4dca031c0452ae613940f340618002007c0268057053a2dec23b84b11816007c77985d50dae008403a864525be50e42fb92a51d8d015e1a483dc809b000400f8ed5075a521423b9015323e033c026404fa18a015a006c00d009e1294004801d04ea018201bc4b108ee302c2ea803680c3015423b804dab96029a006c04f0002002400f801d053202240068009009e0a6404485ab0002007c00e829d0db602bc0268161019e0332026c48b0099003614c800d008a0c9a027c00112be1294004801d30da000400f827507fe013c1a8401f80064f7c07b401d801201847a1801f0a7a0074256800108ee03dcc8f8e911eda01243b2879300ce018c79a406780ae439c4f14061803e14f400e84ad0012000423b991f01ee01841f1853d014e1cb43b2806304c64a5c632965f18c5018e06792a5262e34a430880da80c316842908e891d2e1b5c3c984eb0a92)) (q (ReplayFast.packedGroup 5 0x40038003015a43e477b400d80ba001c002905d01ce00fa001c005000e000c1de800b01ce00349b18403002e0034047800a801b001c002800d076e000c1de8d3308d10036003800500060ef4073800d0806005c002800700060ef4006840301ce0124213800b0a0220a4234400d8016001c0028003077a039c018804908be109c000912f08d200341918217012a0304445886731b50036022860f26ba483c15592eb0632516c0648687089a1ea49164003800a001c00580010006117c21382548017002c00080a30019002e0038005002a0edc008804900160e6486f80f08017003c0054011801a002c0218007000200148ee815107790036003800b001a010c008400d802a001c00283b707aa00340058001026e407c1cc401780be0c8a00ac01d001500360058005000e010c0c480110779002e005800101460014003800d21563dbc00a986d21490056009800a801b000400680a300150036006800b001200540738017000e000487c80b903c5005e003986d02fd00560008007000a3bf487c80b91dee0b7c765401189aa096a006c0070012001474a800d004e3d1a006c007000a002c00080091d2a039c87c8f65001a028c7b5400d89d6001c002805321d23dca005c005000e11a400483bd25de121a004c0ad000f006c0008009000e44bc00c93f2800f001c01683fb00120004005841300920034207800f073a4474577827d25960252007d01f00010036003800b0826002401683fb000217c4b018407012a053c006840d00460e7407882c905021282006c00b000e00242f8840700ee104a003c009001a0004003912f0149003600380090002257c256807d0be20104894904b2c06472c8ee827d02521f24b2780cf001a005400f8aa70002004472098d50d7a208449e910720e2003c4108941248a13ac049821d0b6a3aaa008c64509d6005c36d8010802f3f1429085a1002d007e25f87930db616d401d9228802b029c03985b50da6024a006c7c9025200040068015003e3904c6a86bd00420b2401282fd1df100861d28ea2803f04a400f8021004b0e1401288e506d50086851818301520e149f4927b23d9007e7df8fb90f2a107c2d587651a221f4c6a24015800212fc7d286db059202a43ab809931aa0bf476f400d8f9201cc12482d3001a3402008c5b5012500361c28f98800f0024008800121e200240008007003e0054025801100fa32a400680490052007c0008009001a004480f8007009601f46548095072e0084553913908650086010839080530254197901f072e022c1c4401f80122bbc0004011801201f4003800d09660004ad78011225e02ac00f80012b5e) (ReplayFast.packedGroup 3 0x3c00680090092000c00580070002001423b84a9270e004402a801300ba098c9649069229242a2009c013000500260078009000a001c76c800d0016000c000847709524e1c7658dc30022508c78240118dea1764264400f80065ef4005400d801e012402e800b000e0004002800d26c6010c0478aef2396098c170801105920b62008d01900e607c47cf400d801a0014003800f0a7a000c00597bd1e8e017423b80b915190036007800b000200449b1912f011e0032008c003000e000400290f91ec9003e007853d000a001c00180091b160ae474a400f800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43043 : (runProg 6 (evenMask 217) (s43043,get4 s43043 0) p43043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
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
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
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
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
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
  intro h7 h8 h10 h21 h36 h38 h44 h52 h71 h72 h74 h85 h98 h99 h102 h108 h116
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s43043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3271,Z7477,(R u1 Z3 1)⟩,⟨Z913,Z4358,Z913,Z913⟩,⟨(R u27 Z1572 27),Z5187,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2554 52),Z6378,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨Z247,Z3388,Z7725,Z247⟩,⟨(R u21 Z1097 21),(R (R Z4768 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1879 37),Z5404,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2800 u102 102),Z6712,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z622,Z3670,Z622,Z622⟩,⟨(R Z1227 u8 8),(R (R Z4852 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2224 44),Z5705,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z2908 u116 116),Z6881,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u7 Z738 7),(R (R Z3974 u8 8) u72 72),(R u7 Z738 7),(R u7 Z738 7)⟩,⟨Z1446,Z4957,Z1446,Z1446⟩,⟨Z2409,Z6010,Z2409,Z2409⟩,⟨(R u121 Z3142 121),Z7304,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3292,Z7519,(R u65 Z25 65)⟩,⟨Z934,Z4538,Z934,Z934⟩,⟨Z1622,Z5316,Z1622,Z1622⟩,⟨(R Z2642 u116 116),Z6484,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3470,Z7835,(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1113,(R (R Z4786 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5452,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2834,Z6771,Z2834,Z2834⟩⟩,⟨⟨Z666,Z3746,Z666,Z666⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4874 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2278 37),(R Z5776 u36 36),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2940 121),Z6938,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z777,(R (R Z4022 u8 8) u72 72),Z777,Z777⟩,⟨Z1503,Z4994,Z1503,Z1503⟩,⟨(R u44 Z2436 44),Z6056,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3182,Z7342,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3310,Z7566,(R u65 Z67 65)⟩,⟨Z995,Z4726,Z995,Z995⟩,⟨Z1652,(R Z5342 u36 36),Z1652,Z1652⟩,⟨(R u37 Z2703 37),Z6516,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u10 Z480 10),Z3545,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1145 u85 85),(R (R Z4806 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5519,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2861,Z6795,Z2861,Z2861⟩⟩,⟨⟨(R u10 Z683 10),Z3813,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1377 27),(R (R Z4899 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z5848,Z2341,Z2341⟩,⟨(R u121 Z2976 121),Z6976,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z806,Z4123,Z806,Z806⟩,⟨Z1527,Z5043,Z1527,Z1527⟩,⟨(R u44 Z2453 44),Z6234,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3204,Z7389,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3351,Z7679,(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1037 u116 116),(R (R Z4749 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5378 u36 36),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2771,Z6626,Z2771,Z2771⟩⟩,⟨⟨Z565,Z3595,Z565,Z565⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R Z4826 u8 8) u72 72),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u121 Z2109 121),Z5601,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u52 Z2877 52),Z6834,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z712,Z3861,Z712,Z712⟩,⟨(R u27 Z1395 27),Z4923,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2371,Z5966,Z2371,Z2371⟩,⟨Z3052,Z7022,Z3052,Z3052⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4226,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1545,Z5093,Z1545,Z1545⟩,⟨(R Z2486 u108 108),Z6294,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3246,Z7431,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3275,Z7482,(R u1 Z9 1)⟩,⟨Z920,Z4406,Z920,Z920⟩,⟨(R u91 Z1586 91),Z5191,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u98 Z2577 98),Z6394,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3415,Z7732,(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1101 21),(R (R Z4773 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1885 37),Z5412,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2805 u102 102),Z6719,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z640 u5 5),Z3692,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1236,(R (R Z4857 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u44 Z2230 44),Z5737,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2915 57),Z6918,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z747,(R (R Z3986 u8 8) u72 72),Z747,Z747⟩,⟨(R u21 Z1467 21),Z4964,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2418,Z6020,Z2418,Z2418⟩,⟨(R u121 Z3150 121),Z7309,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3297,Z7541,(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z4550,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1629,Z5322,Z1629,Z1629⟩,⟨(R u52 Z2652 52),Z6488,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3489,Z7842,(R u10 (R u1 Z411 1) 10)⟩,⟨Z1133,(R (R Z4790 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u101 (R u99 Z1985 99) 101),(R Z5467 u36 36),(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,⟨Z2840,Z6777,Z2840,Z2840⟩⟩,⟨⟨Z671,Z3752,Z671,Z671⟩,⟨Z1307,(R (R Z4882 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u101 Z2304 101),(R Z5786 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2944 121),Z6944,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z783,(R (R Z4038 u8 8) u72 72),Z783,Z783⟩,⟨Z1507,(R Z5014 u36 36),Z1507,Z1507⟩,⟨(R u44 Z2440 44),Z6071,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3192,Z7350,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3314,Z7640,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z1004 52),(R (R Z4735 u8 8) u72 72),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1656,(R Z5353 u36 36),Z1656,Z1656⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6530,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u10 Z484 10),Z3551,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u21 (R u7 Z1151 7) 21),(R (R Z4811 u8 8) u72 72),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R Z2058 u102 102),(R Z5545 u36 36),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u52 Z2865 52),Z6803,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z687,Z3818,Z687,Z687⟩,⟨(R u91 Z1381 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),Z5853,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2980 121),Z6981,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z813,Z4146,Z813,Z813⟩,⟨Z1533,Z5054,Z1533,Z1533⟩,⟨Z2464,Z6248,Z2464,Z2464⟩,⟨Z3208,Z7396,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z176,Z3357,Z7686,Z176⟩,⟨(R Z1041 u116 116),(R (R Z4753 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u99 Z1801 99),Z5382,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R Z2778 u38 38),Z6655,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u44 (R u10 Z581 10) 44),Z3603,(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨Z1201,(R (R Z4832 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u44 (R u10 Z2121 10) 44),Z5647,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨Z2887,Z6857,Z2887,Z2887⟩⟩,⟨⟨(R Z719 u74 74),Z3874,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1400 27),(R Z4927 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2379 u102 102),Z5974,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7028,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z872 65),Z4246,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1549,Z5100,Z1549,Z1549⟩,⟨(R u121 Z2516 121),Z6320,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3258,Z7438,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3279,Z7504,(R u1 Z16 1)⟩,⟨Z925,(R Z4430 u36 36),Z925,Z925⟩,⟨(R u91 Z1596 91),Z5199,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u98 Z2587 98),Z6461,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3441,Z7807,(R (R Z297 u72 72) u102 102)⟩,⟨(R u21 Z1105 21),(R (R Z4777 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1897 101),Z5420,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2813,Z6726,Z2813,Z2813⟩⟩,⟨⟨Z647,Z3718,Z647,Z647⟩,⟨(R Z1248 u72 72),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2239 44),Z5750,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2932 121),Z6926,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z757,(R (R Z3998 u8 8) u72 72),Z757,Z757⟩,⟨(R Z1494 u85 85),Z4978,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2427,Z6028,Z2427,Z2427⟩,⟨Z3168,Z7317,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3302,Z7554,(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z970 91),(R Z4587 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1640,Z5327,Z1640,Z1640⟩,⟨(R u52 Z2660 52),Z6492,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3496,Z7852,(R u65 Z443 65)⟩,⟨Z1137,(R (R Z4795 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 (R u99 Z1996 99) 101),Z5478,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨Z2853,Z6782,Z2853,Z2853⟩⟩,⟨⟨Z675,Z3763,Z675,Z675⟩,⟨Z1329,(R (R Z4887 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u101 Z2313 101),Z5793,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2950 57),Z6951,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z793,Z4054,Z793,Z793⟩,⟨Z1511,Z5022,Z1511,Z1511⟩,⟨Z2444,Z6082,Z2444,Z2444⟩,⟨Z3196,Z7372,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,Z7662,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1016,(R (R Z4739 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5366,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2734 101),Z6609,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3570,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R (R Z2063 u72 72) u102 102),Z5572,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2869,Z6821,Z2869,Z2869⟩⟩,⟨⟨Z691,Z3824,Z691,Z691⟩,⟨(R u91 Z1385 91),Z4910,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2355 u38 38),Z5869,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6989,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z822,Z4182,Z822,Z822⟩,⟨Z1537,Z5076,Z1537,Z1537⟩,⟨Z2471,Z6270,Z2471,Z2471⟩,⟨Z3219,Z7403,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3375,Z7709,(R Z188 u72 72)⟩,⟨(R u21 Z1060 21),(R (R Z4757 u8 8) u72 72),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5390,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2783,Z6672,Z2783,Z2783⟩⟩,⟨⟨(R Z612 u74 74),Z3616,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1208,(R (R Z4838 u8 8) u72 72),Z1208,Z1208⟩,⟨(R (R Z2166 u74 74) u108 108),Z5656,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2894,Z6862,Z2894,Z2894⟩⟩,⟨⟨(R Z723 u74 74),Z3880,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1423 91),Z4941,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2388,Z5985,Z2388,Z2388⟩,⟨(R (R Z3103 u108 108) u116 116),Z7035,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z898,(R Z4275 u36 36),Z898,Z898⟩,⟨(R u27 Z1554 27),(R Z5153 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),Z6340,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3263,Z7443,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3283,Z7510,(R u65 Z20 65)⟩,⟨Z930,Z4498,Z930,Z930⟩,⟨Z1614,Z5282,Z1614,Z1614⟩,⟨(R Z2620 u35 35),Z6470,(R Z2620 u35 35),(R Z2620 u35 35)⟩⟩,⟨⟨(R u7 Z320 7),Z3447,Z7815,(R u7 Z320 7)⟩,⟨Z1109,(R (R Z4782 u8 8) u72 72),Z1109,Z1109⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5431,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2829,Z6764,Z2829,Z2829⟩⟩,⟨⟨Z654,Z3729,Z654,Z654⟩,⟨(R Z1252 u72 72),(R (R Z4869 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z5770 u36 36),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2936 121),Z6931,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z773,(R (R Z4007 u8 8) u72 72),Z773,Z773⟩,⟨(R Z1499 u85 85),Z4982,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,Z6044,Z2432,Z2432⟩,⟨Z3175,Z7337,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3306,Z7559,(R u10 (R u1 Z43 1) 10)⟩,⟨(R u91 Z980 91),Z4670,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1647,Z5335,Z1647,Z1647⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6504,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩⟩,⟨⟨(R u10 Z471 10),Z3521,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1141,(R (R Z4801 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5492,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2857,Z6790,Z2857,Z2857⟩⟩,⟨⟨Z679,Z3799,Z679,Z679⟩,⟨Z1355,(R (R Z4891 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u101 Z2322 101),Z5812,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2956 57),Z6957,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4082 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1515,Z5029,Z1515,Z1515⟩,⟨Z2449,Z6094,Z2449,Z2449⟩,⟨Z3200,Z7383,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3326,Z7673,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1027,(R (R Z4744 u8 8) u72 72),Z1027,Z1027⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5372,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2753,Z6618,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z554 91),Z3578,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1181,(R (R Z4822 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u121 Z2096 121),Z5582,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2873,Z6827,Z2873,Z2873⟩⟩,⟨⟨Z705,Z3835,Z705,Z705⟩,⟨(R u91 Z1390 91),Z4914,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2362,Z5953,Z2362,Z2362⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7011,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4206,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1541,Z5085,Z1541,Z1541⟩,⟨Z2481,Z6282,Z2481,Z2481⟩,⟨Z3236,Z7409,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3382,Z7720,(R Z192 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4762 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u99 (R u98 Z1848 98) 99),Z5400,(R u99 (R u98 Z1848 98) 99),(R u99 (R u98 Z1848 98) 99)⟩,⟨Z2790,Z6702,Z2790,Z2790⟩⟩,⟨⟨(R Z616 u108 108),Z3663,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1219,(R (R Z4845 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u99 Z2207 99),Z5689,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨Z2901,Z6873,Z2901,Z2901⟩⟩,⟨⟨(R u7 Z729 7),Z3886,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u91 Z1427 91),Z4949,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,Z5999,Z2401,Z2401⟩,⟨(R u121 Z3132 121),Z7296,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z907,Z4326,Z907,Z907⟩,⟨(R u27 Z1565 27),Z5175,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2542 52),Z6348,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3267,Z7466,Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3272,Z7478,(R u1 Z5 1)⟩,⟨Z914,Z4359,Z914,Z914⟩,⟨(R u91 Z1580 91),Z5188,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2556 52),Z6380,(R u52 Z2556 52),(R u52 Z2556 52)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3390,Z7726,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1098 21),(R (R Z4769 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1880 37),Z5405,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2802 u102 102),Z6715,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z628,Z3689,Z628,Z628⟩,⟨Z1231,(R (R Z4853 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u44 Z2226 44),Z5734,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2909,Z6882,Z2909,Z2909⟩⟩,⟨⟨(R u7 Z739 7),(R (R Z3975 u8 8) u72 72),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1447,Z4960,Z1447,Z1447⟩,⟨Z2412,Z6012,Z2412,Z2412⟩,⟨(R u121 Z3143 121),Z7305,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3293,Z7520,(R u65 Z26 65)⟩,⟨Z935,Z4539,Z935,Z935⟩,⟨Z1624,(R Z5317 u36 36),Z1624,Z1624⟩,⟨(R u52 Z2648 52),Z6485,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3472,Z7836,(R u7 (R Z326 u5 5) 7)⟩,⟨Z1114,(R (R Z4787 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u37 Z1972 37),Z5457,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2836,Z6773,Z2836,Z2836⟩⟩,⟨⟨Z668,Z3747,Z668,Z668⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4876 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2284 37),(R Z5779 u36 36),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2941 121),Z6940,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z778,(R (R Z4023 u8 8) u72 72),Z778,Z778⟩,⟨Z1504,Z4999,Z1504,Z1504⟩,⟨Z2437,Z6058,Z2437,Z2437⟩,⟨Z3184,Z7345,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3311,Z7635,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1001,Z4730,Z1001,Z1001⟩,⟨Z1653,Z5346,Z1653,Z1653⟩,⟨(R u37 Z2708 37),Z6522,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u10 Z481 10),Z3546,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1146 u85 85),(R (R Z4807 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2042,Z5530,Z2042,Z2042⟩,⟨Z2862,Z6798,Z2862,Z2862⟩⟩,⟨⟨(R u10 Z684 10),Z3814,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1378 91),(R (R Z4900 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,Z5849,Z2342,Z2342⟩,⟨(R u121 Z2977 121),Z6977,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z807,Z4131,Z807,Z807⟩,⟨Z1528,Z5046,Z1528,Z1528⟩,⟨(R u44 Z2454 44),Z6236,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3205,Z7390,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3352,Z7680,(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1038 u116 116),(R (R Z4750 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u99 Z1797 99),(R Z5379 u36 36),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2774 u38 38),Z6628,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u10 Z576 10),Z3596,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z4827 u8 8) u72 72),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R Z2112 u97 97),Z5604,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u52 Z2878 52),Z6836,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z713,Z3866,Z713,Z713⟩,⟨(R u27 Z1396 27),Z4924,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2374,Z5968,Z2374,Z2374⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7024,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4227,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1546,Z5095,Z1546,Z1546⟩,⟨(R Z2487 u108 108),Z6302,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3247,Z7432,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3276,Z7486,(R u1 Z10 1)⟩,⟨Z921,Z4407,Z921,Z921⟩,⟨(R u91 Z1590 91),Z5192,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2584 98),Z6398,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R Z294 u72 72),Z3417,Z7803,(R Z294 u72 72)⟩,⟨(R u21 Z1102 21),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5413,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2806,Z6720,Z2806,Z2806⟩⟩,⟨⟨(R Z642 u5 5),Z3694,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1240,(R (R Z4858 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u44 Z2233 44),Z5747,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2929 57),Z6920,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z751,(R (R Z3987 u8 8) u72 72),Z751,Z751⟩,⟨Z1470,Z4965,Z1470,Z1470⟩,⟨Z2420,Z6022,Z2420,Z2420⟩,⟨Z3155,Z7312,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3298,Z7543,(R (R u65 Z34 65) u97 97)⟩,⟨Z959,(R Z4562 u36 36),Z959,Z959⟩,⟨Z1630,Z5323,Z1630,Z1630⟩,⟨(R u52 Z2654 52),Z6489,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3491,Z7846,(R u10 (R u1 Z415 1) 10)⟩,⟨Z1134,(R (R Z4792 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1986 101),(R Z5469 u36 36),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2841,Z6778,Z2841,Z2841⟩⟩,⟨⟨(R u10 Z672 10),Z3754,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1318,(R (R Z4883 u8 8) u72 72),Z1318,Z1318⟩,⟨(R u101 Z2307 101),(R Z5787 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2945 121),Z6945,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z784,(R (R Z4042 u8 8) u72 72),Z784,Z784⟩,⟨Z1508,(R Z5016 u36 36),Z1508,Z1508⟩,⟨(R u44 Z2441 44),Z6072,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3193,Z7351,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3315,Z7641,(R u1 Z90 1)⟩,⟨(R u52 Z1005 52),(R (R Z4736 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1657,Z5354,Z1657,Z1657⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6532,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u10 Z485 10),Z3563,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u21 Z1152 21),(R (R Z4813 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2059 u72 72) u102 102),(R Z5546 u36 36),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R u52 Z2866 52),Z6804,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u10 Z688 10),Z3820,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1382 91),Z4906,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2351 u38 38),Z5854,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2981 121),Z6984,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z815,Z4147,Z815,Z815⟩,⟨Z1534,Z5055,Z1534,Z1534⟩,⟨Z2465,Z6252,Z2465,Z2465⟩,⟨Z3209,Z7397,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z181,Z3359,Z7687,Z181⟩,⟨(R u21 Z1043 21),(R (R Z4754 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u99 Z1811 99),Z5383,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R Z2779 u38 38),Z6662,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u44 Z583 44),Z3613,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1202,(R (R Z4834 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u44 (R u10 Z2130 10) 44),Z5648,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2888,Z6858,Z2888,Z2888⟩⟩,⟨⟨(R Z720 u74 74),Z3875,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1401 27),Z4930,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2380 u102 102),Z5976,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3100 u116 116),Z7029,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z878 u85 85),Z4250,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1550,Z5102,Z1550,Z1550⟩,⟨(R u121 Z2519 121),Z6326,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3259,Z7439,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3280,Z7506,(R u1 Z17 1)⟩,⟨Z926,Z4455,Z926,Z926⟩,⟨(R u91 Z1597 91),Z5201,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2589 u116 116),Z6462,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R Z298 u102 102),Z3443,Z7809,(R Z298 u102 102)⟩,⟨Z1106,(R (R Z4778 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1901 101),(R Z5421 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2815,Z6728,Z2815,Z2815⟩⟩,⟨⟨Z648,Z3724,Z648,Z648⟩,⟨Z1249,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1249,Z1249⟩,⟨(R u44 Z2242 44),Z5751,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2933 121),Z6927,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z760,(R (R Z4002 u8 8) u72 72),Z760,Z760⟩,⟨(R Z1495 u85 85),Z4979,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2429,Z6038,Z2429,Z2429⟩,⟨Z3172,Z7318,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3303,Z7555,(R u1 Z38 1)⟩,⟨(R u91 Z971 91),Z4658,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1642,Z5328,Z1642,Z1642⟩,⟨(R u52 Z2662 52),Z6501,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3505,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1138,(R (R Z4796 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u101 Z1998 101),Z5479,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2854,Z6785,Z2854,Z2854⟩⟩,⟨⟨(R u10 Z676 10),Z3792,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1344,(R (R Z4888 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u101 Z2316 101),Z5798,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2951 57),Z6953,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z796,Z4067,Z796,Z796⟩,⟨Z1512,Z5023,Z1512,Z1512⟩,⟨(R u44 Z2446 44),Z6084,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3197,Z7374,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3321,Z7664,(R u65 Z116 65)⟩,⟨Z1018,(R (R Z4740 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u98 Z1752 98),Z5367,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 Z2738 101),Z6610,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3572,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R (R Z4819 u8 8) u72 72),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u57 Z2083 57),Z5574,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u52 Z2870 52),Z6823,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z699,Z3825,Z699,Z699⟩,⟨(R u91 Z1387 91),(R Z4911 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,Z5870,Z2356,Z2356⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6990,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4194,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1538,(R Z5078 u36 36),Z1538,Z1538⟩,⟨Z2475,Z6272,Z2475,Z2475⟩,⟨Z3232,Z7405,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3376,Z7710,(R Z189 u72 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5394,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2784,Z6678,Z2784,Z2784⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3619,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1210,(R (R Z4840 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2170,Z5659,Z2170,Z2170⟩,⟨Z2895,Z6869,Z2895,Z2895⟩⟩,⟨⟨Z724,Z3881,Z724,Z724⟩,⟨(R u91 Z1424 91),(R Z4942 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2389,Z5986,Z2389,Z2389⟩,⟨(R u57 Z3106 57),Z7036,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z901,Z4286,Z901,Z901⟩,⟨(R u27 Z1558 27),(R Z5154 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2532 121),Z6342,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3264,Z7462,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3284,Z7514,(R u65 Z21 65)⟩,⟨Z931,Z4499,Z931,Z931⟩,⟨Z1618,Z5292,Z1618,Z1618⟩,⟨(R u99 Z2632 99),Z6474,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3449,Z7816,(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1110,(R (R Z4783 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1958,Z5432,Z1958,Z1958⟩,⟨Z2830,Z6765,Z2830,Z2830⟩⟩,⟨⟨Z657,Z3742,Z657,Z657⟩,⟨(R Z1253 u72 72),(R (R Z4870 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5771 u36 36),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2937 121),Z6932,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z774 u71 71),(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1500,Z4987,Z1500,Z1500⟩,⟨Z2433,Z6046,Z2433,Z2433⟩,⟨Z3178,Z7338,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3307,Z7560,(R u65 Z62 65)⟩,⟨Z989,Z4710,Z989,Z989⟩,⟨Z1648,Z5337,Z1648,Z1648⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6513,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩⟩,⟨⟨(R u10 Z472 10),Z3522,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1142 u85 85),(R (R Z4802 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5495,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2858,Z6791,Z2858,Z2858⟩⟩,⟨⟨Z680,Z3800,Z680,Z680⟩,⟨(R Z1356 u74 74),(R (R Z4892 u8 8) u72 72),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2325,Z5820,Z2325,Z2325⟩,⟨(R u121 Z2973 121),Z6958,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4106,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1518,Z5033,Z1518,Z1518⟩,⟨Z2450,Z6096,Z2450,Z2450⟩,⟨Z3201,Z7385,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3327,Z7675,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1029,(R (R Z4745 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z5375 u36 36),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2755,Z6620,Z2755,Z2755⟩⟩,⟨⟨(R u91 Z555 91),Z3579,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1183,(R (R Z4823 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u121 Z2100 121),Z5584,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2874,Z6828,Z2874,Z2874⟩⟩,⟨⟨Z706,Z3837,Z706,Z706⟩,⟨(R u91 Z1391 91),Z4918,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2365,Z5954,Z2365,Z2365⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7013,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4210,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1542,Z5089,Z1542,Z1542⟩,⟨(R Z2482 u108 108),Z6286,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3239,Z7423,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3384,Z7721,(R Z193 u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4764 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u99 Z1851 99),Z5401,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2792,Z6704,Z2792,Z2792⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3665,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1222 u8 8),(R (R Z4846 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u99 Z2211 99),Z5690,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨Z2905,Z6875,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z732 7),Z3890,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u91 Z1428 91),Z4951,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2403,Z6000,Z2403,Z2403⟩,⟨(R u121 Z3136 121),Z7299,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z908,(R Z4331 u36 36),Z908,Z908⟩,⟨(R u27 Z1566 27),Z5176,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2545 52),Z6354,(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3268,Z7467,Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3273,Z7480,(R u1 Z6 1)⟩,⟨Z916,Z4366,Z916,Z916⟩,⟨(R u91 Z1584 91),Z5189,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u98 Z2573 98),Z6382,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3412,Z7730,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1099 21),(R (R Z4770 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1882 37),Z5408,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2803 u102 102),Z6716,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z634,Z3690,Z634,Z634⟩,⟨Z1232,(R (R Z4855 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u44 Z2227 44),Z5735,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2910 u116 116),Z6883,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u7 Z742 7),(R (R Z3978 u8 8) u72 72),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u21 Z1455 21),Z4962,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2414,Z6018,Z2414,Z2414⟩,⟨(R u121 Z3144 121),Z7306,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3294,Z7521,(R u65 Z28 65)⟩,⟨Z936,Z4542,Z936,Z936⟩,⟨Z1626,Z5320,Z1626,Z1626⟩,⟨(R u52 Z2649 52),Z6486,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z406,Z3475,Z7840,Z406⟩,⟨Z1115,(R (R Z4788 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5462,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2837,Z6774,Z2837,Z2837⟩⟩,⟨⟨Z669,Z3749,Z669,Z669⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4879 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2285 37),(R Z5780 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2942 121),Z6941,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z780,(R (R Z4026 u8 8) u72 72),Z780,Z780⟩,⟨Z1505,Z5010,Z1505,Z1505⟩,⟨Z2438,Z6069,Z2438,Z2438⟩,⟨Z3186,Z7347,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3312,Z7637,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u52 Z1002 52),(R (R Z4733 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1654,Z5348,Z1654,Z1654⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6524,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u10 Z482 10),Z3547,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1147,(R (R Z4809 u8 8) u72 72),Z1147,Z1147⟩,⟨Z2045,Z5538,Z2045,Z2045⟩,⟨Z2863,Z6800,Z2863,Z2863⟩⟩,⟨⟨Z685,Z3816,Z685,Z685⟩,⟨(R u91 Z1379 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z5850,Z2345,Z2345⟩,⟨(R u121 Z2978 121),Z6979,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z809,Z4134,Z809,Z809⟩,⟨Z1529,Z5051,Z1529,Z1529⟩,⟨Z2455,Z6238,Z2455,Z2455⟩,⟨Z3206,Z7391,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3353,Z7681,(R Z165 u36 36)⟩,⟨(R Z1039 u116 116),(R (R Z4751 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u99 Z1799 99),(R Z5380 u36 36),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2776 u38 38),Z6653,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3598,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1199 u71 71),(R (R Z4829 u8 8) u72 72),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2117,Z5634,Z2117,Z2117⟩,⟨Z2879,Z6837,Z2879,Z2879⟩⟩,⟨⟨Z717,Z3868,Z717,Z717⟩,⟨(R u27 Z1398 27),Z4925,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2376 u102 102),Z5970,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7025,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨(R u65 Z859 65),Z4239,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1547,Z5098,Z1547,Z1547⟩,⟨(R u57 Z2497 57),Z6306,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3251,Z7433,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3277,Z7487,(R u1 Z11 1)⟩,⟨Z922,Z4411,Z922,Z922⟩,⟨(R u91 Z1591 91),Z5194,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,Z6450,Z2585,Z2585⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3418,Z7805,(R (R Z295 u72 72) u102 102)⟩,⟨(R u21 Z1103 21),(R (R Z4775 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1895 101),Z5415,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2808,Z6723,Z2808,Z2808⟩⟩,⟨⟨(R Z643 u5 5),Z3696,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1242,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1242,Z1242⟩,⟨(R u44 Z2235 44),Z5748,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2930 121),Z6921,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z753,(R (R Z3990 u8 8) u72 72),Z753,Z753⟩,⟨Z1476,(R Z4969 u36 36),Z1476,Z1476⟩,⟨Z2421,Z6024,Z2421,Z2421⟩,⟨Z3158,Z7314,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3299,Z7544,Z35⟩,⟨(R u91 Z964 91),(R Z4574 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1631,Z5324,Z1631,Z1631⟩,⟨(R u52 Z2656 52),Z6490,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3493,Z7847,(R u1 Z417 1)⟩,⟨Z1135,(R (R Z4793 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1987 101),(R Z5470 u36 36),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2843,Z6779,Z2843,Z2843⟩⟩,⟨⟨Z673,Z3756,Z673,Z673⟩,⟨(R u10 Z1324 10),(R (R Z4885 u8 8) u72 72),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2310 101),Z5789,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2946,Z6947,Z2946,Z2946⟩⟩,⟨⟨Z787,(R (R Z4043 u8 8) u72 72),Z787,Z787⟩,⟨Z1509,(R Z5018 u36 36),Z1509,Z1509⟩,⟨(R u44 Z2442 44),Z6078,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3194,Z7352,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3316,Z7642,(R u1 Z91 1)⟩,⟨(R u52 Z1008 52),(R (R Z4737 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1658,Z5359,Z1658,Z1658⟩,⟨(R u101 Z2729 101),Z6606,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3564,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1155,(R (R Z4814 u8 8) u72 72),Z1155,Z1155⟩,⟨(R (R Z2060 u72 72) u102 102),(R Z5547 u36 36),(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2867,Z6805,Z2867,Z2867⟩⟩,⟨⟨(R u10 Z689 10),Z3822,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1383 91),Z4907,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2353 u38 38),Z5857,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2982 121),Z6986,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z816,(R Z4150 u36 36),Z816,Z816⟩,⟨Z1535,Z5058,Z1535,Z1535⟩,⟨Z2469,Z6262,Z2469,Z2469⟩,⟨Z3210,Z7399,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z182,Z3372,Z7706,Z182⟩,⟨(R u21 Z1044 21),(R (R Z4755 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5386,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2780,Z6666,Z2780,Z2780⟩⟩,⟨⟨Z596,Z3614,Z596,Z596⟩,⟨Z1205,(R (R Z4835 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u98 Z2148 98),Z5649,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2889,Z6860,Z2889,Z2889⟩⟩,⟨⟨Z721,Z3876,Z721,Z721⟩,⟨(R u91 Z1421 91),Z4935,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2381 u102 102),Z5982,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3101 u108 108),Z7030,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z883,Z4254,Z883,Z883⟩,⟨Z1551,Z5106,Z1551,Z1551⟩,⟨(R u121 Z2523 121),Z6330,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3260,Z7441,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3281,Z7507,(R (R u1 Z18 1) u5 5)⟩,⟨Z927,(R Z4474 u36 36),Z927,Z927⟩,⟨(R u91 Z1598 91),Z5208,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z6463,Z2594,Z2594⟩⟩,⟨⟨(R u7 Z317 7),Z3445,Z7810,(R u7 Z317 7)⟩,⟨Z1107,(R (R Z4780 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u101 Z1902 101),Z5428,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2824,Z6729,Z2824,Z2824⟩⟩,⟨⟨Z650,Z3726,Z650,Z650⟩,⟨(R Z1250 u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5761 u36 36),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2934 121),Z6929,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z771 u71 71),(R (R Z4003 u8 8) u72 72),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1496,Z4980,Z1496,Z1496⟩,⟨Z2430,Z6040,Z2430,Z2430⟩,⟨Z3173,Z7332,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3304,Z7556,(R u10 (R u1 Z40 1) 10)⟩,⟨(R u91 Z973 91),Z4662,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1644,Z5333,Z1644,Z1644⟩,⟨(R u52 Z2665 52),Z6502,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R Z455 u74 74),Z3517,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1139,(R (R Z4797 u8 8) u72 72),Z1139,Z1139⟩,⟨Z2011,Z5490,Z2011,Z2011⟩,⟨Z2855,Z6787,Z2855,Z2855⟩⟩,⟨⟨(R u10 Z677 10),Z3794,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1351,(R (R Z4889 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u101 Z2317 101),Z5799,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2952 57),Z6954,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4074,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1513,Z5025,Z1513,Z1513⟩,⟨(R u44 Z2447 44),Z6090,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3198,Z7375,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3323,Z7665,(R u65 Z117 65)⟩,⟨Z1021,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1021,Z1021⟩,⟨(R u98 Z1753 98),Z5369,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u101 Z2740 101),Z6611,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3574,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R (R Z4820 u8 8) u72 72),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨Z2086,Z5578,Z2086,Z2086⟩,⟨(R u52 Z2871 52),Z6824,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z700,Z3827,Z700,Z700⟩,⟨(R u91 Z1388 91),Z4912,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2359,Z5871,Z2359,Z2359⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6991,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4198,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1539,Z5082,Z1539,Z1539⟩,⟨Z2476,Z6274,Z2476,Z2476⟩,⟨Z3233,Z7406,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3378,Z7711,(R Z190 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4759 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5397,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2786,Z6686,Z2786,Z2786⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3620,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1212,(R (R Z4842 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u44 Z2177 44),Z5674,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2899,Z6871,Z2899,Z2899⟩⟩,⟨⟨(R u7 Z726 7),Z3882,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u91 Z1425 91),Z4947,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,Z5997,Z2392,Z2392⟩,⟨(R u57 Z3112 57),Z7293,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z904,Z4298,Z904,Z904⟩,⟨(R u27 Z1559 27),Z5161,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2537 u97 97),Z6344,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3265,Z7463,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3285,Z7516,(R u65 Z22 65)⟩,⟨Z932,Z4502,Z932,Z932⟩,⟨Z1620,Z5307,Z1620,Z1620⟩,⟨Z2633,Z6476,Z2633,Z2633⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3465,Z7817,(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1111,(R (R Z4784 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1960 37),Z5441,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2831,Z6767,Z2831,Z2831⟩⟩,⟨⟨Z660,Z3743,Z660,Z660⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4872 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z5774 u36 36),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2938 121),Z6934,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4014 u8 8) u72 72),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1501,Z4991,Z1501,Z1501⟩,⟨Z2434,Z6048,Z2434,Z2434⟩,⟨Z3180,Z7340,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3308,Z7564,(R u65 Z64 65)⟩,⟨Z992,Z4711,Z992,Z992⟩,⟨Z1650,Z5338,Z1650,Z1650⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6514,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩⟩,⟨⟨(R u10 Z475 10),Z3524,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1143 u85 85),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5503,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2859,Z6792,Z2859,Z2859⟩⟩,⟨⟨Z681,Z3810,Z681,Z681⟩,⟨(R Z1357 u74 74),(R (R Z4894 u8 8) u72 72),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2329,Z5839,Z2329,Z2329⟩,⟨(R u121 Z2974 121),Z6971,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4114,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1524,Z5038,Z1524,Z1524⟩,⟨Z2451,Z6098,Z2451,Z2451⟩,⟨Z3202,Z7386,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z141,Z3339,Z7676,Z141⟩,⟨Z1032,(R (R Z4747 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z5376 u36 36),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2764,Z6622,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z557 91),Z3589,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z4824 u8 8) u72 72),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u121 Z2102 121),Z5591,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2875,Z6831,Z2875,Z2875⟩⟩,⟨⟨Z707,Z3841,Z707,Z707⟩,⟨(R u91 Z1392 91),Z4919,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2367,Z5955,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7014,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z829 u72 72),(R Z4214 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1543,Z5090,Z1543,Z1543⟩,⟨(R Z2483 u108 108),Z6290,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3240,Z7426,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3385,Z7722,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1095,(R (R Z4765 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u98 Z1857 98),Z5402,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2794,Z6706,Z2794,Z2794⟩⟩,⟨⟨Z618,Z3666,Z618,Z618⟩,⟨(R Z1224 u8 8),(R (R Z4847 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u99 Z2214 99),Z5691,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R Z2906 u116 116),Z6876,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u7 Z733 7),(R (R Z3895 u8 8) u72 72),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u91 Z1429 91),Z4954,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2404,Z6006,Z2404,Z2404⟩,⟨(R u121 Z3137 121),Z7301,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z909,Z4354,Z909,Z909⟩,⟨(R u27 Z1570 27),Z5179,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2548,Z6358,Z2548,Z2548⟩,⟨Z3269,Z7474,Z3269,Z3269⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3274,Z7481,(R u1 Z7 1)⟩,⟨Z918,Z4374,Z918,Z918⟩,⟨(R u91 Z1585 91),Z5190,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2574,Z6390,Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3413,Z7731,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1100 21),(R (R Z4772 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1883 37),Z5409,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2804 u102 102),Z6717,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z639 u5 5),Z3691,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1234,(R (R Z4856 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u44 Z2229 44),Z5736,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2911 u116 116),Z6917,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u7 Z744 7),(R (R Z3982 u8 8) u72 72),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R u21 Z1461 21),Z4963,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2415,Z6019,Z2415,Z2415⟩,⟨(R u121 Z3149 121),Z7308,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3295,Z7540,(R u65 Z29 65)⟩,⟨(R u27 Z938 27),Z4546,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1628,Z5321,Z1628,Z1628⟩,⟨(R u52 Z2651 52),Z6487,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3488,Z7841,(R u10 (R u1 Z408 1) 10)⟩,⟨Z1132,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1132,Z1132⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z5464 u36 36),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2839,Z6776,Z2839,Z2839⟩⟩,⟨⟨Z670,Z3750,Z670,Z670⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4880 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),(R Z5783 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2943 121),Z6943,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z781,(R (R Z4034 u8 8) u72 72),Z781,Z781⟩,⟨Z1506,(R Z5013 u36 36),Z1506,Z1506⟩,⟨Z2439,Z6070,Z2439,Z2439⟩,⟨Z3187,Z7348,Z3187,Z3187⟩⟩⟩,⟨⟨⟨Z88,Z3313,Z7638,Z88⟩,⟨Z1003,(R (R Z4734 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1655,Z5352,Z1655,Z1655⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6526,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u10 Z483 10),Z3550,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1148,(R (R Z4810 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2054,Z5540,Z2054,Z2054⟩,⟨(R u52 Z2864 52),Z6801,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z686,Z3817,Z686,Z686⟩,⟨(R u91 Z1380 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z5851,Z2348,Z2348⟩,⟨(R u121 Z2979 121),Z6980,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z810,Z4138,Z810,Z810⟩,⟨Z1530,Z5053,Z1530,Z1530⟩,⟨Z2463,Z6246,Z2463,Z2463⟩,⟨Z3207,Z7395,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3355,Z7685,(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1040 u116 116),(R (R Z4752 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u99 Z1800 99),(R Z5381 u36 36),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2777 u38 38),Z6654,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3602,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z4831 u8 8) u72 72),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2118 44),Z5636,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2883,Z6838,Z2883,Z2883⟩⟩,⟨⟨(R Z718 u74 74),Z3873,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1399 27),Z4926,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2377 u102 102),Z5972,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7026,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨(R u65 Z866 65),Z4242,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1548,Z5099,Z1548,Z1548⟩,⟨(R u57 Z2503 57),Z6318,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3257,Z7436,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3278,Z7488,(R u1 Z15 1)⟩,⟨Z924,Z4422,Z924,Z924⟩,⟨(R u91 Z1592 91),Z5196,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2586 98),Z6452,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3420,Z7806,(R (R Z296 u72 72) u102 102)⟩,⟨(R u21 Z1104 21),(R (R Z4776 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1896 101),Z5417,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2810,Z6725,Z2810,Z2810⟩⟩,⟨⟨(R Z644 u5 5),Z3701,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1245,(R (R (R Z4864 u8 8) u36 36) u72 72),Z1245,Z1245⟩,⟨(R u44 Z2236 44),Z5749,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2931 121),Z6924,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z754,(R (R Z3994 u8 8) u72 72),Z754,Z754⟩,⟨Z1483,Z4971,Z1483,Z1483⟩,⟨Z2424,Z6026,Z2424,Z2424⟩,⟨Z3166,Z7315,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3300,Z7552,(R u1 Z36 1)⟩,⟨(R u91 Z967 91),(R Z4578 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1635,Z5326,Z1635,Z1635⟩,⟨(R u52 Z2658 52),Z6491,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u1 Z424 1),Z3495,Z7848,(R u1 Z424 1)⟩,⟨Z1136,(R (R Z4794 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 (R u99 Z1995 99) 101),Z5474,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨Z2847,Z6781,Z2847,Z2847⟩⟩,⟨⟨Z674,Z3757,Z674,Z674⟩,⟨Z1325,(R (R Z4886 u8 8) u72 72),Z1325,Z1325⟩,⟨(R u101 Z2311 101),Z5790,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2947 57),Z6948,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z789,(R (R Z4046 u8 8) u72 72),Z789,Z789⟩,⟨Z1510,Z5021,Z1510,Z1510⟩,⟨Z2443,Z6080,Z2443,Z2443⟩,⟨Z3195,Z7371,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3317,Z7661,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z1009 52),(R (R Z4738 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5362,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2732 101),Z6608,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3566,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u7 Z1158 7),(R (R Z4815 u8 8) u72 72),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R (R Z2061 u72 72) u102 102),(R Z5548 u36 36),(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z2868,Z6818,Z2868,Z2868⟩⟩,⟨⟨(R u10 Z690 10),Z3823,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1384 91),Z4908,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2354 u38 38),Z5863,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z2998,Z6987,Z2998,Z2998⟩⟩,⟨⟨Z819,Z4174,Z819,Z819⟩,⟨Z1536,Z5074,Z1536,Z1536⟩,⟨Z2470,Z6264,Z2470,Z2470⟩,⟨Z3211,Z7400,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z187,Z3373,Z7707,Z187⟩,⟨(R u21 Z1057 21),(R (R Z4756 u8 8) u72 72),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5387,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2781,Z6670,Z2781,Z2781⟩⟩,⟨⟨Z608,Z3615,Z608,Z608⟩,⟨Z1206,(R (R Z4836 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u98 Z2160 98),Z5650,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2893,Z6861,Z2893,Z2893⟩⟩,⟨⟨(R Z722 u74 74),Z3879,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1422 91),Z4938,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z5984,Z2382,Z2382⟩,⟨(R (R Z3102 u108 108) u116 116),Z7034,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z896,Z4258,Z896,Z896⟩,⟨Z1552,Z5111,Z1552,Z1552⟩,⟨(R u121 Z2525 121),Z6338,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3262,Z7442,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3282,Z7509,(R u65 Z19 65)⟩,⟨Z929,Z4486,Z929,Z929⟩,⟨Z1606,(R Z5273 u36 36),Z1606,Z1606⟩,⟨(R u52 Z2601 52),Z6464,(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R u7 Z318 7),Z3446,Z7811,(R u7 Z318 7)⟩,⟨Z1108,(R (R Z4781 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u101 Z1903 101),Z5430,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2827,Z6730,Z2827,Z2827⟩⟩,⟨⟨Z651,Z3727,Z651,Z651⟩,⟨(R Z1251 u72 72),(R (R Z4868 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2246 44),(R Z5765 u36 36),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2935 121),Z6930,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z772 u71 71),(R (R Z4006 u8 8) u72 72),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1498 u85 85),(R Z4981 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2431,Z6042,Z2431,Z2431⟩,⟨Z3174,Z7335,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3305,Z7558,(R u1 Z41 1)⟩,⟨(R u91 Z977 91),Z4666,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1646,Z5334,Z1646,Z1646⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6503,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩⟩,⟨⟨(R u10 Z462 10),Z3519,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1140,(R (R Z4799 u8 8) u72 72),Z1140,Z1140⟩,⟨(R (R Z2032 u36 36) u38 38),Z5491,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2856,Z6788,Z2856,Z2856⟩⟩,⟨⟨(R u10 Z678 10),Z3795,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1354 u74 74),(R (R Z4890 u8 8) u72 72),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2320 101),Z5811,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2953 57),Z6956,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4075,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1514,Z5026,Z1514,Z1514⟩,⟨(R u44 Z2448 44),Z6092,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3199,Z7376,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3325,Z7666,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1026,(R (R Z4742 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u98 Z1758 98),Z5370,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2748 u85 85),Z6612,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z550 91),Z3575,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u7 Z1167 7),(R (R Z4821 u8 8) u72 72),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u121 Z2093 121),Z5580,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u52 Z2872 52),Z6826,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z701,Z3833,Z701,Z701⟩,⟨(R u91 Z1389 91),Z4913,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2361,Z5879,Z2361,Z2361⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7010,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z826,Z4202,Z826,Z826⟩,⟨Z1540,Z5084,Z1540,Z1540⟩,⟨Z2477,Z6276,Z2477,Z2477⟩,⟨Z3234,Z7408,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z191,Z3380,Z7718,Z191⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4761 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u99 (R u98 Z1845 98) 99),Z5399,(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,⟨Z2788,Z6688,Z2788,Z2788⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3661,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1214,(R (R Z4843 u8 8) u72 72),Z1214,Z1214⟩,⟨(R Z2196 u35 35),Z5677,(R Z2196 u35 35),(R Z2196 u35 35)⟩,⟨Z2900,Z6872,Z2900,Z2900⟩⟩,⟨⟨Z728,Z3883,Z728,Z728⟩,⟨(R u91 Z1426 91),Z4948,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2398,Z5998,Z2398,Z2398⟩,⟨(R u57 Z3118 57),Z7295,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z906,Z4314,Z906,Z906⟩,⟨(R u27 Z1560 27),Z5174,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,Z6346,Z2541,Z2541⟩,⟨Z3266,Z7465,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3289,Z7517,(R u65 Z24 65)⟩,⟨Z933,Z4526,Z933,Z933⟩,⟨Z1621,Z5313,Z1621,Z1621⟩,⟨(R u99 Z2639 99),Z6482,(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3469,Z7834,(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1112,(R (R Z4785 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u37 Z1961 37),Z5443,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2833,Z6768,Z2833,Z2833⟩⟩,⟨⟨Z665,Z3745,Z665,Z665⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4873 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2276,(R Z5775 u36 36),Z2276,Z2276⟩,⟨(R u121 Z2939 121),Z6935,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4018 u8 8) u72 72),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1502,Z4993,Z1502,Z1502⟩,⟨Z2435,Z6054,Z2435,Z2435⟩,⟨Z3181,Z7341,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3309,Z7565,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u52 Z993 52),Z4722,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1651,Z5339,Z1651,Z1651⟩,⟨Z2700,Z6515,Z2700,Z2700⟩⟩,⟨⟨(R u10 Z478 10),Z3525,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1144 u85 85),(R (R Z4804 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2036 u8 8) u36 36),Z5504,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u52 Z2860 52),Z6794,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u10 Z682 10),Z3811,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1358 u74 74),(R (R Z4898 u8 8) u72 72),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2332,Z5847,Z2332,Z2332⟩,⟨(R u121 Z2975 121),Z6974,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z804,Z4115,Z804,Z804⟩,⟨Z1525,Z5039,Z1525,Z1525⟩,⟨(R u44 Z2452 44),Z6100,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3203,Z7387,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3341,Z7677,(R Z162 u8 8)⟩,⟨Z1036,(R (R Z4748 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5377 u36 36),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2768,Z6624,Z2768,Z2768⟩⟩,⟨⟨(R u91 Z558 91),Z3591,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1196 u85 85),(R (R Z4825 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2106 121),Z5594,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u52 Z2876 52),Z6833,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z711,Z3854,Z711,Z711⟩,⟨(R u91 Z1393 91),Z4922,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2368,Z5956,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7015,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z830,Z4218,Z830,Z830⟩,⟨Z1544,(R Z5092 u36 36),Z1544,Z1544⟩,⟨(R Z2484 u108 108),Z6292,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3245,Z7429,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3386,Z7724,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1096 21),(R (R Z4766 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1878 37),Z5403,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2797,Z6710,Z2797,Z2797⟩⟩,⟨⟨Z621,Z3668,Z621,Z621⟩,⟨(R Z1225 u8 8),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2219 u108 108),Z5703,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2907 u116 116),Z6877,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u7 Z735 7),Z3903,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u91 Z1430 91),(R Z4956 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2406,Z6008,Z2406,Z2406⟩,⟨(R u121 Z3138 121),Z7302,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z910,Z4355,Z910,Z910⟩,⟨(R u27 Z1571 27),Z5180,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2552 52),Z6370,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3270,Z7476,Z3270,Z3270⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43043 ok43043)
