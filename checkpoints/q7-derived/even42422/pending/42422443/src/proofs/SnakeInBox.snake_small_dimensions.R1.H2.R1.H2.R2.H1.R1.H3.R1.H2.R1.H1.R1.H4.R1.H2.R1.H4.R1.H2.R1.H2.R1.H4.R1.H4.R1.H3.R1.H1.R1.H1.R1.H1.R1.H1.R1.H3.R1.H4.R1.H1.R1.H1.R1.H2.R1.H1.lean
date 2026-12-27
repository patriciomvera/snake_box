import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s27507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 11342766215) (lf 837768498280611892) (lf 11342766215) (lf 11342766215)) (node (lf 7449731143) (lf 120956211920916) (lf 7449731143) (lf 7449731143)) (lf 2007157)) (node (node (lf 147336437276676) (lf 783712106397941788) (lf 147336437276676) (lf 147336437276676)) (node (lf 1369155863667154984) (lf 103363220307976) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 68725987057693) (lf 122057602613296) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719069)) (node (node (lf 1253401) (lf 98966650126366) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 8117414146134136815628) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025113761) (lf 130855843250256) (lf 123710025113761) (lf 123710025113761)) (lf 141303419248833)) (node (node (lf 990895282651824268) (lf 139654083887216) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 141300197744801) (lf 108861181181966) (lf 141300197744801) (lf 141300197744801)) (lf 1080994218402152620) (lf 3195179))) (node (node (node (lf 872488965) (lf 3473779) (lf 872488965) (lf 872488965)) (node (lf 828759099802173576) (lf 1144052855360962684) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15034097864) (lf 8707709967489032486944) (lf 15034097864) (lf 15034097864)) (lf 16443547861)) (node (node (lf 96217938911367) (lf 1134993976845107230) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363716799950966136852) (lf 8707800026287440527368) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1135030266232520916) (lf 9445624781828193304636) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 14093889002893577273406)) (node (node (lf 828746454143238280) (lf 11678351406) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139100906021021) (lf 114358605185036) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 9445804936808404729936) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 122606218043535) (lf 9371657643955939688476) (lf 122606218043535) (lf 122606218043535)) (node (lf 581699) (lf 1163278) (lf 581699) (lf 581699)) (lf 140203907735783) (lf 3473719))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877965025420) (lf 9372063014101892137072) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121510330785941) (lf 9445669802431304302624) (lf 121510330785941) (lf 121510330785941)) (lf 8523833435)) (node (node (lf 83417800140907063963435012) (lf 1080969473014235200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104465954029718) (lf 140746616209416) (lf 104465954029718) (lf 104465954029718)) (node (lf 123710025195735) (lf 114362497499206) (lf 123710025195735) (lf 123710025195735)) (lf 70927023841345)) (node (node (lf 4093911069) (lf 138550143057966) (lf 4093911069) (lf 4093911069)) (node (lf 4362592315) (lf 8707863078881247084556) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 8707863122861712195676) (lf 131407143297191) (lf 131407143297191)) (lf 3260687)) (node (node (lf 10625612834976808796184) (lf 8486367050803601473564) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 127008023060679) (lf 87970862596116) (lf 127008023060679) (lf 127008023060679)) (lf 62129856716849) (lf 3342663))) (node (node (node (lf 9740061028098481635332) (lf 15033524320) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131404458762415) (lf 5903624711100845686792) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794139) (lf 129753110380576) (lf 1794139) (lf 1794139)) (lf 70926889558109)) (node (node (lf 7822230220957683957892) (lf 92369177608216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 8117234002149041668108) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051153) (lf 8781641079862801956934) (lf 53332690051153) (lf 53332690051153)) (lf 116061638510497148122693696)) (node (node (lf 51131384569877) (lf 139650862661696) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819226783) (lf 7305631307199385174030) (lf 12819226783) (lf 12819226783)) (lf 68727060930667) (lf 3440927)) (node (node (lf 8265006124671624773784) (lf 8264952085320225423400) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 114362699792520) (lf 108861583835156) (lf 114362699792520) (lf 114362699792520)) (lf 141303419117745) (lf 3195229)))) (node (node (node (node (lf 548883) (lf 3342701) (lf 548883) (lf 548883)) (node (lf 11745419399) (lf 1080966176693944378) (lf 11745419399) (lf 11745419399)) (node (lf 7449731087) (lf 9445732846229017837588) (lf 7449731087) (lf 7449731087)) (lf 8121131061)) (node (node (lf 95118293049477) (lf 900805696709787676) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783081) (lf 7674737322161552801800) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861148) (lf 140749300564016) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104664527069)) (node (node (lf 10330320810210796666888) (lf 131951999451166) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860085) (lf 9445579719443640451084) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474209) (lf 8707854109065387671632) (lf 141302345474209) (lf 141302345474209)) (lf 9482770506746634698944)) (node (node (lf 4228128799) (lf 774704908015468568) (lf 4228128799) (lf 4228128799)) (node (lf 141300197728433) (lf 8707754993589701623822) (lf 141300197728433) (lf 141300197728433)) (lf 1957999) (lf 3326251))) (node (node (node (lf 106501) (lf 3424633) (lf 106501) (lf 106501)) (node (lf 101166882300040) (lf 9298167925027583557696) (lf 101166882300040) (lf 101166882300040)) (node (lf 5839167571) (lf 108862389141536) (lf 5839167571) (lf 5839167571)) (lf 1693423836756607032)) (node (node (lf 95668115988618) (lf 105564660129856) (lf 95668115988618) (lf 95668115988618)) (node (lf 134153036562613) (lf 122054918258696) (lf 134153036562613) (lf 134153036562613)) (node (lf 1135030266232471708) (lf 1540156) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304358887615)) (node (node (lf 3959660563) (lf 14228488276) (lf 3959660563) (lf 3959660563)) (node (lf 106115557073053) (lf 120955675049996) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315693667) (lf 130856648556636) (lf 7315693667) (lf 7315693667)) (lf 3260681)) (node (node (lf 999903581619609750) (lf 864785696924631068) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14295834757) (lf 120955809267726) (lf 14295834757) (lf 14295834757)) (lf 140203773485231) (lf 3195197))) (node (node (node (lf 9597689991) (lf 1138755) (lf 9597689991) (lf 9597689991)) (node (lf 3288719399) (lf 5903588682303826657288) (lf 3288719399) (lf 3288719399)) (node (lf 134705007206549) (lf 129753110380576) (lf 134705007206549) (lf 134705007206549)) (lf 16980599019)) (node (node (lf 99516339626131) (lf 1008922874092453972) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 5903597691702104670220) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 8707800060372300988486) (lf 123710025162911) (lf 123710025162911)) (lf 70927023743073)) (node (node (lf 6241361941) (lf 138550545711156) (lf 6241361941) (lf 6241361941)) (node (lf 4228341807) (lf 140746884644876) (lf 4228341807) (lf 4228341807)) (node (lf 1925227) (lf 8781713149551467921500) (lf 1925227) (lf 1925227)) (lf 3227925)) (node (node (lf 10625756967207516209176) (lf 9371909845535072895004) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 126458200129735) (lf 96766955749396) (lf 126458200129735) (lf 126458200129735)) (lf 70926083956785) (lf 3260747))) (node (node (node (lf 9740205152083657170948) (lf 16912572540) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 855780697969049742) (lf 8191020976244990836744) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 778331) (lf 9445795903220870905888) (lf 778331) (lf 778331)) (lf 68727329366109)) (node (node (lf 5838675991) (lf 131951596797976) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 7674566187574735667212) (lf 16711622809) (lf 16711622809)) (node (lf 53332689952801) (lf 8781650087062056714310) (lf 53332689952801) (lf 53332689952801)) (lf 141304358969569)) (node (node (lf 121506840682645) (lf 138552693194836) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356260913) (lf 87970459942926) (lf 35738356260913) (lf 35738356260913)) (lf 1639378441600868458) (lf 3244321)) (node (node (lf 15235080355) (lf 8855301938875533361192) (lf 15235080355) (lf 15235080355)) (node (lf 876611) (lf 114359142055956) (lf 876611) (lf 876611)) (lf 1153054011731607728) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 1116998272247857216) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192777) (lf 9445795896623801139220) (lf 62128917192777) (lf 62128917192777)) (lf 7852433461)) (node (node (lf 94568470126730) (lf 1134992877333479452) (lf 94568470126730) (lf 94568470126730)) (node (lf 132504104607917) (lf 108860778528776) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709890977949) (lf 130853695766576) (lf 123709890977949) (lf 123709890977949)) (lf 9445872513900345131196)) (node (node (lf 84122774184073) (lf 98967321215016) (lf 84122774184073) (lf 84122774184073)) (node (lf 11658630518499585720348) (lf 8191246158425383026700) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1153045214564941984) (lf 8707863116264642429008) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195139)) (node (node (lf 52229017165839) (lf 8855247886883911794712) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197695649) (lf 8117504219226196017166) (lf 141300197695649) (lf 141300197695649)) (lf 69826572574767) (lf 3244337))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 19999309882) (lf 9298239982621621616704) (lf 19999309882) (lf 19999309882)) (node (lf 14295916691) (lf 8707755003485306273824) (lf 14295916691) (lf 14295916691)) (lf 17181909236)) (node (node (lf 172051) (lf 131952939196528) (lf 172051) (lf 172051)) (node (lf 466967) (lf 140746616209416) (lf 466967) (lf 466967)) (node (lf 53332690001951) (lf 8191345264005464424508) (lf 53332690001951) (lf 53332690001951)) (lf 1153061709118554334)) (node (node (lf 1270046982769180690) (lf 16912842876) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 139100905971885) (lf 130851279847436) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443613413) (lf 130856782774366) (lf 16443613413) (lf 16443613413)) (lf 3195149)) (node (node (lf 18144022470681) (lf 1144008873822109724) (lf 18144022470681) (lf 18144022470681)) (node (lf 15302459524) (lf 122055320911886) (lf 15302459524) (lf 15302459524)) (lf 1144046262788341934) (lf 3375425))) (node (node (node (lf 10134610055) (lf 11275427880) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 76974940848136) (lf 61026184060943) (lf 61026184060943)) (node (lf 1540282755446358038) (lf 120957017227296) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 17114816731)) (node (node (lf 99516339658901) (lf 1117015862219309152) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825541145) (lf 8117206980551277395980) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612319) (lf 122059079008326) (lf 140202699612319) (lf 140202699612319)) (lf 70926889590881)) (node (node (lf 18143888187405) (lf 138550948364346) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341855) (lf 6493920524759159963662) (lf 8523341855) (lf 8523341855)) (node (lf 876643) (lf 8781713150650979549278) (lf 876643) (lf 876643)) (lf 3424537)) (node (node (lf 106113677910169) (lf 9372080982320913285148) (lf 106113677910169) (lf 106113677910169)) (node (lf 126458200121478) (lf 8191201126827155750932) (lf 126458200121478) (lf 126458200121478)) (lf 132507192107217) (lf 3211601))) (node (node (node (lf 900803497552822404) (lf 711652313336627224) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 7674566185375712411656) (lf 1450033) (lf 1450033)) (node (lf 16846135515) (lf 8117459201921619902512) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658288700)) (node (node (lf 10268893319) (lf 98966515908636) (lf 10268893319) (lf 10268893319)) (node (lf 1007675) (lf 87970325725196) (lf 1007675) (lf 1007675)) (node (lf 70925010313249) (lf 140750776959046) (lf 70925010313249) (lf 70925010313249)) (lf 141304224751841)) (node (node (lf 103914386137229) (lf 131956428636256) (lf 103914386137229) (lf 103914386137229)) (node (lf 70922862567457) (lf 7305703364793423233038) (lf 70922862567457) (lf 70922862567457)) (lf 139104127639781) (lf 3178789)) (node (node (lf 160535408869380) (lf 8855446054063609479208) (lf 160535408869380) (lf 160535408869380)) (node (lf 1794187) (lf 8707800032884510294036) (lf 1794187) (lf 1794187)) (lf 1666398940121808978) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 3825541129) (lf 1135030262943416416) (lf 3825541129) (lf 3825541129)) (node (lf 1513271053890756686) (lf 103364830920736) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16712114357)) (node (node (lf 1216014782356905990) (lf 864777999202385950) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1080969475564863656) (lf 114358336749576) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103322218709) (lf 8191246184813662093372) (lf 139103322218709) (lf 139103322218709)) (lf 9445872510601273245884)) (node (node (lf 101715094446217) (lf 131952670539816) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557187765) (lf 9445624755439914237964) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504023779) (lf 130855843250256) (lf 15504023779) (lf 15504023779)) (lf 3293443)) (node (node (lf 88521357582479) (lf 6198817663272125448220) (lf 88521357582479) (lf 88521357582479)) (node (lf 9445602264933595545760) (lf 8781587005880947834894) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 110621361578709332567638062) (lf 3391797))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 8855464099248444571744) (lf 130304812884109) (lf 130304812884109)) (node (lf 981902380739747986) (lf 8117504229121800667168) (lf 981902380739747986) (lf 981902380739747986)) (lf 17181909176)) (node (node (lf 10134659219) (lf 1080966174479351866) (lf 10134659219) (lf 10134659219)) (node (lf 1515671) (lf 8781641045777941495816) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 8781650081564498575420) (lf 69825364418591) (lf 69825364418591)) (lf 1148555359906676926)) (node (node (lf 1270064576834289682) (lf 105564793733166) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 9298023808194401697948) (lf 8707854071681992327180) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 61029808136231) (lf 2097280) (lf 61029808136231) (lf 61029808136231)) (lf 3326221)) (node (node (lf 53330676293663) (lf 7084387479601361141788) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630687899719) (lf 8781713106670514438158) (lf 56630687899719) (lf 56630687899719)) (lf 62129856946257) (lf 3547567))) (node (node (node (lf 13356032135) (lf 12483387450) (lf 13356032135) (lf 13356032135)) (node (lf 7449468943) (lf 7305550239107557474312) (lf 7449468943) (lf 7449468943)) (node (lf 122060220809414) (lf 122056528871456) (lf 122060220809414) (lf 122060220809414)) (lf 9372081034554964132026)) (node (node (lf 6641530511650192507012) (lf 1135039056821846128) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622761) (lf 6936642381429482881036) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479582) (lf 140750776959046) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70926621089889)) (node (node (lf 51129505521677) (lf 126456722931776) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114341567) (lf 8117234003248553295886) (lf 17114341567) (lf 17114341567)) (node (lf 16040943843) (lf 140753461313646) (lf 16040943843) (lf 16040943843)) (lf 3244315)) (node (node (lf 123708011454621) (lf 837764099294576670) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027399367) (lf 7674737328758622568468) (lf 14027399367) (lf 14027399367)) (lf 132507191877809) (lf 3359063))) (node (node (node (lf 900812294652502148) (lf 1008889888743620632) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62126769446953) (lf 9445453616455050592264) (lf 62126769446953) (lf 62126769446953)) (node (lf 1810525) (lf 114361021104176) (lf 1810525) (lf 1810525)) (lf 139105067180253)) (node (node (lf 10671546503) (lf 131951865233436) (lf 10671546503) (lf 10671546503)) (node (lf 137451705696443) (lf 96766418878476) (lf 137451705696443) (lf 137451705696443)) (node (lf 123710025212113) (lf 120960238452816) (lf 123710025212113) (lf 123710025212113)) (lf 141304224555201)) (node (node (lf 846764701413179532) (lf 138553766936676) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 96718788228421268288241696) (lf 7305757407988951777294) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 132507057823917) (lf 3326245)) (node (node (lf 6912548903) (lf 9150666016837537234984) (lf 6912548903) (lf 6912548903)) (node (lf 6376005711) (lf 1212436) (lf 6376005711) (lf 6376005711)) (lf 2056419) (lf 3457381))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 864790096044884020) (lf 15503532199) (lf 15503532199)) (node (lf 5302181903) (lf 8707854076080038838292) (lf 5302181903) (lf 5302181903)) (lf 8389599349)) (node (node (lf 17985282052) (lf 837755301926486044) (lf 17985282052) (lf 17985282052)) (node (lf 97318524526761) (lf 8191201120230085984264) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725718556701) (lf 1441840) (lf 68725718556701) (lf 68725718556701)) (lf 141304224653533)) (node (node (lf 18143619768329) (lf 102265185058846) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738222026781) (lf 8191201122429109239820) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345490593) (lf 140751448047696) (lf 141302345490593) (lf 141302345490593)) (lf 9482770506747171700960)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 8117459183229922230286) (lf 106115557171377) (lf 106115557171377)) (lf 1135039063399415980) (lf 3244331))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 101166882300070) (lf 7084387489496965791790) (lf 101166882300070) (lf 101166882300070)) (node (lf 16107839688) (lf 8781496943784004911136) (lf 16107839688) (lf 16107839688)) (lf 16443547829)) (node (node (lf 783713206178758790) (lf 1080956277062393896) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 8781587002582412951560) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008927827197329564) (lf 114361826410556) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 14093889002892771967038)) (node (node (lf 828750302635278472) (lf 12081004596) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115557138605) (lf 8707800028486463782924) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772442787) (lf 122060555403356) (lf 15772442787) (lf 15772442787)) (lf 3178761)) (node (node (lf 122608365592719) (lf 7084306414808068325404) (lf 122608365592719) (lf 122608365592719)) (node (lf 680003) (lf 129751902421006) (lf 680003) (lf 680003)) (lf 132507192058031) (lf 3506487))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1543626759) (lf 1543626759)) (node (lf 129754989961356) (lf 9372081028500401651824) (lf 129754989961356) (lf 129754989961356)) (node (lf 14295916693) (lf 120957017227296) (lf 14295916693) (lf 14295916693)) (lf 8523833403)) (node (node (lf 83418980732527781374738436) (lf 1116998270033264704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 8781713103371979554824) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 8117504250012521594950) (lf 140202833862875) (lf 140202833862875)) (lf 70927023808625)) (node (node (lf 6241394717) (lf 102266661453876) (lf 6241394717) (lf 6241394717)) (node (lf 4362592303) (lf 8781650055176219508748) (lf 4362592303) (lf 4362592303)) (node (lf 130857387704486) (lf 9445732885811436437596) (lf 130857387704486) (lf 130857387704486)) (lf 3326223)) (node (node (lf 10625756950164884652056) (lf 8855301932278463594524) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 118210990497927) (lf 8191075026037589147668) (lf 118210990497927) (lf 118210990497927)) (lf 70926084186193) (lf 3490121))) (node (node (node (lf 9740205143286557491204) (lf 15033172035) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221903) (lf 6936642379230459625480) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376104027) (lf 130852622024736) (lf 6376104027) (lf 6376104027)) (lf 70926889492573)) (node (node (lf 7822230220957885309060) (lf 98966247473176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711688377) (lf 8191020978444014092300) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 9445723866517553774662) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002353)) (node (node (lf 51131384569869) (lf 117661166649416) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325167) (lf 7674566188674247294990) (lf 17114325167) (lf 17114325167)) (lf 68726792478821) (lf 3490079)) (node (node (lf 1008911880453079196) (lf 7084387486198430908456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 745551) (lf 8707754996888236507156) (lf 745551) (lf 745551)) (lf 1153054011731837104) (lf 3277149)))) (node (node (node (node (lf 1161964988953313284) (lf 3162479) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 15503581351) (lf 1135009372222488634) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 129752305074196) (lf 1712209) (lf 1712209)) (lf 8389566549)) (node (node (lf 774704907278172292) (lf 954848892238331932) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132503030849705) (lf 108860778528776) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839492372788973043740) (lf 120958090969136) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664395965)) (node (node (lf 10330428900450345598996) (lf 138549069316126) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738221977629) (lf 7674737324360576057356) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345375905) (lf 8781641085360360095824) (lf 141302345375905) (lf 141302345375905)) (lf 9482770504547611443392)) (node (node (lf 6375612447) (lf 774711505085333528) (lf 6375612447) (lf 6375612447)) (node (lf 141300197728417) (lf 8781541969884674048014) (lf 141300197728417) (lf 141300197728417)) (lf 62129856929895) (lf 3440943))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 19998916654) (lf 9371954901322555981888) (lf 19998916654) (lf 19998916654)) (node (lf 6107619411) (lf 8117459193125526880288) (lf 6107619411) (lf 6107619411)) (lf 1693423836756607032)) (node (node (lf 783713206178758790) (lf 116559776407636) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098981675520925844) (lf 1114120) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1826911) (lf 129754989428796) (lf 1826911) (lf 1826911)) (lf 141304358756543)) (node (node (lf 3959676947) (lf 15033794656) (lf 3959676947) (lf 3959676947)) (node (lf 139101174472877) (lf 122055186694156) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852630117) (lf 140752253354076) (lf 7852630117) (lf 7852630117)) (lf 3293449)) (node (node (lf 999903581619609742) (lf 1008900885000749084) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 15369576581) (lf 8707854072781503954958) (lf 15369576581) (lf 15369576581)) (lf 1144046262788374758) (lf 3277117))) (node (node (node (lf 10134560903) (lf 10201686040) (lf 10134560903) (lf 10134560903)) (node (lf 4228259887) (lf 7305541231908302716936) (lf 4228259887) (lf 4228259887)) (node (lf 16443416725) (lf 130852622024736) (lf 16443416725) (lf 16443416725)) (lf 16980599003)) (node (node (lf 117108525670547) (lf 1135023663659057236) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543145) (lf 7305550241306580729868) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 8781587036667273412678) (lf 140202833862815) (lf 140202833862815)) (lf 70927023743041)) (node (node (lf 4093878285) (lf 105565599039546) (lf 4093878285) (lf 4093878285)) (node (lf 4228341791) (lf 8781713105571002810380) (lf 4228341791) (lf 4228341791)) (node (lf 7449976939) (lf 9445795936206219739228) (lf 7449976939) (lf 7449976939)) (lf 3277077)) (node (node (lf 88521357631641) (lf 9371954881531346681884) (lf 88521357631641) (lf 88521357631641)) (node (lf 117661167575174) (lf 96766955749396) (lf 117661167575174) (lf 117661167575174)) (lf 13577380161132323242032) (lf 3293515))) (node (node (node (lf 110512261111941) (lf 16912449603) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176731410598) (lf 81372987424776) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 745555) (lf 9445804910420125663264) (lf 745555) (lf 745555)) (lf 68727329235005)) (node (node (lf 2080563219) (lf 138548666662936) (lf 2080563219) (lf 2080563219)) (node (lf 9150449853405299277976) (lf 87970325725196) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329633) (lf 9445732873716808532038) (lf 70925010329633) (lf 70925010329633)) (lf 141304358904001)) (node (node (lf 103914654638221) (lf 123159664394326) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222010417) (lf 8707583856803861233678) (lf 35738222010417) (lf 35738222010417)) (lf 1639378441399517284) (lf 3277089)) (node (node (lf 15167963299) (lf 9150449844055423057960) (lf 15167963299) (lf 15167963299)) (node (lf 876635) (lf 8117504222524730900500) (lf 876635) (lf 876635)) (lf 1153054011597390000) (lf 3211615)))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 1135012670757371968) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078771784) (lf 96767761055776) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980582645)) (node (node (lf 1171471) (lf 94568604327966) (lf 1171471) (lf 1171471)) (node (lf 864788446912544936) (lf 8707754990291166740488) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103053766869) (lf 7674737350748855124028) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513900345000124)) (node (node (lf 88520954929289) (lf 102265856147496) (lf 88520954929289) (lf 88520954929289)) (node (lf 11658900736126696767516) (lf 108861046964236) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1153045214564843680) (lf 8781650092559614853200) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227907)) (node (node (lf 2080563215) (lf 9297969744653746339864) (lf 2080563215) (lf 2080563215)) (node (lf 141300197630113) (lf 8191291195521168441358) (lf 141300197630113) (lf 141300197630113)) (lf 61030076833839) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511117) (lf 9372026958916594040896) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 8781541979780278698016) (lf 14698602707) (lf 14698602707)) (lf 140754200461496)) (node (node (lf 5570207763) (lf 136350985707640) (lf 5570207763) (lf 5570207763)) (node (lf 1396149973103722518) (lf 8191345235418162102280) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 69825498701855) (lf 120958896275516) (lf 69825498701855) (lf 69825498701855)) (lf 1153061709118554302)) (node (node (lf 1270064574955225106) (lf 17047060606) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 139100905906333) (lf 140746884644876) (lf 139100905906333) (lf 139100905906333)) (node (lf 134156258156770) (lf 140752387571806) (lf 134156258156770) (lf 134156258156770)) (lf 3244301)) (node (node (lf 35736342749213) (lf 6862999529118679597084) (lf 35736342749213) (lf 35736342749213)) (node (lf 125358554284164) (lf 8707863079980758712334) (lf 125358554284164) (lf 125358554284164)) (lf 1144045712696983726) (lf 3408193))) (node (node (node (lf 11208351879) (lf 1409163) (lf 11208351879) (lf 11208351879)) (node (lf 3154436111) (lf 8781280757807751200776) (lf 3154436111) (lf 3154436111)) (node (lf 1540278906820018198) (lf 8707854082677108604960) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 17114816699)) (node (node (lf 117108525703317) (lf 1135030260728823904) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639529) (lf 78074720927756) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 1622086) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590849)) (node (node (lf 33537319477269) (lf 109964048269376) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953575611) (lf 7305577264003856629774) (lf 12953575611) (lf 12953575611)) (node (lf 16040960235) (lf 9445795937305731367006) (lf 16040960235) (lf 16040960235)) (lf 3522841)) (node (node (lf 123705863954585) (lf 6862945487022662680606) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 103364025614356) (lf 1646665) (lf 1646665)) (lf 132507192107185) (lf 3244369))) (node (node (node (lf 900812293645844612) (lf 94568201674776) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416622121) (lf 87970057289736) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070931) (lf 8191246178216592326704) (lf 14967070931) (lf 14967070931)) (lf 141304224768237)) (node (node (lf 14429659287) (lf 102265050841116) (lf 14429659287) (lf 14429659287)) (node (lf 138001528627387) (lf 8781370831999322030092) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010214945) (lf 8781713137456840015942) (lf 70925010214945) (lf 70925010214945)) (lf 141304224751809)) (node (node (lf 121506572181645) (lf 136354475212896) (lf 121506572181645) (lf 121506572181645)) (node (lf 35737953509409) (lf 96766553096206) (lf 35737953509409) (lf 35737953509409)) (lf 130307900350637) (lf 3195173)) (node (node (lf 160535408967684) (lf 9150593959243499175976) (lf 160535408967684) (lf 160535408967684)) (node (lf 1925259) (lf 8781587009179482718228) (lf 1925259) (lf 1925259)) (lf 2056437) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 10920724719606218145800) (lf 1135039059036438640) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1513271053890756680) (lf 8117414157129253093408) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16980549861)) (node (node (lf 1216014783430647814) (lf 900806796221415454) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1482805) (lf 8117504215927661133832) (lf 1482805) (lf 1482805)) (node (lf 123709890928797) (lf 108864268189756) (lf 123709890928797) (lf 123709890928797)) (lf 2089087)) (node (node (lf 101715631349897) (lf 136350717116456) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916399665325) (lf 114358605185036) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772459235) (lf 140751448047696) (lf 15772459235) (lf 15772459235)) (lf 3318163)) (node (node (lf 105014166282383) (lf 774706007795548188) (lf 105014166282383) (lf 105014166282383)) (node (lf 9445602264933595480224) (lf 9445669792535699652622) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132507192090855) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 103365905588364) (lf 9372063005305799114848) (lf 103365905588364) (lf 103365905588364)) (node (lf 1744981) (lf 8191291205416773091360) (lf 1744981) (lf 1744981)) (lf 8523849851)) (node (node (lf 14161191059) (lf 1116994971498381370) (lf 14161191059) (lf 14161191059)) (node (lf 1564839) (lf 122054918258696) (lf 1564839) (lf 1564839)) (node (lf 69825364353055) (lf 130854501072956) (lf 69825364353055) (lf 69825364353055)) (lf 2105473)) (node (node (lf 1286173) (lf 123156980039726) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401632412) (lf 8781641047976964751372) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1612349146651181094) (lf 130857722298476) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3162383)) (node (node (lf 35736342732825) (lf 9297996768450533867548) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687948871) (lf 9445795893325266255886) (lf 56630687948871) (lf 56630687948871)) (lf 62129856946225) (lf 3162439))) (node (node (node (lf 1122313) (lf 12886040640) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 78074452492296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122060220809366) (lf 8707863089876363362336) (lf 122060220809366) (lf 122060220809366)) (lf 2072701)) (node (node (lf 7822122132367603810436) (lf 1135043454868357240) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 7305577262904345001996) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621446814) (lf 8191345269503022563398) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926621089857)) (node (node (lf 51131384602653) (lf 131954281152576) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325103) (lf 81373390077966) (lf 12819325103) (lf 12819325103)) (node (lf 16846282987) (lf 9445804952201567518828) (lf 16846282987) (lf 16846282987)) (lf 3277083)) (node (node (lf 123708011454617) (lf 1008900885806055464) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490512009) (lf 108861583835156) (lf 13490512009) (lf 13490512009)) (lf 141303419347153) (lf 3424599))) (node (node (node (lf 1155211) (lf 711654512359882780) (lf 1155211) (lf 1155211)) (node (lf 1369129474381430824) (lf 96766150443016) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 68725987057755) (lf 114361021104176) (lf 68725987057755) (lf 68725987057755)) (lf 139105067180221)) (node (node (lf 14429708439) (lf 136349911810076) (lf 14429708439) (lf 14429708439)) (node (lf 16778756283) (lf 8117360102938608271372) (lf 16778756283) (lf 16778756283)) (node (lf 141302345490653) (lf 122059750096976) (lf 141302345490653) (lf 141302345490653)) (lf 141303956250849)) (node (node (lf 990879889489035404) (lf 138553901154406) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96718788228421268019740704) (lf 103363622961166) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 139104396091565) (lf 3424553)) (node (node (lf 6912598055) (lf 9372026945722454507560) (lf 6912598055) (lf 6912598055)) (node (lf 7449747535) (lf 129752305074196) (lf 7449747535) (lf 7449747535)) (lf 2056403) (lf 3424615))))) (node (node (node (node (node (lf 155655) (lf 3260781) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 1135006073687605300) (lf 11745419427) (lf 11745419427)) (node (lf 7449862223) (lf 122055723565076) (lf 7449862223) (lf 7449862223)) (lf 8121131109)) (node (node (lf 17985404941) (lf 864776899690758172) (lf 17985404941) (lf 17985404941)) (node (lf 106114751783085) (lf 103363220307976) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839492374438441861204) (lf 129754184122416) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224653501)) (node (node (lf 18143619751945) (lf 105563719991326) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723839311931) (lf 8707709956493916209164) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474257) (lf 8191345275000580702288) (lf 141302345474257) (lf 141302345474257)) (lf 9482770506747171700928)) (node (node (lf 2214846487) (lf 139654620758136) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171361) (lf 8191246159524894654478) (lf 106115557171361) (lf 106115557171361)) (lf 1135037413930598572) (lf 3260715))) (node (node (node (lf 73733) (lf 3375481) (lf 73733) (lf 73733)) (node (lf 96768366002312) (lf 9298122889031309770816) (lf 96768366002312) (lf 96768366002312)) (node (lf 16107962577) (lf 9445579730438756728864) (lf 16107962577) (lf 16107962577)) (lf 16443416757)) (node (node (lf 86871016292486) (lf 95669055479854) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702859460757) (lf 9445669789237164769288) (lf 134702859460757) (lf 134702859460757)) (node (lf 1135030266232520860) (lf 120958896275516) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304358985967)) (node (node (lf 828750302635262088) (lf 12483657786) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115557138589) (lf 8781587004781436207116) (lf 106115557138589) (lf 106115557138589)) (node (lf 1053968771944571042) (lf 1802332) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3211529)) (node (node (lf 855771900802154638) (lf 810742501396086812) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 811075) (lf 130851414065166) (lf 811075) (lf 811075)) (lf 140203907735727) (lf 3522871))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877965025420) (lf 5239505895649074839560) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16443482325) (lf 122056528871456) (lf 16443482325) (lf 16443482325)) (lf 8255266875)) (node (node (lf 83418980840616371454885892) (lf 1135012668542779456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 9445795890026731372552) (lf 4362543157) (lf 4362543157)) (node (lf 123710025195679) (lf 8191291226307494019142) (lf 123710025195679) (lf 123710025195679)) (lf 70927023808609)) (node (node (lf 1946329101) (lf 105565196386356) (lf 1946329101) (lf 1946329101)) (node (lf 4362592287) (lf 9445732841830971326476) (lf 4362592287) (lf 4362592287)) (node (lf 127008761233574) (lf 130856648556636) (lf 127008761233574) (lf 127008761233574)) (lf 3178773)) (node (node (lf 10625756967207516225564) (lf 9298023790048298139676) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 127007083520135) (lf 87970862596116) (lf 127007083520135) (lf 127007083520135)) (lf 70926084186161) (lf 3162443))) (node (node (node (lf 9740205152082650513412) (lf 16107266160) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403384938639) (lf 81372987424776) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869907) (lf 140748226822176) (lf 6241869907) (lf 6241869907)) (lf 70926889492541)) (node (node (lf 1237015) (lf 102264782405656) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 6936696424625011425292) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051105) (lf 122059079008326) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002337)) (node (node (lf 88521223348365) (lf 123158724870216) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325151) (lf 87970459942926) (lf 17114325151) (lf 17114325151)) (lf 68727060930661) (lf 3178785)) (node (node (lf 1008911880453079192) (lf 8264979106917989695528) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 876623) (lf 8781541973183208931348) (lf 876623) (lf 876623)) (lf 1085498367919390896) (lf 3293533)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 1008911881190768704) (lf 15503515783) (lf 15503515783)) (node (lf 53331750412361) (lf 130851816718356) (lf 53331750412361) (lf 53331750412361)) (lf 8389566517)) (node (node (lf 85771370446980) (lf 1008892087766876188) (lf 85771370446980) (lf 85771370446980)) (node (lf 106114751766697) (lf 8117459179931387346952) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709890978005) (lf 122057602613296) (lf 123709890978005) (lf 123709890978005)) (lf 139104127525053)) (node (node (lf 10330428900450345582600) (lf 11544100904) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311925) (lf 108861046964236) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564942032) (lf 9445723872015111913552) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9482761497348356702400)) (node (node (lf 18144022421519) (lf 1080958478770372632) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115288670369) (lf 9445624756539425865742) (lf 106115288670369) (lf 106115288670369)) (lf 69826572574827) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 19999309870) (lf 9298194946625347829824) (lf 19999309870) (lf 19999309870)) (node (lf 14430150867) (lf 8191246169420499304480) (lf 14430150867) (lf 14430150867)) (lf 206716307144760)) (node (node (lf 1204243) (lf 117659288035414) (lf 1204243) (lf 1204243)) (node (lf 134152768102548) (lf 129751499767816) (lf 134152768102548) (lf 134152768102548)) (node (lf 53332690034775) (lf 130854501072956) (lf 53332690034775) (lf 53332690034775)) (lf 140204578824415)) (node (node (lf 6107389983) (lf 16107536496) (lf 6107389983) (lf 6107389983)) (node (lf 139101174472861) (lf 1146892) (lf 139101174472861) (lf 139101174472861)) (node (lf 1603345246266892386) (lf 1818718) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3326217)) (node (node (lf 999903581552427150) (lf 1080958479038808092) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15302557896) (lf 8781641049076476379150) (lf 15302557896) (lf 15302557896)) (lf 1080995317913796782) (lf 3309885))) (node (node (node (lf 11208302727) (lf 10470121500) (lf 11208302727) (lf 11208302727)) (node (lf 3288719375) (lf 7674476113383164837896) (lf 3288719375) (lf 3288719375)) (node (lf 1098999269653364884) (lf 140748226822176) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980598971)) (node (node (lf 117110136283283) (lf 1080987065200279648) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543129) (lf 7674485122781442850828) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612375) (lf 9445669823322025230406) (lf 140202699612375) (lf 140202699612375)) (lf 70927023611969)) (node (node (lf 6241361933) (lf 123157785346106) (lf 6241361933) (lf 6241361933)) (node (lf 8523341883) (lf 9445804899425009385484) (lf 8523341883) (lf 8523341883)) (node (lf 893035) (lf 129757271130206) (lf 893035) (lf 893035)) (lf 3293461)) (node (node (lf 106113677910173) (lf 9372026939125384740892) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457260597382) (lf 7305757411287486660628) (lf 126457260597382) (lf 126457260597382)) (lf 13577380161132323012656) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 17046790270) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071953480082833550) (lf 6936696422425988169736) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967087323) (lf 103365904662576) (lf 14967087323) (lf 14967087323)) (lf 68726792364093)) (node (node (lf 10268893331) (lf 92369446043676) (lf 10268893331) (lf 10268893331)) (node (lf 499771) (lf 8117288045344570212364) (lf 499771) (lf 499771)) (node (lf 70925010313297) (lf 129755660517446) (lf 70925010313297) (lf 70925010313297)) (lf 141304358772929)) (node (node (lf 121506840682637) (lf 138552827412566) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221944865) (lf 8781370833098833657870) (lf 35738221944865) (lf 35738221944865)) (lf 1639378441600868452) (lf 3293473)) (node (node (lf 6778429481) (lf 9298023796645367906344) (lf 6778429481) (lf 6778429481)) (node (lf 1486246157188972610) (lf 8191291198819703324692) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 958563) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 1144019870012129344) (lf 3825606697) (lf 3825606697)) (node (lf 1513262256791076936) (lf 96767761055776) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114405)) (node (node (lf 43433863667727) (lf 810734803673841694) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080969475564880044) (lf 8781541966586139164680) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510733455517) (lf 108864268189756) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513899808129212)) (node (node (lf 88520954912905) (lf 105564391079976) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658900734477227950108) (lf 8707754992490189996044) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1153045214430625952) (lf 9445732879214366670928) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3252619)) (node (node (lf 6375596047) (lf 8855274908481676066840) (lf 6375596047) (lf 6375596047)) (node (lf 7121298999747529801888) (lf 114358739402766) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 110621361578709332567834702) (lf 3326257))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 130304812916909) (lf 9298276011418640646208) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 9445624766435030515744) (lf 14430134419) (lf 14430134419)) (lf 140754200461496)) (node (node (lf 188435) (lf 138550008963196) (lf 188435) (lf 188435)) (node (lf 1564857) (lf 120955406614536) (lf 1564857) (lf 1564857)) (node (lf 69825364451415) (lf 8707854098070271393852) (lf 69825364451415) (lf 69825364451415)) (lf 1153061709118423230)) (node (node (lf 1270064576834289692) (lf 98967723868206) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 7084401006900703232156) (lf 8191345237617185357836) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1892455) (lf 1933420) (lf 1892455) (lf 1892455)) (lf 3260685)) (node (node (lf 35736342749209) (lf 7084360458003596869660) (lf 35736342749209) (lf 35736342749209)) (node (lf 15302557828) (lf 129751902421006) (lf 15302557828) (lf 15302557828)) (lf 1974385) (lf 3440961))) (node (node (node (lf 13355835527) (lf 11678081070) (lf 13355835527) (lf 13355835527)) (node (lf 7449468967) (lf 5460875831733246869512) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631495) (lf 8781641058972081029152) (lf 122609976631495) (lf 122609976631495)) (lf 16846250171)) (node (node (lf 117110136316053) (lf 1144037459983581280) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639513) (lf 8781289767206029213708) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621479638) (lf 129755660517446) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926889525313)) (node (node (lf 51129505521685) (lf 117660629778496) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575599) (lf 7674512145478718750734) (lf 12953575599) (lf 12953575599)) (node (lf 15906726115) (lf 9445804944504986124382) (lf 15906726115) (lf 15906726115)) (lf 3162395)) (node (node (lf 123708011454623) (lf 9150341752166807830558) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453641) (lf 8707709960891962720276) (lf 44535120453641) (lf 44535120453641)) (lf 141303419363537) (lf 3293521))) (node (node (node (lf 7379454317793297612932) (lf 864774700667502616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695688745) (lf 8117288043145546956808) (lf 62125695688745) (lf 62125695688745)) (node (lf 16846151899) (lf 108863462883376) (lf 16846151899) (lf 16846151899)) (lf 141304224768221)) (node (node (lf 10671546515) (lf 105563585773596) (lf 10671546515) (lf 10671546515)) (node (lf 12752224443) (lf 9445453618654073847820) (lf 12752224443) (lf 12752224443)) (node (lf 12987084341976450695200) (lf 9445795924111591833670) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304224686305)) (node (node (lf 121508719730837) (lf 138553498501216) (lf 121508719730837) (lf 121508719730837)) (node (lf 70922862469153) (lf 8191147080333092323342) (lf 70922862469153) (lf 70922862469153)) (lf 139104127639725) (lf 3227941)) (node (node (lf 1368103) (lf 9298167911833444024360) (lf 1368103) (lf 1368103)) (node (lf 15705260170) (lf 120956211920916) (lf 15705260170) (lf 15705260170)) (lf 2007267) (lf 3514795)))) (node (node (node (node (lf 729663413244969092) (lf 3391859) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 97318121824393) (lf 1135043457082949752) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353737) (lf 8191201133424225517600) (lf 132506252353737) (lf 132506252353737)) (lf 16980549845)) (node (node (lf 1216014783430770703) (lf 1008893187278503966) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639445) (lf 8191291192222633558024) (lf 3825639445) (lf 3825639445)) (node (lf 139103322218653) (lf 8707755018878469062716) (lf 139103322218653) (lf 139103322218653)) (lf 70927023726687)) (node (node (lf 720660063086346376) (lf 138549740404776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139100906021045) (lf 8117504218126684389388) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369789603) (lf 8781713142954398154832) (lf 15369789603) (lf 15369789603)) (lf 3326211)) (node (node (lf 122606352326799) (lf 7895918118056491204636) (lf 122606352326799) (lf 122606352326799)) (node (lf 9445602264933327044768) (lf 120955809267726) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 140203907735787) (lf 3408183))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 129754989985965) (lf 9372081019704308629600) (lf 129754989985965) (lf 129754989985965)) (node (lf 51132995624981) (lf 8707800039481580060704) (lf 51132995624981) (lf 51132995624981)) (lf 8389615707)) (node (node (lf 115458788458643) (lf 1135009370007896122) (lf 115458788458643) (lf 115458788458643)) (node (lf 1564823) (lf 129751499767816) (lf 1564823) (lf 1564823)) (node (lf 105784551419033653416149022) (lf 140750105870396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841401)) (node (node (lf 2214830101) (lf 131953073193006) (lf 2214830101) (lf 2214830101)) (node (lf 9298023808193998979228) (lf 9445723834631716569100) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1612345298024710182) (lf 140753327095916) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3211535)) (node (node (lf 53330676293661) (lf 7896071240443822080028) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 7305631310497920057364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 70926084202577) (lf 3211591))) (node (node (node (lf 22541666164743) (lf 13422911560) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318524477583) (lf 78074452492296) (lf 97318524477583) (lf 97318524477583)) (node (lf 118211594469526) (lf 8781650066171335786528) (lf 118211594469526) (lf 118211594469526)) (lf 68727732019293)) (node (node (lf 7822230220957885309074) (lf 1144050654123114616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622837) (lf 7674512144379207122956) (lf 16711622837) (lf 16711622837)) (node (lf 1144036915530088606) (lf 120959567364166) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926620958785)) (node (node (lf 33537050976269) (lf 136352327729216) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819325087) (lf 8707529813608332689422) (lf 12819325087) (lf 12819325087)) (lf 1126030764565946594) (lf 3293467)) (node (node (lf 864779649745649816) (lf 6862972514117985091624) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 114912455614601) (lf 8117459186528457113620) (lf 114912455614601) (lf 114912455614601)) (lf 141303419347121) (lf 3539287))) (node (node (node (lf 1171595) (lf 94568470110236) (lf 1171595) (lf 1171595)) (node (lf 1369155862660497448) (lf 96766150443016) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 68725987057749) (lf 8707800048277673082928) (lf 68725987057749) (lf 68725987057749)) (lf 139105067049149)) (node (node (lf 14429642887) (lf 138548935098396) (lf 14429642887) (lf 14429642887)) (node (lf 16778772667) (lf 7305757406889440149516) (lf 16778772667) (lf 16778772667)) (node (lf 123710025212065) (lf 1704016) (lf 123710025212065) (lf 123710025212065)) (lf 141303956250817)) (node (node (lf 990895282853224596) (lf 136355548954736) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 106115691323553) (lf 103363622961166) (lf 106115691323553) (lf 106115691323553)) (lf 139104127590573) (lf 3457321)) (node (node (lf 11342766243) (lf 9298275998224501112872) (lf 11342766243) (lf 11342766243)) (node (lf 5436465167) (lf 130851816718356) (lf 5436465167) (lf 5436465167)) (lf 1859795) (lf 3457383))))) (node (node (node (node (node (lf 548871) (lf 3309933) (lf 548871) (lf 548871)) (node (lf 15503515811) (lf 864793394579767354) (lf 15503515811) (lf 15503515811)) (node (lf 6375989263) (lf 8707863083279293595668) (lf 6375989263) (lf 6375989263)) (lf 8121131093)) (node (node (lf 147336437276676) (lf 864776894858919964) (lf 147336437276676) (lf 147336437276676)) (node (lf 132503030849709) (lf 8707709954294892953608) (lf 132503030849709) (lf 132503030849709)) (node (lf 12839366271999406669852) (lf 130853695766576) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224522429)) (node (node (lf 31338296188937) (lf 123155906297886) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064504349) (lf 8781496932788888633356) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890896033) (lf 120960238452816) (lf 123709890896033) (lf 123709890896033)) (lf 9482770506747171569856)) (node (node (lf 2214846479) (lf 139654889193596) (lf 2214846479) (lf 2214846479)) (node (lf 106115557105825) (lf 108861181181966) (lf 106115557105825) (lf 106115557105825)) (lf 1135039063399366828) (lf 3309867))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 101166412513416) (lf 9150593972437638709312) (lf 101166412513416) (lf 101166412513416)) (node (lf 131956429430984) (lf 7674737335355692335136) (lf 131956429430984) (lf 131956429430984)) (lf 206716776947828)) (node (node (lf 95667109314694) (lf 102266125246522) (lf 95667109314694) (lf 95667109314694)) (node (lf 103366442524820) (lf 120955406614536) (lf 103366442524820) (lf 103366442524820)) (node (lf 1135028616763703452) (lf 122058407919676) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304358887647)) (node (node (lf 3959676957) (lf 12886310976) (lf 3959676957) (lf 3959676957)) (node (lf 139101174472885) (lf 9445669791436188024844) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 129757136912476) (lf 1876069) (lf 1876069)) (lf 3227913)) (node (node (lf 999887088878010510) (lf 837764099160358940) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 15369674953) (lf 140747018862606) (lf 15369674953) (lf 15369674953)) (lf 131407411994799) (lf 3178813))) (node (node (node (lf 4764852231) (lf 3211649) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 5460866824533992112136) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 1310752) (lf 14832803989) (lf 14832803989)) (lf 17114833147)) (node (node (lf 86321931657363) (lf 1144019867797536832) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639449) (lf 9445804897225986129928) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 114362497499206) (lf 140202833862871) (lf 140202833862871)) (lf 70927023808577)) (node (node (lf 4093878293) (lf 131953475846196) (lf 4093878293) (lf 4093878293)) (node (lf 8523358271) (lf 130851279847436) (lf 8523358271) (lf 8523358271)) (node (lf 130857387475110) (lf 140752253354076) (lf 130857387475110) (lf 130857387475110)) (lf 3195157)) (node (node (lf 10625756967207516225560) (lf 8265105201110486532124) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 127008023044231) (lf 8781370836397368541204) (lf 127008023044231) (lf 127008023044231)) (lf 62129722499121) (lf 3195211))) (node (node (node (lf 9740205152083657170950) (lf 16644137080) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131404458745999) (lf 8117233999950018412552) (lf 131404458745999) (lf 131404458745999)) (node (lf 761947) (lf 8781713116566119088160) (lf 761947) (lf 761947)) (lf 70926889361469)) (node (node (lf 2080579607) (lf 105563317338136) (lf 2080579607) (lf 2080579607)) (node (lf 16711622825) (lf 7305631306099873546252) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329681) (lf 8707863110767084290118) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002305)) (node (node (lf 103914654638229) (lf 138551887888456) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 8117288046444081840142) (lf 1581121) (lf 1581121)) (lf 1639371844329750628) (lf 3211553)) (node (node (lf 1008911880453062808) (lf 8265006128515753967656) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 745539) (lf 9445624759837960749076) (lf 745539) (lf 745539)) (lf 9445818464107209818288) (lf 3342685)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 1080969475228827712) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 140747421515796) (lf 62128917192783) (lf 62128917192783)) (lf 7852564533)) (node (node (lf 94567463469188) (lf 1116978478823964700) (lf 94567463469188) (lf 94567463469188)) (node (lf 132503030833321) (lf 8191246156226359771144) (lf 132503030833321) (lf 132503030833321)) (node (lf 139103322218715) (lf 129754184122416) (lf 139103322218715) (lf 139103322218715)) (lf 9445872513900345131228)) (node (node (lf 88520954929301) (lf 95668786282536) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723839311901) (lf 8117459182130410602508) (lf 68723839311901) (lf 68723839311901)) (node (lf 1013431976714698912) (lf 122059750096976) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162371)) (node (node (lf 34636831121423) (lf 6862999526919656341528) (lf 34636831121423) (lf 34636831121423)) (node (lf 141300197695665) (lf 114358739402766) (lf 141300197695665) (lf 141300197695665)) (lf 62129856897071) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 163834346553390) (lf 9150666030031676768320) (lf 163834346553390) (lf 163834346553390)) (node (lf 14698586323) (lf 108862389141536) (lf 14698586323) (lf 14698586323)) (lf 206716776947768)) (node (node (lf 1543675923) (lf 123156846174304) (lf 1543675923) (lf 1543675923)) (node (lf 134153036538004) (lf 130851011411976) (lf 134153036538004) (lf 134153036538004)) (node (lf 69825498701911) (lf 140750105870396) (lf 69825498701911) (lf 69825498701911)) (lf 140203773386943)) (node (node (lf 6107389971) (lf 16644407416) (lf 6107389971) (lf 6107389971)) (node (lf 103915996946589) (lf 129751768203276) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906676963) (lf 129757271130206) (lf 15906676963) (lf 15906676963)) (lf 3178765)) (node (node (lf 1318945) (lf 1135001674567352348) (lf 1318945) (lf 1318945)) (node (lf 14228717700) (lf 9445723835731228196878) (lf 14228717700) (lf 14228717700)) (lf 1144046262788374702) (lf 3350935))) (node (node (node (lf 13355786375) (lf 10604339230) (lf 13355786375) (lf 13355786375)) (node (lf 7449485359) (lf 76974940848136) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 8191345248612301635616) (lf 1761367) (lf 1761367)) (lf 17114816747)) (node (node (lf 86321931657349) (lf 1080987063388209219) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120705081) (lf 78074720927756) (lf 8120705081) (lf 8120705081)) (node (lf 122610245099679) (lf 120959567364166) (lf 122610245099679) (lf 122610245099679)) (lf 70926889590897)) (node (node (lf 6241624093) (lf 131953878499386) (lf 6241624093) (lf 6241624093)) (node (lf 4228243487) (lf 5903624714399380570126) (lf 4228243487) (lf 4228243487)) (node (lf 909419) (lf 140752387571806) (lf 909419) (lf 909419)) (lf 3375385)) (node (node (lf 123705863954589) (lf 9372062967922403770396) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035945575462789254) (lf 103364025614356) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 141303419363565) (lf 3178833))) (node (node (node (lf 756688309476966532) (lf 702645114081869848) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176731410574) (lf 7305631303900850290696) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832853203) (lf 108863462883376) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672658419772)) (node (node (lf 10671562903) (lf 11544002588) (lf 10671562903) (lf 10671562903)) (node (lf 516155) (lf 8191075021639542636556) (lf 516155) (lf 516155)) (node (lf 53332555735073) (lf 130855172161606) (lf 53332555735073) (lf 53332555735073)) (lf 141304224751857)) (node (node (lf 121508719763613) (lf 126458870415456) (lf 121508719763613) (lf 121508719763613)) (node (lf 70922862567473) (lf 9445453619753585475598) (lf 70922862567473) (lf 70922862567473)) (lf 132507057873069) (lf 3326241)) (node (node (lf 160532187643908) (lf 9371810772940340330536) (lf 160532187643908) (lf 160532187643908)) (node (lf 1925339) (lf 114359142055956) (lf 1925339) (lf 1925339)) (lf 811091) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 3288670217) (lf 1080987067414872160) (lf 3288670217) (lf 3288670217)) (node (lf 1513271052884099144) (lf 7305757417884556427296) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16712114389)) (node (node (lf 1215997190170861574) (lf 837756401438113822) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1080969475564880040) (lf 9445624753240890982408) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 139103053766813) (lf 8117459208518689669180) (lf 139103053766813) (lf 139103053766813)) (lf 9335178535360133824700)) (node (node (lf 101715631349909) (lf 123156577386536) (lf 101715631349909) (lf 101715631349909)) (node (lf 11658900736126696718364) (lf 8781541968785162420236) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6913040483) (lf 129756331606096) (lf 6913040483) (lf 6913040483)) (lf 3260675)) (node (node (lf 86441664369572614550765582) (lf 8855301930079440338968) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9445602264933595545776) (lf 8707800029585975410702) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 110620845065368920025317422) (lf 3375413))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 130304007577741) (lf 9372062987713613070400) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 114359947362336) (lf 14698569875) (lf 14698569875)) (lf 16712106168)) (node (node (lf 679955) (lf 139649520590974) (lf 679955) (lf 679955)) (node (lf 1515687) (lf 8707854069482969071624) (lf 1515687) (lf 1515687)) (node (lf 69825364451359) (lf 8707863105269526151228) (lf 69825364451359) (lf 69825364451359)) (lf 1153061708313116862)) (node (node (lf 1270064576834273298) (lf 102266258800686) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 9298023808194401697964) (lf 120955675049996) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 61029808365639) (lf 1949806) (lf 61029808365639) (lf 61029808365639)) (lf 3293453)) (node (node (lf 53328528793625) (lf 9297969746852769595420) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630279) (lf 130851414065166) (lf 1630279) (lf 1630279)) (lf 70926084202605) (lf 3522881))) (node (node (node (lf 13355901063) (lf 12080734260) (lf 13355901063) (lf 13355901063)) (node (lf 7449600047) (lf 6936615357632695353352) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 9445723845626832846880) (lf 122609976533143) (lf 122609976533143)) (lf 16846119099)) (node (node (lf 117110136348821) (lf 1117024658312331376) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 9445372553860781031436) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708973726) (lf 130855172161606) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926889394241)) (node (node (lf 33537319477261) (lf 123158187999296) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953575583) (lf 81373390077966) (lf 12953575583) (lf 12953575583)) (node (lf 16846266603) (lf 130857722298476) (lf 16846266603) (lf 16846266603)) (lf 3195163)) (node (node (lf 123705863938201) (lf 9297915704756752678942) (lf 123705863938201) (lf 123705863938201)) (node (lf 180325276262470) (lf 8781496937186935144468) (lf 180325276262470) (lf 180325276262470)) (lf 141303419363505) (lf 3342673))) (node (node (node (lf 900812294652502150) (lf 900803497686532120) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62126769446959) (lf 87970057289736) (lf 62126769446959) (lf 62126769446959)) (node (lf 1126021967399051474) (lf 8707755012281399296048) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 141304224768189)) (node (node (lf 14429642899) (lf 123155772080156) (lf 14429642899) (lf 14429642899)) (node (lf 137451705696443) (lf 7305703363693911605260) (lf 137451705696443) (lf 137451705696443)) (node (lf 12987084341976450596896) (lf 9445804931310846591046) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141304224686273)) (node (node (lf 121508719730829) (lf 139653010145376) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241712) (lf 96766553096206) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139104396091621) (lf 3309861)) (node (node (lf 3154452519) (lf 9371954888128416448552) (lf 3154452519) (lf 3154452519)) (node (lf 5436465223) (lf 122055723565076) (lf 5436465223) (lf 5436465223)) (lf 2007251) (lf 3539297)))) (node (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 101716705222793) (lf 1144050656337707128) (lf 101716705222793) (lf 101716705222793)) (node (lf 131956429430984) (lf 103364830920736) (lf 131956429430984) (lf 131956429430984)) (lf 16980549813)) (node (node (lf 9961593105864873598982) (lf 1116979578335592478) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094074901) (lf 114358336749576) (lf 4094074901) (lf 4094074901)) (node (lf 139103053717661) (lf 8781541995173441486908) (lf 139103053717661) (lf 139103053717661)) (lf 14093889002893577404478)) (node (node (lf 828750302635278484) (lf 139649252048936) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916399599773) (lf 8191291194421656813580) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772475619) (lf 9445795929609149972560) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 122608365609119) (lf 8264852999531353325596) (lf 122608365609119) (lf 122608365609119)) (node (lf 9445602263833815416992) (lf 122055320911886) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 132507192090799) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 129754184654988) (lf 9298276037806919712880) (lf 129754184654988) (lf 129754184654988)) (node (lf 14832804051) (lf 8781587015776552484896) (lf 14832804051) (lf 14832804051)) (lf 8389615675)) (node (node (lf 1220629) (lf 1008911878976176192) (lf 1220629) (lf 1220629)) (node (lf 1368215) (lf 130851011411976) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664121374) (lf 9445795918614033694780) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841393)) (node (node (lf 2214830093) (lf 136351119769646) (lf 2214830093) (lf 2214830093)) (node (lf 1564735) (lf 122055186694156) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 122060555403356) (lf 131407143526599) (lf 131407143526599)) (lf 3244303)) (node (node (lf 53330676293657) (lf 8265006121918684200988) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 7674566191972782178324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 70926084202545) (lf 3227975))) (node (node (node (lf 40134926082057) (lf 14228217940) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015240155279) (lf 8707502788712033533960) (lf 105015240155279) (lf 105015240155279)) (node (lf 122060220711062) (lf 9445732852826087604256) (lf 122060220711062) (lf 122060220711062)) (lf 68727731888189)) (node (node (lf 7822230218758660702340) (lf 1144052853146370172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526441) (lf 81373255860236) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 8707854103567829532742) (lf 1843297) (lf 1843297)) (lf 70926084087873)) (node (node (lf 51129237020685) (lf 138551351017536) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325179) (lf 6936696425724523053070) (lf 17114325179) (lf 17114325179)) (lf 1941613) (lf 3326235)) (node (node (lf 1008894837821505688) (lf 7084360464600666636328) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14027399305) (lf 8191246162823429537812) (lf 14027399305) (lf 14027399305)) (lf 132507057660081) (lf 3178845))) (node (node (node (lf 1155085) (lf 94568469520412) (lf 1155085) (lf 1155085)) (node (lf 1369155863667154990) (lf 7305757404690416893960) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 53332555767837) (lf 120958090969136) (lf 53332555767837) (lf 53332555767837)) (lf 141304224719085)) (node (node (lf 7895918115861830975622) (lf 92369580261406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 103363488743436) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 129756331606096) (lf 141302345490641) (lf 141302345490641)) (lf 141303956119745)) (node (node (lf 990895282853224588) (lf 138554572243056) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 141300197744817) (lf 7674737325460087685134) (lf 141300197744817) (lf 141300197744817)) (lf 1135039063399416036) (lf 3162411)) (node (node (lf 11745435815) (lf 9372080988917983051816) (lf 11745435815) (lf 11745435815)) (node (lf 6375989319) (lf 140747421515796) (lf 6375989319) (lf 6375989319)) (lf 137455329886418) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p27507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b746408c7f18da3734712811f02ea06ac43d4e2585d2390444f48bf9c4a22fa724c2e91b1d391e7238afb1131391e03e80ef0c7606941b288c69c3f2bec427489d80fa2272702c4d91c8522765b98259190d21e603e835701f6069243ac875117e227443c48759c0a387c43a4e05837e3812711ce2510b5184630888611c4639247238e4d1095391e7218e491c4618440d78e4b1c8d390e0d7807d034e390a726c1af036e213c7208357072a0ca44294e4b85c23734069811e9c93184432d886587e2213425288649b9b006c007801301e63732723c61110c2196c1f884a110be11f463f4e238c2206bc430885b0dae389471181bf037a3904425884d01de391c08f46118c222bee03e818716e51846308884e90cb01ec57d46118c2206bc1f9807d1c1e3924436885b06ae1c040d28865057e09a442a85af0b22321a724c1af0c2218ec42d4e4180fa38ce15c82b5034918ee03e8e328c2306bc31d8c890d821844707886c8c231844427463b8d76184472081af00f601f44278e0f034e12ac436863b1c920d1c350884b107e06ec1668841109a1ec40bf82ff06ed39260d7807d00f603bc0d282b5023e391c4268afb827e050c57d4e4780fa03bc0d2833f034e12ac4368e350c761a843d88e45908220fa308ce4106ce06bc03d8183068a391435d8e21036605fc0bd82ff017e0344069885710be0b1430882a10f320dda722cc890da6060c7238e209c83390472284fb191238843698e479b92219a722ce411c87213c5bac07d0316061c5ba4e41835e01f470781a709f63224360886c9c7f1b444614e3d88d20654099439d857a0e7271dc1d9073538e605881329c6f020400181329c6b01f407780d1034a215c1ae835710b2357442d4e3386ae0e7415c81a49c6304cc717cd750e5d38b607d8e2b885a1172714c00f0032079c19380d89c4f0d8413482bf034920f63df88230e7d1ede3db87b9107938960d7801b001e004c03e8e23034e134c1b281a51b9a21840df884a9c47213c0dc88609c43213c0da884a9c3f06e4438489d836a06fc44e4e039c0622da70ec49d036721340d9884e863b0c743264e1b90b6219c363886c9c0722a436388b29beb0a241364dd38b9217142df8d1c919b0d8c2d648c19ba6233446b86dd1181374e6fa8dd30db222fa6e9c6db0dba233246ac8d51ba5375e30f82ac8ec30acc6eb876091ab380c46a4e1982c62f4a458c6cf1161385e32386b0836706cc42d4e15864e0b5c30f82aa91b3236436986cf1181236646c86db11891df6169877c9c2721a4369885a9c230adc1344e0f80fa132c0d34e0d85ae0e5a46ac8c70dba2352705c7b51c1320ac4144e078c361a4a702c1b71131380e36286c7117d380632386908efb086c316877d103220b26ffc2d705551b4636888d30da622fa368c6d10dba23126fec8af0da222d20d5c3650349069e0d382bd035537ee0e1873110661d9a6f9c3651be51c7e38f87b69bf32cdc09f8c508ea320ac3a84df786a60bd26f9c07d01f637ca3fec8190ff9206e30c863385ba18ca390c721103617c23d9c5190a891e663d988390f311e6e390879b05651dee415877a9b0f042c1598d870e9d205e40c88169beb230c36f88d0948f01ec530813f148d37ce26981ac91bb236c46e86c1118535963298d649be31b5c46d49df8a9a15a23ecc8410fb109be32386b284db09b415d826e824303cc0904699901e1d2a34ac6990be61a524d1c9a313be0c1c4f1464d8c9a0bea6f7c0f31bdb10b422d4deb8c2a373a6f4c61b0d2e27be2fc853293d7187434b437b86860dec1598d870f610e7e10385210a8504962f985fb0899047609282b902390e6e1cf82b50735279e4f789e70d8a27aa520c2e70c2e18da51fc2b50576089a517ca2f147e1b045204de782da379601a808c9bc7048c0908de182ca37726efc0d31bbb01ec019808c9bb70aec1cb4dd9806605cc046463985c618e23c5c0350761096e12d82b30f16375e415879e811f01ec01a808e9bab0b9c31c4dd391ba234436688c29ba31a9c27f85af07de1352114c2030a8d089611282b70451373e17386369b9b03bc07684d71b970fc400e4dc985d218e26e3c2e90c6d371603e80a69b87140426d4dc1841636fe28c85429b7b18543184dbb8052020c6dcc27d1b6f1cc4419878e9b6b01f405280a700e601c407d836105ca359a6d9c07b011d36c6418877e9b5f04145ff4dad8e6a36ae40787e29b53061c6d3c047080602626d2c55303d6081c10285ac8e371c6c3c34da38aa60fd26d0c5df08491dde3f687769b3f17442a985809b3b35c41164d9b90661e026ccc2510135365e39d87709b2b026c6b8cd710f011c5601487149b2701040324d918a9e093c1164d8f8c2618d26c6c07300e2207617282228eeb20e440e471583e21dd438a873301051eee41887ba9b1716ec2b34d898a9a159a6c3c8410f35361608281c29b071dfc418872e9b03011c04d4d7f8ba2108a067c3650c8e033a6bec09b1af70f941164d798e5e1cee418873a9aef044c1604d7590621d526b9c7571ae320cc39e4d6f84b208b26b6c8070fda1cda6b5c7331ad3208c3ba442988521142067c4cb0dca1ad2063c0c7019e00726b3c203058135961af82fc80db0b94079845d0242013c03683cc9ac7080c2a14d6181e6116a6afc05707a13576162830106ed) (q (ReplayFast.packedGroup 6 0xfe464c8e7915fa3afc0a1813d192e2f347598ca109e60dd47614ebf87f6327c1fc8c9907c604cc0588bcd1d7e325c7598ca109e60dd40e24eb38d4e3aca75fc3e309de1222759c46d02e613ec2518e9f09a939ee6e68a8d03063acc73d8c2902823afa761c1c70502017c20d476b901e1daa75fc3e507c63afc760ce370ad13afe1b68cf509e607143b68ebb8fda1e4c74a4eb3951a060c75981411d753af63c7827e9d770db403e83e51d6a15a45498049014e3ae61238e9304fe3ade3bf88310f193ad61f18e379c6e1ffa759ce5f14de1ffc02488310efe3a4c6e24ea98296388a73dce7b1d5205041f28eaf1cd53ac641987e09d5f0db4756c805101e1eac755c2ed06253aa6546818307c6397c61587ff029e38da73dca8d1cf60f9473586a708da13ec26a87ff100220c4419878f1d1a04e63aa846d0342060c1f182ed027204d4058813b177a128c74fc44108b93a361b68e949cf70fec66b4a8d87fa2a345c04e67841e01ba546c3fb1cf60fe41f2807d151a32646508c9d193e399c2b48e87100a325c40787e31d1a305c2818e9e9d1b0f8c277814309112a3603e83fb1cf60fe45468e7d1d1a2a3c54a8a971d4f140c3538e9f89b2136c23980a51d3b014422e4e8d951a0fe47468e9d19c93a361fd83f91cf63a3420582710d2a17ac4bf4e9d87f60fe473d8a8d1d1a01f42818e9d014a02a40298051048e3a7c35384d91d4b136c751c47308b93a8617689509d3f0f941f18cf3070215a40f281e30ffe2004401810102760594418883310462f943aa878f0e9202c401180c104fe0c0409b4e9d87f63a1435384d907de33b403e83e507c615a473c87ff100a2c3c418880f029e1dfc3f1848b08763a4c05585b3001a014c74dc7b307693a367378e851d123a1c6738e7916213a2667a8e7916313a166798e79162d39be03e8e63001a0292546c3fd07f639ec1fc83e507c63a3403f8e731cde3a145498e8b0ad23a6c5464e6f9b9a30a474483e506da39bc74e85689cdf337c2778e6e9d3b0f8c402880f0fc633742778e809cdf39bc66f4e9b89de056c74cc8051b561222744cc2907f639ec66c836d07ca3a243538cf31d2f15a440088330f1e3a5610b82809d270f941238e9185da08ba747c46d09b13a3603e8c2d06da39d4736c8330f1e39b2745ca8f152a2a5c743c46d0d4e3a1a616c3f907f60f9461a8c2d1866391c3538c2b1d1311b4743c4fb09b13a165b08ae71ce629ba73dc3fd1cf62e02741c3fd170139ce03d8e729d03056c2444e7b9cf601ec1f28cd50ad22004419878f0152091c13f836f192939ee1f28cd50ad2201c3f6873707fa39ec5658e7f16f139ee1f28cd50ad2201c3f687371cf639f45258a7f1cff052c0424e7d80fa39ca73dccd5161a39e60108e529cef01f473a88330f1e09fc14082470156012410b8a929ceb01f472d8e7380920292738c157010939be64e814f07fa2e2403e83e309121f943f687931cdb09fc12380a89cd715a466a4e69893a257a733cca10d4e327a732c3e50ad2339a731c07d1cc305b40464e5f87ca15a46184e5d8b3a179a72dc73110020f942b48a93162a396601080829caf106c1408e559b1e1f52729c3e51c3d394626f84a49c9f0bb46114e4d82de079a725c02100c9392605680da9c8f30c470e8ae69c8704fc46e80b11c611d6e407875a8ec3175c2d740eb826a04dc0758761032d39060428e3f8e5e38de41887551c6b0bb409a4e278d4e1362712c04f07b60f32711c7ff100e20c43f687550e6e38da70fce130105387633681631adb15a41c8cd6d01090e061c083910581384e6b685689c0b348c2778c449be3046c0384dcd87f23342386c70d0b4a1c1a6c7c7ed0f252dd60ce84d695f7359c1e648df806e111c1d748dd804e054404048db80e601c4172811e91b306640cd82c091af13bc20d48d1804e021c6b68566918f1fb440348c587de135a2cec59d07e9230e07b845a917f175421248a191ba228446286bd118d228636386d311bd227e46c88c311b61b5446b46d19c7e1b446f888d0835b0ae415a81ac913b384c433487991322284369889e90cb13f425247cd8f9a0fb242bc083082a211639c87af0fad0d761ae82f48e4f229c09388928e3f020c39980650c77208c3934611832a213a196c23b10a505ee30888690c7605ec0d7832d0e3e0e6a31dcafb02f606bc422863b0e3f1c7c0bd81af0dce0cfc721484590ca1c7e308886915f605ec0d786f90c7718ec427433f87e2136443c84d482f718440bd886886431cf40d5c833100105ee0d581af02f639041908857035e01f41f881a709aa03ec0d2835d067e12ac720886110b621b442c81bd037e190c426884b0d42047c422871f1c69215e35d8d8f11a90c86308886902f606bc0d98e4103560fcc1908c890dea16bc44e885486431aec6c78e1a836701f4713417b835605ec42d8c890c2221b43638e2110ce3924434417b83560fc4702885b1c421aec30881af00f6390c42781b310d213ec1a2817b02fe0c8437880bf01a6034417f885910ce217c42b82cf0c0e357428ac799054106ae45f8611035e388c70781ab10d21b9428a41ab835e388c707861103561b9427f8b75114122fe71181af1c1e388442d41ab835e06ac7078e1e8a2b06bc70e851483571a6c0d788bf1c8e322427884eb035e01f40dc81bd06e2) (ReplayFast.packedGroup 6 0x37346604e5b9c4e332c2028cc49c4f0fec1fc8ce89c031694615c241141d007e00f8c94982f02c40604a8d88da3a1c70084d88fc3141c210401f803e2e042038cd118562a34280842518561f84546801f1702305c2048cd70baa1a5449882710479305e03d8271152705b466d4a8d951a330204ac09504fd292e2818e268fc330ac00f8a8d1cbe1f845258409080e2a4c72d8c169cef1abc26c4c1784e2090460b8853125a24c449386bb0d2a141c4958639125e1b1449986470b3a0d6423686b49cb72a3400f8e5f0fc2292c203836f182d2a4e5498e538a0e33ae1ef8420982f09c41208853125a24c460b85d519d61a54126846d1cd6248260bc27104da09344904a4b87ca2e245658e531c3a009c5c18ec516a51f8600f8e5b10661e3c76c8a8d003e30ac72f8e77080e292c28084090fc20dbc45f8c169db309fc1268e769daf090417a8a089dab1754769c6a70b5d3b462ea8ecf848226b2766c5d50d4e3a1c38484d90e16192c75ac6130d2d39de5c48acb1cf2296272fcb0b029639da615cc2b0282007c5b08e5f0ffe20c43bf8eb49d9700b40464c2b9856007c765824d17013b2e1b683e504fe3b1e3c7878190661e041164c2b803e2a346138b611cbe10244008805186620cc407878f0fc630ac61a836f1d8d3b2608080609d8f093413f4eb5849a211a748c24d17113a263aa8c929d0b324c6ba87fe9ceb211c40185688f5320cc3d44e6b8b3e0fd2732c2ed108e0c4c3bf88310f4d398e27184889c8f111c06d4ce385be0e5a57ec3e31c45211e1f28e90900736c43ff401f803e325225dc75f0ad21ebc404401f803e01f41388ec7151a007c25d83e51006060c0ce88471bc22bf47328569080a2f8c6798c930eaa20c43c68c9919ea328628588be95fb12ec00f8a8d1006060c0ce88471bc22004419878f15fa326603e86bb06de09fc12380a7001a398c0468695039a257a57ec7ff10621d54672840515fa324e1f18e3895fb2bf45f38c2f8a16109257ecbe50baa2f9a423c3e507c63b046644803951a007c25d807d07ca0f8c7398e6f014a02a40068039048e200c0468165108e15a45f180b11d261e1c17687ed0eba04da423c3e310022014419880f0f1e1f8c13f836f108e137c285848919c5211e40088330f1e09fc1b3842103ca04041e9880110661c94545806300462f82401ce6f1ce60f941f18cc91c8e2a24661856906ce1ffc40188051062208c40787550e921f8c24484df03c607940b2810117b202c401181370602030200fc4bb151a211c64e8afd192639e47298a7f003e009c0248c2f179929be08a8070908f29bc4234c2f822a0f7c0384a6f82962c4a423c3e507c6211c0c18eb50ad2390458a4847908e12ec5468e7704e239ac73e8a6f06de292c2838405084a1f842ea8c179d122a5a588c24112592a4e1f28cf3162e38746704a6f9cfa292c20287e1048224b449885d50d29292e6738b111cf22a3a423c4bb151a39dc03e83e5033a140473a80a5015239f44198039048e1c943c7827f04fa0d9c0f2810108420f4c4238a4b0ad1211e58a8a930042018a3f0ce8515291b8608b82c0897701f4546827107ca30bc53787e11932327460b8c930ad220044028833101e1d9c42387e31d8e101464f8ec919420dd427586e109760712764c3e30baa109426f85050912325a3f0ca6f00fa09c43f08ec78276336e11e80908fc329bc5468c2f19b63b240c18cc106da01f41f283e31d6a39942b4840519e63b1c0e2876710661d5c3f08133091202c466f8dd917c53b2666d836d1d7301f4736ceb90151391e03e83e51cda332266dce5f0ffe20c43aa877f19b6060c7234c2b87c6175421284df0a0a12246154e4787c638d266dc07d177b3a4c0544a6f87ca29bc64e8afd1cf215a453f87ff009220c46e2877f048e08b2537ca8d19b605041f28c2718622b9c723815d1cf230ac5de8a6f1d8b0f7c46f4cdb985e2a341f28cdb06da39ac0c18e771d8a39942b48405162a33cc042873110661d9c0e28ec789be13ac45f8cf49d8b0db440088330f1e09fc140824714963b0e0248dc49cef0f946648d6d161539ae03e83e51cea20cc3c7827f0502091c05580491cd6292e40387ed0e6e021410b8a4a9cd715a473b4c2f9cd630bc09d8ec3182e377409e8bcc9d8730bc09d8e6b1bba05040a38bbc9c6f05046134c2f87ca30bc64e8569100220cc3c787ff10621dfc3aa8e6b151a324c60b807d04e20f8c71b8ca107360dd44af827f0d2a091c6ec80a9179a060c71c4e3789fe10942ea8d91193d30be61781a31c6e0db413882f505da252c4a789510dee0e6a75fc43b091538de617818307c638dc72f4c2f985e0db475f4e6d9cda15a275fc07d0152091c13f878f10661ea47554e6d9cda2002754c4ff084939ae7358e83182e04fc57e4e83829605045734e6b961a0f9404287370fda201c7354e7b901e1eaa66dce5f07222b9a39cc7af0e712a365468e8297bf04040314a8d951a060c1fc83e31cf6067464c8e650ffe20c43aa8bdf1d522c425efc07d07c60bb409a814f028e336c6ec8bde9cf701f4546818307f20f9473d8c99193a305c0d085690ffe200440288311066203c3aa87670fc63b0c53f8ec515fa00b475f813b01193b161f1813f1c453b0e1f28569100a203c3f1880110661f443c787670ffe20c43aa83fb193e))) (q (q (ReplayFast.packedGroup 6 0x2c546904e3f88da0fdc1f28c410cca0dbc2b48805101e1eac1fb8eab0276051c2518447177d30ce20183f707ca38fc6198acd172e2d8c5cd86651c2639c271fc3ff07ee0f9468a8d110cca384c7364c3387ee11b45f8836d186638b65918e710e6e1fb43c9827f048e2c2c0c18b9898670db41fb83e51866060c61a86651c0315a4402880f0f5605047554c3597322c9a619c36d04e210041fb83e5161613641238c330cca15a440088331d7930ce1cd8e011a412fc61f28c3d18822ba43328569100e1fb439b8e7e96ab007c200840307fe0fdc5aa8d11172e347461e8e8706da060c0d0814117322c8c75981c917e2196c649875510621e9c7554b9982820f8c71f8e7096ab007c200840307fe0fdc1f28c330ad21ffc41887551c5a30d45c98b9916c611b43538e8709aa060c07d8eb316aa054c6494c35986a0f942b48805101e1eac3ff88310eaa3a24748c14106da3aaa745c07b01513a2620083f7187e3a1c0c181a11d662efc0a38c929c5b0f946198569100e1fb439b801f1c5a39b61ff83f7163e39c461d4e2d803e0f946198569100e1fb439b8e2d0ffe20c43aa83f707c63a1c0c18e6d028238d218bc3e31ce205046498133062e070456e80ad0536040406e4e6d95d2052c57e4e2d88020fdc61f8e71164933c61ff8cfa9867196c00f840108060ffc1fb8c3317262e642368e2c9867007c32d840107ee30cc61ac3ff07ee33ea619c1c91a011d1e35387469863141c2368e8909412f9e07788da92a7256c20e8952971b121c5c4ceb10fa11e4640088330fa11d1e384870305c60e540d1826709b20fbc2d741c99d0e06843c8401f803e3252034c8330e8d019e034800100cd025608081e4803f335400f809503912d8615e8394812b025466a4b15962a128209cc445087e1d2a04ac139003e199404a850519b1025600f8139012a19945b08cf108492d8666b840519a12c562228a97887e2b2a04ac139003e39b404a8cd509f2196c23684a502e605b4250813b0cca2c541b68b61171a2f9c0c38cf719d62a5a5b0c65b09f211b42508b8b1d152c5623684f9186a2d842048b8b18650256736801f0cb604e427c846d094210ec252813b1dbe2e2458a80850e6e1fb43c9809518620db4748827e812b2c5409d80850e5e20c43aa87370fda1e4c0b48be3004e02c46498edd01293b8626a80fb08b93b7e33284f9084a3a2c678c5d519e13b76182830d1dba03143a4c8230e913b761f18ebb8eb23a7e05881369d172e042048cd69cdb04e427c846d003e196c2508e6d08423a0c0c184a502e604ec745836d07be2a2c67b8bda8fb720ac3ed4e9d83fe09aa745ce8918513a0e03e8e829cdb04e400f865b09f211b42508e6d1d1301f423684f9033a3a0e26b80a5085a3a72736c01f0cb604e427c8c2d88da128461684a49ca3021475d87369b9b1aac216807d08ba0afc028826b015504e609c8cc0952701ec5494cf7820a324c0e08ced8eaa20c43b24b8b9d0e2b9e3538ae68273007c09c81c919a921961408e5511ad07263368cce827304e403d8271152607223b7c46d10c907260e48dcc8e5301240168072881b1ebc3b741c987f60ff400f865b08da07245c48b8b0cca39420e4c3fb0272007c32d83e30392060c0d0840d0cca30c4279814115121d9c41987571c691036236807b0e521e4461a836d028210345f38173094e11242208acb8e960fd2206cc930eaa20c43c68765050207041078101020a103454b479188da13ec35384a10ed338ac26a474b8ab615642ff472988da33dc61984fb06da0504252817317ca324c3aa88310f1a1d9414081c1041e04040828a95081b0124016806e8393007c32d81390392199466a41c983923a1c61a836d00f639b20e4c3fb07f239cc745846d00f633dc61984fb06da1294250813b02e610ec5f281050162008c06187490e96208c40787910ed21ca413f81c9048e1034055803900c504e600f83e502722b2c66e8e1d19d92c660ce8a4a962f060c71a4b0b80fa02a2565cb150cda2c3a544c36d038904e600f8139159637346648b0b198a101c5448b7e908f211c17687850eb604d2544c665199a142432d83e5162e052c73f87370e5e1cc43f688311066201c3c987870eaa1c942b38b190a4e2a240c18c9317b2397e0b48bdf888e12a2544c07d0a1239f40558a89001a00e4029805100420ed41d88381092a0f4c5ef81e0962f196c1f184a5094204ec0b4843b162d2b2e32d83e308da13f425284a1027605a421d8acb16162c5e72f8bd8959711b41fe83fb162e2e245658b8b16a619940428b8d0e5e292c41881831d112c5e1fd83e3162e199458a8be31cbf021401380b10e5e1ccc41888230eaa1d2472f4b17833a39f423684ab07c62c5c745808500421cbc399883110461d543a48e9f1d0e3a0c5f34e9f87c62f94741c0b11cbf04dc18480c496330f94123827f060a08ba58bcb1914962c5a09cce5f198233541fe83fb08da007c32d866502722e2c728cb8d09f638b674386a709422b9e71684d482733a0c1fd846d003e196c03e813915ce0db473887370e621fb441987930ece09fc12380a90306071426f8e51094230b6223817895cf11b458c8b1709f63a1c35384a50942068426a8e9f02f104e61fd846d185a2b9c61a8c331cfe13ec353872f09aa20c409c4edb87363b6612089269cbf) (ReplayFast.packedGroup 6 0x1e1c55c430f815a007c2008403061e2e9403d846d09f2136421280a91d060d8c25087938dc609ba187c01f0802100c5db801f080239f41878c6716962b0c3c3c36d1ca10c3e73e801f08020f941878569100220cc3c7836b15e63a34529436b87ca35b2187c0ad08da13e426c84d7003e1004138865b0cca12841878dcd16990c3e05684f908da135c32d84a10cca39f426c801f080209c41878dcd158d0c3e05684f908da135c32d84a10cca136400f8401010a1cdc3f68793061e3a34635430f84e23732056c01f07ee02b465140eb833a1fea056c01f08060fdc5c780ad003e0ffc1fb827101d60dac187819d1526053c682436b815a03ac00f83ff07ee09c41f283e3061e060c0ce8d11152634143368ec0861f02b4075807d003e0ffc1fb8e6f0152091c1b583e51a220c3c682436b803e0fdc05680eb08020dac3c38eb88fe720a468486670fe520a6332866d0ff634323c3c07d015a02a4133801f07ee0dbc3c387f28ff701f4753478785ea091c13883e50f0e39d23f9c07d014a014468f85030d4e3a9458c4787860a08f4492470190561fea1b5c07d0152091c73783e51a3a342c187c66d1ce903ae056801f07fe0fdc0758183033a2c7c0a583e31c8103ae00f80ad0e020ffc1fb8e7d01d60dac187814b14990dae0a58786861f0c3c1b5814b163d0dae4148e870fe60daa414c14b16451fce1f286651d2d1e563d787948bcf078c0ef82e1072d0dae0a58b26861f39f41b7830f149a2a7455281631d0e2a6a187c30f06de179c1b587871cf2058c6844787829e2c722f3cb1f1cf234421b5ce87164e39e468f40eb815a39f400f83f70e020ffc1f280eb149a2a74550836b1c3a2a6a1b5ce7d07ca3a1c55283698cca35b2075c01f01d60fdc1b5801f015a03ac1b483e51d2e0fdc1f2866d163a021439b87ed05da1e1c118436987ee0ffc68783f70e0213f4236836906d73944591436987ca3a5c03e87f081d702b473e801f07ee1c0403e83e501d60da45268a9b1c3a2a821b4c01f015a01f438083f71cfa03ac1098d17003e0fdc73c8b2084270fdc18a866d1a2d03ae1b783ff07ee03ac54e8e87154903ae1b4836b06de0d9c1ff83f70fe62c7c6888d151cf200842848085060a1cbc398883110661d5439283f707fe01040d7840307c603ac09b8213016201842f38bec8fe70dbc1fb84fd08da3a1c68f8b271cf21fc632d8b148e0310041fb8b2502960f941fb84011a3a2c941ff8d13033a39f4551802101061cdc3f6873110661c9439788310eaa1e4c73c8e1d1a161c0474a47ab885a17fa380c3ff08020fdc68984fd008206bc20183e306ce0dac182836901d604dc10980b100c22fcc2f3c10102d20782056c01f015a179a300ce990ad1179e1fb8ca2815b007c1ff83f707ca179c0568d051a2230ec336815b0c011bbe176831787c63b72056c01f015a0fdc67f40ad8bce007c18b80ac8c033abc2b4431782820db41f2831709ef3ab42b443178cda0c561fb8cf8815b179c00f83f707ca0f8c61c866d0ad21ffc4008805106220cc40787550e4a1eac3f180ad0306053c71a40ad803e0fdc2f38c39029e3aac00f83f7080230fc1b78c410d4e0da41b585e718720c5c1ff83e30916122421d84df09b211d405684f70fe61fc44158841105220fc35189d1139a1bbc34b89cf0c0218aa056c3f706d20dac2018b631ce629c402083ff07c605f401982ed062a03ac09b829b042602b40018ec901bd0c5e2f3801f08060fdc1f28317159a2e4470e8b96862f007c1fb85e7137a0db4716801f07ee179c4de89c306da0f941f18701030605fc4cd866d0ad21ffc4008805100e20c4419880f0fda1d543b387ab0fc61cdc75f831693372e6458e4701803e0fdc2f389bd13860db4138824113361c041cd8695142619943368d0c8e0305fc4d4870113591d8e3fa8762933709c41fb8401137a2704585824104ce270c1b6817f1335270e0ab815b1639266e4d4899b13560e540db82e1131127061f28d0b1c3a2c924dec3e5187a30e470e8ae88bcf2d545cd8513003e0fdc67f801f08060fdc5c7801f17e2050400f8b5517262e6c138839b17e20db4236807b08020fdc2f38c35099228944e189bd07ea0eec2cd89c0944b01ec1fb849d1a0619945188a2507ea0eec2cd8a2c986b0db42368271073601ec61a89c307ea39742cf855b09ba02ac028845d0bee10b434884a6986b0db461a8d0297e30fdc61b4b9b803e2d541ff83f709f633ea5c9c4df08060fdc1388b9309f60e6c5f88acd172e2d8c5cd815706da23d461ac6651cd12fc626f8b9309f60fdc5f8836d186a2c8c0ab8e011ce130d61fb840109be2e4c27d8bf106da11b413883e51c7e060c61a86650ad2200441987671cdb05045444e3f87362c2c0a0807d0bce09047358a0e8bcf34842f38665138612745184b9388060ffc1fb8b1f172630ec0ab836d1cda380639b87310fda20cc3c9876704fe0714619c24703062c2a5aac01f08060fdc1f28b5518662e5c5b18e01173530ce1ff83f707ca30cc68a8d1118763806332836f1c0130ce61983f71c7e30f41b683f70802347423683e31d16060c0a08ebd0cb60bb476ec313026a35d43d34ebd87ee100468e807b16293a2e03d84d91d163a462d483f49c7f11b461983e51c7e3af42b48805101e1eac7484ebd80f610041fb865b0cca)) (q (ReplayFast.packedGroup 6 0xdb45248d428edb10942ea8d308ed3270c69144bb8cca19b46a143bb809200bc037430f8d52099c2d741c1803e0ffc0e481c1027609c4381830f02ae2caa187c01f03920c3a0e0c1c9015a007c20183ff03822e7c1ff840104e214141cd8d3107761c0c0b9849d092234bc26f83ff09761f8c1b58183101e1fb43b68a8886d701f41b544bb80fa317c25d836f0cca060c1b58a3087770ffc69783ff0a0a0f9469986650ad2201c3f68737010a2caa0e0c1c9003e100c1ff8b9f003e0ffc20080ad039234c413887690e0605cc21285d5073621d469781830baa0ffc25d836d07763b0c40789550fda1db40e0810518090eee1ff85d5030612ec1b682670b4606a407d83ba92ab203c3f6875d192629a21ddc9590776255225dc3e51786317c6498665097521d613884250baa0e6c03e83ff0152091c133859f0b460bd41fa846f10ea289462d487587fe21d41b6890512ae25640db83bb11ce35844aa487598be0dbc3328e64901f0f9440385690cca353a3c3c3ff1a5d1da600f80ad03920ffc2008d31061e0db413884250baa3b6a187c3ff18890726056801f0802100c13881c902760c3c27c84f70e0701ec66d430f827609c418787030ed21e1c0a9815b1bba2d623c3c76902762d9c0b08ddd169d1da63b4815702b62b423b4cb6702c62b22381c13b00fa336c27bc141029e052c576430f827611b425284a30c3a0c3c5468ae70d2217ec3568ee0862f1ab43b4430f82822db403e814b15e637640a38bc68393007c201831703920c3c5d184df0806270c5ce430f83920c5c056830f003e100c138878706da13dc1cd86950e062eec5d5866710e91c0e34a827107360db450644f789ee1c0c1aa8e1107291c0e27b85d50d4e3b546e883ef0ab613641ab80fb072a0b8c38189d10d2d1e1e0e4801f08062d9227bc5d50d4e3b34384870b0c261a5c2fd84751dc1072618b80ad03920c3c13882f9073613dc40781a3149a1e1a4e1c3e507c619b4300478785f21e1a407c2f904e20e6c03d80a904ce29343c348058cce349a3f1c36d12b51e1e62484df07ca0f8c3c38569100a203c3f18489188513de13880ad061e07244e184f705f20e6c0d18a4d85ea2892524c66512bd28b6336895e944b0db4176894a9387109403d89c289ef02b418781c9062e0be434a84f718920dbc13882f907361e1c4af49c3815222fc05285a508e6014422e84da89ef0be403d83e507c6315c634866d0ad21ffc41887550efe2c5c5de431789ee02b427c846d039201ec18784251386167426a80fb03060db418b4a098bf2156c2a285b293a317dc22e431785da0c5c32d8e2b0941270e03d859d09b113de4e180ad03920c3c00f840307ca2dac4e88b6f06de199427b49d189f211b41f28e870d4e060c26a80fb1c563acc2508b4f0cb63a142b449cf92c2255c362895c93870c3c0e4807b08da02b427c842504e239ac053800d137b08f46d948bf8152169426c436989e2122217cc4ff117d07260e48369061e02b417c836d137a02b21b5ce6b01510be6629827113820e6c34a8c6906de199c4cd41c984e202b418781c913860e6c1b682711db107261b58183015a13e41b4830f003e100c1388b6b034606840e4839b18d20dbc61589cf0cb61bba0e4c1c90baa19d417c824105da28221b5c0ad09f211b41b4830f003e100c1388e8709b20e6c4e8836d176a09c41b549d184e20e6c5b58c6906de0daa43ac4f114510da6056830f06d221d44e84a0d92be19943368bae93a30db44dec27113820e6c0bf88f490eb0da41b6830f015a007c20183e510ea060c4e889bd09ee19945cc8ad6937b13e423683e50d4e135407d845d085a128432d89bc93a321d405684f908da0da41b6830f04e20f9403e81a113860e6c61589cf0cb615a440387ed0e6e02141208a0d07ea16742ad8a150d22184c50886c51691273e23684a5094205e422089cd08ba13524e6c07d0b39270e27c88be90eb02b427c846d06d20db4187801f080609c41f28e8709ae13641cd836b10ea26f62b488070fda1cdc0428ace90eb196c252817909421294069887513790dae03e836a937b10b42248aca86d30c3c056801f080609c41f28369138626f40c1817f1da20e6c34a8787138a15a41b78afd15e9270e1f28ac91c3a2d9a4dec2711cfa27041f289bd14ea387452449c18baa05fc76749bd84e20e6c34a87871cf22bd41b7899b8482284a3c3c6650cda315a1b4c30f015a007c20183e506d21e1c5648d6d09f211b432d866509422dbc35385d50e061c2430b82e30c6d1e1e0c184f90f0d1fc60248e6b014d1e1e1f283e31d8201f423687f086d313e4236840307ca3a1c26c878715920da45b7478787ca39f43c38a4906d229e23c3c07d04e20e6c3f88e7915ea0dbc1b5c2410b3a283a187c01f08020c3c1b58d3b0802266c3c3836d07ca13da4cdc18307ca0f8c62a866d0ad21ffc41887551c9e04d2414c66d15fa15a21b5c01f080202b4187818306d601ec6ec8829133613e421083df155d266e1b68cf717f920a62008c4a86d7060c2008c4b17322cc2187c01f0802100c187836b174a01ec20080a9048e34ec3c383e50ad22004419878f18960db413f47878cda34a21b5c30f003e100420183e506d62b545dc8e1d17590dae00f84011a760c3c00f84010f0e0dac59847879cfa10043368c551676) (ReplayFast.packedGroup 6 0x7c1fb80eb0241070600f81c103920fdc3008141003e07040e483f70c020db4138839b062a084c1b5860104e20e6c1b6846d11ea39a418b84d884270fdc20087030c020db4138839b04260dae34a895e842718041b68213062f060c3774315803e07040e483f70c0209c41cd83f708021c0c3f887e508da0db403e83f50ab60bb417d894a842711b403e8e910151070618b840f0f0e007c20783170426060c0e084df062a0db41f182ed026a1d54418876503890c563f183148383007c0e085b50426060c13887470cb60c561f186ef04ee211a109c36b003e16d40e0840f062e09c431384df0d460db4660821306291a8e61387e30f59189e03e80a5001a005405482670d4e1d1c26c8475011a20044f5817d072a0b8416b80de86d70c5c138836a881f007c1fb877e86d709040bf88ee862f01f400f85b504e211b427d840f0d4e1d1c26a8681062e0dac1fa4317881e3a1c138801f0b6a13ec3a386a7062e12ac20081a30d46209417a823d0c4d20961f2827706da0bb47448807845e1bce38d875c8d470bd41388241100d189e35d88ef1266249c492849f069a1a8c3798929107e24bc4208607104a189a403c2ed1249103e18b840f0e611e9615987b90f490c5e20784fb003e16d413881211d0e1d1c0c1865b1c6e0c5a207c4fb003e0fdc20781211d0e068c17a82ed129920063848eb50e151fc6333866d1a3d1f9668485c51a191eb63f883148eaf20cc3ab431587c60c5424487e50fda1eb475547f187ee0db461b47e3987a19b461c4787829e050461c477f8b8e3352398c4011a011c0e6e98d208c0330f42e28c4086d704ec251842d0e950c5e613836d0ddd07260e48cc90b9233d20e4c5c50b8e33320e0c01f024210041fb8d008243048466483fb19e504862dd85c71995007e0e0801f08062dec0e080ad003e10041ff8271039204ec0908cb719721c0c581831706d60534658436b827632841b5814517a10dae283827106d62a0c73e81150336079c67183ba86d739e432d8bde862f0ffc09f8c1c8243072409d81c1015a007c200827102421c0c09d860103be11b427c84a305f21294212861d06d61a440d083168c032c1c09f8c2283bf077c57281431601077e09f814d183507260e0801f0392077a2cec725072f20cc39841df87fe329a0e4c07d038202b400f81df039214040ce84250152029445f85a500a221d20e4c0ad003e07040e486011956137c0ef827105f20e6c34a83970b391da617282c0872f32cc1cb8cae8c0302b400f81c10392077c13882f907361a543008c21196a32fc1ba84f112ad180660c8ca50c0225d42788cbc8c03198c657459d87ca0f8c2ce439786ea198c4af41c9815a0e5c03e81c108da13e40e48dd9084a180417c836b030606844e684d51c56128432d877f0ed230845438cbf17aa0dd467b476987ca15a43ff88310eaa1da23bfc07d0fe11da66498bd28c0307040ef801e872f0704056801f04e20e5c3f181de872f0e5c0e080ad003e09c40ef860115ca2c0458289c107361a5458483750cc6266a300c1c11956007c05681c1072e077c17c87688b3b306c2ce86008ed30f9404287370fda201c2b48cbd0dd7198c65945e786ea32ba2cecc250cc6306a1cbc1c1003e077c2ce839719551676236807d015a13e421288bf034209c40e482f9073607045728b0906ea39ac2ce80a709aa014c7158a0909421a4430989ce872f02b427c81c907ca30b432d8d6c83bf100465641c1803e07042018ba083830704056801f08020ffc13883970276048437581df0e06179c3b4814b16811da625d813b00fa1da40538015001a014c0a588d9028e2b8c08b8e468ed3091c0a583e5168a199473a45e7827601f405482670bce141c25d46eb9942077a25dc14b029e2cd20efc13b00fa052c6f28b42824301f4280819d1cfa02a405281df03c60d54029805105c2179c21286eb1b861b840904397815a070400f87690f0e0ffc2008d3112aa0f941cb8ca1097615a43ff8801106220cc3aa877f0f1e32846f0807d1d2602a40c18c991051256632886b49053324c604439787fe1004698895500fa09c44ac80491cfa029c0c1819b0482328434a89ad0b4a20a43328397039e26ba414c3e51a8620a45a249ad84823b5c4d68a1b039a0c1450749c38cda15a24acc3ff080234c44aa895915520ffc59583e51cf238743328d4292b317541388b1092ab353428384250baa25540c18d4f06de1994377495584e22a4c03e80a906d6099c2d282410bce125c6a7839784e20dbc3328a13144228641cb86c505c628723b4c0ad038201f4280819d0152029402884250ed222fc2d2887588e611746e1480f93fa27d436289fe8ed302b40e085010ed201f40ce80a5084a014402980a91cfa09c42f180ad03821404138838103ca378c15a826a8ed302b40e082710ed21f8e120892d0a0201f40ce80a904ce0be42f381c9014a0144029800d002a16946e181811c561b840f28e0d01bd1e4e6db827e8edb090450d4769803e10046ab80ad0382072400f84011a8a2cc41f28e1c839301f40ce80a90a0211b4618842509b222fc1b18792838307040e4801f07fe09c43b4813b0eda055c0ad870316691db609d8c4f02c61c0c57747698392007c1ff8d2f015a007c1ff8401039207043b684df0ed11db662282710eda0e6c34a836d145a)))) (q (q (ReplayFast.packedGroup 6 0x1f8a68fc2bf04d5347625284a30c3a19242ff4653816231021afc65306be1aca4b2c2591b2a2d9a1dcc96512d60ee44b74d17846e36ca615c19109ca30aa68ac52f0a6217fa689cdab07d934465648bf11a1b1d0c3f34d0b84b22d9c6b887e29a0b00ec6044cf7804600ec5e387250e461d5c39d8c08962f1d5c58b4be797ce01c2678c1870dc1002e3ad800a99c7081c29081ea99b70f6c46f4cc980921dfc3fc8cc8999b0b04664c119077532fe07d845e997b152c6c54cb9872e237265bc61b0a6532c62348c9d880a1e823bfc0a50efe371264cc4411721324e0d08c6983460b023bfc3610efd2b262728ac898cf091c6e24c5f88da128262bc0bb08aa10e262ac18b08d2390a627c2b5035131060c5846902652c960a88b25178d30fe2a7822c987b014402982c088cb2e441fa44298f4a1f74228842908ca121a61dcced038530d62338187149a04ca618cd71013930b60c1809898572fc40e18c258ed61d0260ec05905812fc62038bf09813061c649809897e3064404c4bed808e100c0c3813f17bf02646bc808097ab1a2422484a681c7038c2ff4bd18076018a5e3c10500c520f61df883d01312f0e2718484977b09346be4bb9805a0232178c71b0e310bbe17782f104252ede11b80908d33020434c8734975f06543c34bad85be088a5cdc407032a027257ac0d90c4a036a036caf500d92e660ce8e7c972f029c46c8e7c97271cf41cb80829723155c2aa85fe96eb036406d862505512dbe31182ae96db02c40a28e3c96d70efc12385350b592d9e2a78d6e96c71ce43e64b5981d617fc2ab83f496ab153c3e24b4d8b02161434185e8964717f422d40e3817610e2054c217164602a206ec3bf107a1f8a008c0e3002203725a5ce590b3a392a5a2c52f0a620e9c07584a7168715c41fa4b418afe2cd634480eb07e92c9e0a28e38964b16740404b238b3a396258fc72f0e762b9258cc71b0e992c5e3f584bc953b00c454e4b118b2e2034584cd9b1b212c1e02481cb03360664582c7f900dd2c0e341857e95fb00a40438afb9b06364257ac5d30aa6013c01883db153a0ebc03983cb0236044c6f78afb0d5e09842d7406d809e00c41ed8a9d0dfa0ebc03981150a5e08742a1806c95e72b94577c73d072e0212576c70f15cd2ba611b808e95cf1cbc0434ae5849a1f8a571cd7b10412b5e204825910411e7e3fe879e95ab360c1164acd814a014416049d188122742564c463090d2b1e08d8d76879f1ce4040406d80da0f3a55cc5310b0a18741da4aa58c3a1a4a551c3d307992a8621880bc953b0f6c54dc04f00e12a4e38d822c951b1a9c26a4a83816205240994a7981ea03e400e4a758e760262526c75b0e820262524c65b0ad528b633185c50ad928961d78a1b8c4214ca50cc3ef1495283e33185c50ad102561b38094941b149c0f84a098a9a0934116471d8a9a1c743e649ff845a1e243e649fd806a02324e8c03b1b3127361f785aa93831ae438249af872607924d6c72f0109266e233813492ab110c2ff494d8726175c14b492982be009c04348c3806e0ed245fc6a70e1121d6354884782261fe2420c031009e0f6c03948379aea119c41b8132907f10ec24348399aea119c09b883780121e82419c4671d3d20c60108080905700dc22383b49053098c6e2482588d21e1a370c03b0131043e08786e09047098c58548218076026a40fc05501550bde329835f05ed206612887e29023065471e880b800a0262400c54b04a216623fdc4fd1d1d1fe610e821f05811fd602a80a48fe701246da47f182ce38a2036c42d00d91e1e013878680f30fdc03c47b98d7618d21dfc3a1077d0ef61d083bc8f5f0d046ae412182420fdc71347538f721d4a2f8c82b0be11c5e41587168e3b1ebc38e47898f5e1e223bcc7af0ef11d7e3d7875e8e871ebc3a147c590661f12388c8330e211dce41987728f871fd43e147ed90321fe23f4c839106d1c4e41187128f7f208c3df47a190621e82387c8310e1d1f2e418880a8f9320c43f445f1903e17c23e3c8210be10fb63e483ec8f8b1f1c1f647a38f960fb23d0c7c507d90ace3d182b28f3f1e8415947178f3e0aca005c71700151c46388800a8e3b1c7400547198e32002a389c71300151c3e387800a8fcb01f40d347e38806360237ec031076118e637e86388f5b10d446140ab80fa02aa048c07b0121022e03d808a814b01f4052408d80f602323cec07b1bb11e1e0a280b11c62021a075c47101d5028e08a83bb043e087446c80a303b91dfe12e82c08eeb1fb4408475587c20ec23a3c54d11a11cc634e85988e5b11b427e8b7486fb098c2d640a391b201f41be828905820144051470386fa098414b46ef80f63982351c54b0b311a5e03d816d1d95189e3d7872c8c0301ec6f3440f8fa20dae1cb808080f30f5420b407780ee003403c43178c361a4218ac505084902a60208e4a803f02a400f8ca284270acc2f887750f39007e00f83f70b8e32720e4c3e3108d029e03e805304ca029a0e0c61b0d2d03ae23785fe8153007c05480eb19e202a400f80eb1981048672d83ff0802344a075c3f707f2171c67340a9803e07040ce80eb03920fdc200870302421a543f9807d0152099c17a8ea08243007c0e0819d01d607241fb807d01521004381846d09fa3a4426c40eb8382067407587fb003e1cc409040eb8382) (q (ReplayFast.packedGroup 6 0x2242430c86100393ba61b0807100e63ba45f3811903fe0b027dbc6171b8d3ed615e845a9f1737246ea80769c7b3e2c25e47ef8e861fba04fc1951c7a35cc04f4fb388ce0bb409b86f3045d3ec6194839a9f5f056404242cb84fa0b2c13f4fad82c60212345c68b0bfd3ea62368fa89f5701541e64f3b807a3cea7d4c4f909b13e9e4e882511f4d3c9e2038f269f4f38b413e4fa58e963ad27d1c24d04f93e8627784189867119c1768c329f3f05546c2422f8a9e08ba7c1c04107aa3e0a7cec50108413e0e7c180789f371bdc0f34c1d820a30727ccc0491772072c055483985da153c41c4069816201a43ab87a9018206d609881b506213e5e5c484889f2b098c3714e659cca018a7c9c017073e0f327c8c401077d204e3c488129f1f0f747c6c04f07993e2e3f7874301313e2639b871b16cd3e1e5b38d8312513e1614f89489f07189c0324f81801a36ca7bfc02d1b653df6024821f043a23640554f7b84a236e66dc80849ef31cf41cb89289c9b0e1c72643e987ce00241f4813705da3dde3ae8f758e3608c27b9c16b0466022a09bc2ed029e04da7b8c15b15113dbe0b3838b06793db605c811101bd3dae0a681329ed3093404d4f6789c23d961fc8418876700c41d9434b86961e9228bc1f90a2e14f27b1c0550a7e0f327b0c3fb0b7210621dec40307793d7e1fd84169ebb210c3504b6b808e1cec3dd8b6b01353d6e2a682ed0f461c6c6824f59847202427abc36d05013d560248be71cf93d4e233814302653d460ab8086986735d46d88135186608aa7a7c5c70a9a10647a6c7910acd3d2e0248be71ce53bee1ec83ac9adb118c3e4873b09ca2fc40c880391ad90ef63dd873b008e0ef404c844f1df50efe02083be9e9313e42104f47814a0794028805307013d1607d845a9e870f641d748db80e20f2c07988da9e830564779c489079e1f9a6e8c61d0899307610b8066905f06743fa45878d0a161a158cef3010904366e8823082130434158810880af015c60e462d905e18b279fc14b10213cf601a83b49cd339a40314f3b807e1e6a79cc35905c13cde1ab81a905720e623cbc79705413cd602a83ca85c30b841cc4f33857a0ad40914f3187f6170420b4f2f9b6208aa796c03107693cae20183bc9e530ff420a4f27832a1b82505c6890d0234f2501c16d0121269e0bb808a934b251c4ad8301129d0c1e4d38307134a0c044d44307934e0c0c1838a02940f00ec7328064940302c40138f19026d269e4d38a010616281a502cf27142628141808a0a9e4f3c9c503830914053c9e182830d14013c5e06a8f1681db03c4076801c81c305a4223803701c13c961fe809a9e47168c1e64f2182de1a1c25448119aea1cec20388109e3f0e5c3e884169e07173c75c436b97363c0c39e800306d53c7607b801c9e3714fc1e84f198eb61cd40434f178c4a0ab278ac0f500393c4e34086210951025e01d809686f709cc0fb837a813f011c201809e9e230ff420b4f0f87de173c2bf42c98c120b22786ce0910293c2e01d80649e13015c1e64e3f84fe02b46c78e3e9e0f0f545554f0584fe38b43f14f03973635cc71e4f018baa107a77fc54b07f61e8277ec5c7083129d601d8a750e5d1d8635387609df7060c26b4ef9901604ca77bc14d08ce04ca77ac15f12523bce6d684869de3118c1fc87c49ddf011c1df4eed86c209aa67bc13d19ed3bae09f80849dd303e407780709dcf00b468b4ee582ee3b8e119809085cb0b941134e139c26021a1dec04707793b7e01883db0fe52a0e2338a829dbb0f742104edb8716079a76cc117071a079a76bc84508313b5615180d89a0b1534118474580820ef2061c105027a02c406187450e7635d46824e4b841e392a768c6b70d620ad42f986349d9f168c3fbc20b0a851df602f877c8ea71d4c3fb464b803a081416046498c92192c1fa4ecd84ce3b2e0cd8b0a845f093c1174dcf8e161c243098dce9d93141c2124ec183b20c941cc46e380aa3712137c6e306c616941374ebf8d820d1c1bc4345868a382e36982cf0c56382c1bc4ebd87fa105c72d809a9d73154c2c146478c8e1ad2731c4631cc53ad623683f49d6700a40414eaf80020202756c5d30b593aae1f285669d4f13842094e9982b2103c7234e9786ca1ae274ac7a10ffe15a22f7c5cb102a1c043ed853b0bde1142749c8c509aa0d943594e8b833a0792744c3ef0b013a1627d8a8c9cf300cc0b9808a978f008c5e34e7588962552738ce6f108a391a737c0211cd705640404e698c4e10525dbc16d176d399653a87229cc306740524e5d8aae1554222843f0bfd396e3a187d69ca31f3c39d86e09c9f061c04c4e4789de10523bcc7791011189e31387d69c831a9c26d4b25808200845924e3f8faa105a71cc845010538de23387c49c6b06744114e31804e020a716c73b0f1938a628c83cc9c4f13ec2524e118e76369a706c5530b5d380631182a89bcf332414180ef077537961f0878a9bc7018c6ecc3d3075d374e293878a9ba30d2412d4b5588022d526e6c77f034306840524dc38a3217fa6dbc47508e634526dac8c70f4536663d2882e9b2b08140f54d8b8a9a1e826c0c54d0f8935f635385aa9af70f8446f4d779ce60d847614d6f834639ca6b6c4bd089e0f2a6aec2510139355e2a6822c8fe7013c1e687f30795350e2048d9885930b243144d2184b2) (ReplayFast.packedGroup 6 0x2cac2848b2908ce06bc42d807b00fa025c567819515fe2ccc166840709be21a4429866106361ba442c886d06823afc3da87510e2e042c0748e3c8c5701ec04b807d159e03545758143030e2ca444687e5113206ec43842d580f6025c59983f115fe035418c86ff06460e2c45a88731166229c57582d50c0618fc0a1862b0ce21fa441343f18282053c575850916510a6e03d80970d76206c44f831905360c8c57f82ed117222ec36788bc853722d445888b2837301ec04b83f1094a2ca40a4814f028606e456f8aff15d6189415186d10e1a2ccc40d829b10cd1c3603d809707e21294594814f15fe050c57580d51db51b4604b807b00fa2b3c06a88c90da22ccc1c581e103061c3459887b9881230c45b3470d80f6173c2eb823f10921c3445246d18f720a6c36848c980f601f404b8acf049a096457c8b31070e175c599881b0da122466b581f285370c8c193829a911f119c7b58e2f010922361f886871c4d221634384a4910332e43e8487d8c861a82433c6bb10362302430c845010918ce35d86d70dba22d4459861f0c651c5e02180450e2d217e1ab839890ab1cbc39d87370e362b8a424c2dd0c6d1fc61768caa8c6b0b7430c82a886f7100c5b5432f8932036a14dcdfd116504a62ec8ec8812f035403e809702522dec176885310b20cbc14d8850825304a47dd432f87e601ec16c823b04860aa414786230c3e15fa14dc84b05a235946fb831d06ba0bd41ad886d10b621a4710884f10aa1b04073837a812f04a44268853065e025c095c2ed10b20bd417d82b50be60aa204bc07b02522134429832f048608ec42480d505360fcc00780130052021c39b872f0eee1c6c39d81ef03e62d9c1078527195a01bc2e98a810afe00ec30f831d0e1e0aa442c812b05ae025c12382968557189406b8dfe82530aac0a68b650296329401482a3001e035400c813b15ea051409f884b1092214c19883230636198442d88590c6a0b341a081290d760de43da80830ea21cbc0858109007a1c3a1a2c13f029a310a155c2ab088e0d12330c85b10d2214c43386030636382c1a088588907003c06a801905ae0fc425287f116e90c6618c8df6868b0aac31280d5068a37fc23ec32310a50d161a2813b00fa079c0ee849909fa14240d68635028a22745ff42ab827603541f8800f0032036c253861f1c2a0aac1a2c13f028a2f02155c13b07e2129c2518019001e036c03e81dd09fa142406781ad0c6a051470d8bfe837311f44698483119103560dc8fc100f60aac06880d507e20d1457f82ed029e2164594831d094d0d16155885301aa217c0dc8fc100f60cc41a2886909062ca2152c5dd0d0a160a0dcc2ab01a221340a5814d054a05340dc82ab01aa0d140808c43022a2a9c010803b001e020c399863b1bc50d160dc82ab01a2035416d83f10946129c30f831d05521a1c19383310c6a229c0938893019e074c7018c4c854b0aac06880d507e201f45bd8b9d1f7a129a0dcc07b00fa3f040dc813f159d06e67e0813f054a3f040dc82ab01a203541f8807b16360ff40a0814315fe2ca425184a709be196c3468687165e2ccc2e1854d082a1e442b442a5855603540078dd8837306e415580d101aa01ec00d800f002600641a28fc1054a2bac7df81d31652217c23f8860854b3f041a281b90556034406a810100fa052c0a682a5022a3efc0e98aa7173a32944248421004200ec1e980630e4a214c388831b02522162152c07d034e0a946214345837201f407781af034a0aac068836106ca03540d382a5068a04fc426434587e601ec03e8acf1652050c440824d04b22be459885d90b5d0a961f884f9094506e615580d101aa0fc403d807d068a06e4567818710f605040a18aff16523f0c25341b9868a3ee40dc82ab01a20b6c03e813f111621ec34c84f909fe2e745d386611122199c5bd82a50c6a223c369887c8cc30aac068807d063a220c1768fc516f50d167dc81b90556034406a83f100f601f457583450296053460c8c4309f2129c34c8fc2868b3ee40dc82ab01a20b6c03e887b0d3213e427f8c43189a223444886670cc230641528635111e0d1443ec87d06462212446c2ab01a23f1a0dcc2ab01a203541f8807b094606e45758c43029a223423e8fc7863a220c1768c191f8b0cc443e41b987e2128c03d807d03722b3c5948187028621ea0dcc3f1094601f409f888b111a21ec5ce81b909e211f434c8885174e1b9c26c4fb9855603540688fbf00f63ee45948fc1029e2bfc7e2884f03c6049c18c88589f8b0aac03d8fb901aa03447df8b291f82053c57f82a500fa2b3c16d850b0a02076c59986351656065443c8fc38662224a7e0c2ab01a221327dcc2ab01aa03447df82ab01a23ee27dfc3f10a0e128a7dcc84d10a6213c0a5814d024e329418d8858988b0d6c17a4b65828a05345fa488b827e061c43d46998d322d940c58b9e8d3306540c38c448c230cbc42942ab85b601ec34c861105562bfc2f982ed05f62162308cfb900f61a6456f829b0202222c1f88fbb027605245948fbd0ede129459581d30c213ef619888529f77214c197884c9f7301ec34c829b0202222c16d811f15d603bc0c3884e9e2f1a342c148cb8052020234cc29b02021a645fc488b80f601f45ab8acf0d33009c05881450d320302240c2db1e2d11f623e847f0902232a23ec88b08fa))) (q (q (ReplayFast.packedGroup 6 0x2282620c13f18813f861fd8fe09fd305bc2544fe789e6106a7f2c055079a1b8c1058e0e9fc713f42368e76845f0bb41174fe18a96165a7d2c3f91f493f7e2a68d9881b3029400a80d905ae07727d2c4631f4a3a9a2b6c66d0ad93f76127854f13fd3f6e3e2880c9d4f0fe475341ff83fe088a7ecc35504d5305e0a08105053e305a3cbc60d1e761e5a7e3c54b063933b60a08fc719da39b27ebc54b08021e827eac3590d6d3e966c087d08d031a047d24c33829e30ca7e9c4ef18fd3f461fa8fcf8caa0bea7e6c2ed11553f2e2a083d09f9305047e3c2ed19493f16621866d18313f0e09b8caa9f830bb40a089b89c4f11b47134fbf8a9615a27dec6ad0cb13eee0b984a69f732f1c56f4f6d8fa6120a7b5c4671dfd347e15e8d1e900f201c0984f659b36355a7a8c0031ea53d367238d269e4305dc11e4e55882e395413e4f1582e2022a088c02f022202e406d4ef5857606a207fc111017203fa736c18b1cd93bbe0ba84a29c171dd47054eed88ce3d6a401c8031aad3b6e2748e049d830fe427484129d7f0d6c1354e0b8a9e382a74ac4691dfd3a0e0d18267103d09d6463854d1b121c6c3bb81f104ea08b271cc4671c71394612386e29c7b152c2dd8e949c73050c2434e2f86ea13ac0e24e2188ce3e8477f87ce9c370504176822f0de6329225ec18b08d212f270ac1ab0f1d383e3fa8eed0dc52c462a7824f1621382e12785969c070d5c1ca4dff8f961e326fec4f106e2071214ac25f16160d5c14a41a180a206822c1c3ef0b0537ce029877e9acf097c5854c6b80aa1fd40cc877e98bb097c0cd80aa95db04541dd4ae39c72105a3f9cc6b09ce3172035c06b0dc6097c5378cc880d71b8c12f87f50092087c3f9806b079a0f2c07d8d668fe7087c371825f04ba1fd418c80490fe62bb41e8839f15c5378e11a8f16959305645644dd98afe0fbc2504dcd88021d126ccc3f91ad711a43d04c9d88c6153c64e4cb980923732652c469031604d261ac22b04ea07ba618c43b0561302600a80a497ff012442c4bbd89d23d925d7c3ef0b092dd63e88f6696d73b5c0404af5833a2c2a566c8d915992bb607d82c08edf1a340b7876e8e6310143984ae3809201f43fc806b1e2929d61c1829894df04441dd4a0181de047a46dc8451f4120e60a7883891a700a457648cd827a3022464c143186922f63fa8e828f7309643dc488f829a223a0dec6d3037922ee2348bae9173051450048018b76200209bc467026d22de0108f508187008c06148b58bc20c52459c2d71d8107461ab81d0916300bc7b6487d88063bba1a6c34d10f920ce2848f20864b052441942ab864a0aaa457c035075d22b671c8f109157153c11848a9930a25843698986914f09640c887b8914b14046d048a186ea09fa44ec4630979226646685aa912f0f743f048938a32358a446c4fd094521e6276841890e70f6c37e487187be1bf2423c4711a2901361fb83d5077d012e0258071108e01ca025c04d00962b1c3fc807690db08e46d9486988c63bd2433c4f90849216e2ef842290b300bc537484b84a236ea424cfa1108a3eba41ac23d011d209e016804f07ba236a3f4c7d10fcb366c50447b79ad21e0a1bccf3b0f620de23aac59d00cd123e24783f48ea30fe4270841489070fe4241472780762fc2390c463091119c639088350ce11c3668f81a88ca704f432946ff9e9a01e237dc3d908451bc630b86308dd30dec39146d1887e1234565466187f616e420b463f8bb2108a319c3a108c60ffc3d0462f8b5a16c41b2855b09961ad2315c0370ea91846082811d11c1183e01883db075d18161fe8e511c8d180e10b803b004a12661978064890713a420a447f8322101c27284631c7911f61fe8e4687e300cc045432f8e461cec3928d9b17790c9e21684588647012473e803107be10840e9c1d300e10c762318c9c863717641ef842286330124414409f8162027a0e8c1d105c10a8630782a083bf13dc0ef42d58c0a0b4c314429b81ce36620eacd831aad06f61678603060a18fc1bc87b70cdd06ee17a82fb056a17cc31b41b986c61ada095c35b05f9049e1ad85ae81cb0ff406aca751061025e04b82ff0255025e06a807b012e184457f40d5909a01ec04b81b9037603541938e1515fe05040a78aeb09062ca206ac1bb037201ec04b80d501ca05040f38aea81cb0c7403d809701aa2bfc1988873115e22a445382cd037a18cc093834116660de444986870f6a1ec459487511c8a052423f810b1156039407488ad1be610b445b845b095621f20ddc1b9012e035403d81d505aa2bfc14d833115d621cc0dd88a885ab06e403d809701aa003c00c8147029e2b7c1978b28853706bc18e807b012e035457f833110e622a445382cd024e0d0444980cf05362ccc1bc86f10f6a22cc704862e85371aec40d8e0283ab06e403d809701aa003c00c83271c2a2bfc06d814f09322ca20dcc07b012e01f456781b905361aec40d82d50282053c1768aeb16521dbc5958195113a0c640ea889685ab0a6c35d881b037201ec04b807d159e2bfc16a8aeb030e11f44508e0f10f10b5603d809715fe06e416a83190646075439342d585361aec40d889c85370a6c0dc807b012e2ccc16a86fb07e22bfc31581af0cc10a6e0dc807b012e035414d8b3307e22bfc16a862b0a122ca40a4884b00f6025c14d8b330a06) (ReplayFast.packedGroup 6 0x1104539446b8fa20e842338b54888301ac527840100d600a45338081072e1f447838e47154d031606283bb80d6293a062c369018a0eec0358a72877710040358f071f3216f4535888100d601f478384150906137c5548ab108da1a0c1fa84a10aaa111421f8b58818b01ac0628a4f00d62ab420085b914e6299c43083b99f422a9a062c06b149e01ac062806b155a01ac532806b14e616e42a582ff005211e420083a111ba054439783971c26234477f87d10a5214ac31e832308d619c2062caad088200a420085b9010e1cdc4638ffd0a4e299401480870e661d2457183d3075a2a0421d829f016203121b4c06b15310c8e27985bd08310c661ea8b24862722dc2ce8bc685d302c417687130f0622aa0dac71b1f99030609d8ee519460a7c05882ed11561e0c3c287490eb639ec0da80c08453119c17687cd0f1222aa10fc46702860da210ec6650625055e30f82ae82373d9440641198a4e20aa088c3231dd101ae18c806b1a6d03ce2348b17164d02e60a280870f0e1cdc1f58a928147119c1f48f5a80d7046c6f3811b014602e4079806b19a2046c05180b900d62c3408d80a3017201ac0888c2909d200a407f41118236028c05c8ee9080a01ac613818b0236028c05c8ee9005201ac613813f0a9e0444661883715cd03fe234818b027e1014620808100121cbc1cb87c91b321f4425f858d1779028e079802f00d6012462e8aed01461fe410f8b0701fd02e608d80f3017234b2088cee9023620ac08c8527041e087c0f881110ee2328c6d88fcc817302e459640f3834232e415a8cc88173311c2558ee900920e8408d802f00d60c6403e8cfd09d203cc1e984830fa20e5c0ab8119043e0874088850f04520af405c801d03d617f42fc84590d7225ac4bb84b516a908a618c822909561fe412f82e882230124223817502221dfa08cc0490231055e0428157195103ce01788df00e601c4287822901e60ee208cc3bb14de04643bf42e9988e143c20083a119fa13a4821893b12de1f442c98ef11a49046e02482e918ba046c0168f7d1eee01ba08dc11b209a00a41748b9900923b7c5f08ce50a9e20940a28183010e02ac39b824715250a260c18824823710041d0804905d231745cc83190062046c055824704ba2b1c037828903ba04ec394901118091ca60158401074240ec59f411b809231740cc8b0502361dfa351c02919610ba677482e90d451c2e1cf81eb16460f42351cedf19a51a2e28d855d0be614ca174c68b1dce34d4623868b011e08cc200802d00921ca40d08d6f19723b0c7a587f9048e0a1c14283d300de040417486a30b722fbc6ab8b1917cd1a8e6ab87830e36366c3a487d5101a1a8c34d870b17ce2fba385c41309be1c2c8184be7994602c406047298d16023c01680490e5202ac5f383d320a234b41d08ec10fa21f3c3ab86531d2a2fba394c24705061ca41e9904f20a316e467e504f9aae1c6c3ea8d2d1d833b0467e504d9dbe2c4a825c4f308311a2e596868b1d85280603782b714011a2e12380290d16020a774c03107be3ba2824c5b907f63e660148ae29eef2b1c12e8f98818300ac0a9829f018103ce079845e9d3f11a40a382ed0a9e3ddc74f41f3853e07ca53ac23514e922460ae829f1122021a823c7911ff93c561198f149bcf3b0c73e8f7f04be379a7bec02d1efa0a0c6d941318de604c2822c7570fd612fa59fcb3f168e40462a79010999b29bc66650439db61052811c2352045410607781a8a07f16d457150238bba408a81ec4c908b540ee043868b9b0630fa33ec67d0d15407e3488a6d8bea1572530ced70105110680f8a6d14c1036e22080bb01b5298e0a5814514c540e609a8f5387d608c277bc03b178d0c4e1b883129baf0b646eb480b830e202c7a94e49890e3bdc21d8e48a06f013c1ee83caa06b192c10482c080bb07bc002805d018129b680f815d14d940ce02783dd10b140c662384f31a7140060c39000a01700ec6238bf11a592f5627c900a869f0b4401d834e81c72f54253867901c540be3b981ee911b11b40b4888ca05b13e46d04587846a161a6c3c3ef094d0d4e1a98296869f084404d809901ce0d3c6c34e65880e3992815c14d18a540a60c38f52a04f06446d3502586b216ba811c389053140860c18da6a03f05440ab8a62a00f1f8c2c7887c94cf05640a88a66836f020c1cb87d10e5e1cec1fe90070dc206dc794501d8f761cba80dc2ed1a093f9e2e18fe6a0331a6c4e786c70d9a25ca80bc7bb0e8940562ae83f4a02711dc1fa4c9d993a058c573501188d227fa807c4070f413efe3318fbe80af015c22b83d09c33141c2524c019c323002732c03b1cc940362318484a01711b41de50098cca05747094fbf8b6e3efa803ce590b3a2f42802c1ab1ffd400e2f08ff8a0030bb44cd4fff8a9616e42b44ffd8a9616e42b34ffb84b22b5656a80829ff3142c2134ff783aa020a354c2610d5216c27fac2ed02963cbc57345058a0a3c027f9c15906d138be09f818b1c5d0da633183689fe31aac3854ee980923b0c7748e7c98bf13e462f48b1828a020207fc0ff08b217dc21681111162059c1544cb1828a32c45734755842e1d54759472189ca1c82728ce511fc13fbe1238d56895305a42544fed82be3fae3318e129e332fbc4128d0e9c17382c39b4c41827e3c6462041c789d60dd40e348a18b8a)) (q (ReplayFast.packedGroup 6 0x28d2521c6db0d8e290a518c6c30d7a28c2521c6d3148528a635e86c5145107fe14581fe9a0709343ec8f6898570554615434f869e2f42591cf3500aa0f3421187f51b8a03ec5918ece8b4f169c10580c095932b240ac8d110fce000439c8e6a99ef21cc1ed804f1c522ada071c0eb01c533260a88dfb11b932e62938f3c996b3cf4048857d094d32c668a878a994b098c4a6451b80621bf41d786210a3614ca629c24d1fed310621683ca987308e44d3480b8eae1cec4054c27809e0f3444980728f27093c7d783750f25308627c8eee968b1cf43de87d116892f9e1ef8f9c911b111c4464bbf8e5e24ea5c5c00d00b236fc1d84b6387be3d225a2d0071e212cfe0b88ddc966f176437d4b279b8e1c1a58ccde913d60ed245fc503117d19fe239847507de1a9c2e78f030b0216ac33f8dc2962f01ec457813982723ad2583c2390d0a3c0a507cfaf0e6e1cd44638dab141e0fac7f94b0589fe3c02450c24d141e38544504b0188762b2256ccf2308452ade4398a1b0c1d2a863fa842109923cd2543c07d1d86167c75a4a718ba2109251bc5c107f610623d3c2fb0cae3f42316c2ed1e5e1e9c1884521840e14842a2434b869618b2078c0f1146e289c3658a3a946f1b2436f8a3681e31b6c36c86c3145503be07780f1014929be580814915b1138e2718d2b09c2340a533d01912ed138e27184e719f129266998cfb09da348a4ecc5550a4903d607a80cb1541271668a8872937311b45c5496f9b8a0d84052496b89860fd24a2c6831e0524ee0a68080886b0f541fb8e7081ef10d407b80bc921f246448a8277121d1e263c48230915b00a4456492d8306292a12dc0e904b5236e3ab813280170bb401580b107d2002c1924499842e1262469cb090fa1126601d8498910305ac7ac48618aa63ad2423c22300dd20e675b827c906f08fc49647f980fa3ad23eec5530fb701f41fa47d99c5a09ea0bac1750d1a11b425347c5805a21b23d2c36d1f811e061268f690eff35c46ab477182ee27f231ec3d50c791ca62e38f828e3f0f545e3470f928a252c184895e8dff1cbc75941f3805607ca061ccf70186164e1e985928ac33ac41fe84ef0286119c7d087c50ac21222370c3fd030e1b8439d87cf0e7a3ac401d84ef0286119c4648fa1091200242b087c48d3f384439744bd85da2762229c66d1f0903fe234818b09d20fe401080ff188204fc00480b7016a20c43978735072e35d43e48d6b0ed61f4465284bd097e19140e28483177a0d04365869f07aa210c3ed84528acf098c2a98eac8a2b0b1418085150f5d12b64e2830913710ee647988f1060223d2174c23901150a765968cfd053a01ac25683b9095a16e41fd82e91a4912b62dc83fb11be20ac1e98527208e105a1dcc771077111460038efe877316e41fd83b88857149c52484a08777111c415817508da315c1fa84a70a3619f21b4c13f08d23104202808100122d8a18ec31d0e5d0a7603c829d19a50ba646d8e6e853b2fe467e8b2d00aa16e41fd88dd0e6e0e5c3ba87d1082e0f4c1e685351ca108a66f684a68183147c2a14079845201e40198d171e2a1e74062840107420304610872918a50306114807900663c543ce80c508020e841db806b0a960a742dc82e906d203042b343699ed61ffa174c79d18850a7661c8eed194508a603580c514e6031403c80bf053a08a40628c3685a3149c387429d818a2baa114c02107aa010420083a10e3e020c571872f0e660e5c3dd863b0fa201346e68063082a162c07482d10f42042c21584ad0e9e1f6422840c580f210041d0806b018a0a743ce80331e2a08a420083a1154e3bb454042298066345c035854f0f3a2adc78a8229150d0a76062806b053a3c1c1b4429d818a01e403586ff07760ba4200829d15691dc63e883971d651bfe0628368853b00a474c40c5818a01e40198d171e2a1e74035829d0dfe0f542008f4d0fa21f3c6cd8771107232aa3b8cfcd19691bfe1db854b01821bfa14ecca30f3a10041d0829d1a121ca62a78228853b328c14e840108d70e84776429d8f3a33e2062c079080203141ea846b1ce20a74692446b818a0f5403c8401053a2cdc2358e468e1f153c37fc5b90dfd0ba61db8d7a853b0edc0358d7a84af05d446f812f968a20aa062cb1b0042153c02084010742020c39b872f0e361e84455812f0e1d02be0198f1480f301e40358a7300f202bc06240c18a4e3792057cbc1011e08cc60c802500820e841744079818203140358079015e2ba455e40af815e2ba46054079818201ac03c8a6b00d6031406080790c3e3c1c77289fd027600ac542829f05da01a43e8866080f316e41d0804100f21f446cd8b55004a02ce682812f0e2102be1ea80410742008c5e387250e4618ec3b987bb0fa601346e685390a9e1e04388858f04ae02cc057841b09d211443ee87a5053a08640f746718466023a31ec04100f2189c5e340c197de0304062861f93fa023c2cec23302f9030606080c5074201ac5df8a710082008c047823305d2328a2c9c43b115d030606280c113f914ae3418dd8818b03142958cfc8b1b11bc423452b8a561634575452b8b1a0f542c987251b3618ec3e987230f76013429580788b2701047dc458d87aa0094200808315c61cdc397871b0f760134295c58f187d12d605888d28883062c3298469208903161b480c500d6) (ReplayFast.packedGroup 6 0x294028845e85870094817878e85430094030429b9916085c55a40f99b36406a068c29b01a203e433686651bc200cc68b80af0f3a0a8416185e11a8d0b0e16182131a450b0e7548d2a84270bb47e481898de6341207cc0331a2e1e74046813b01a20a6c6f080af1b660a8416282c901f2349a0c2cd71045503e6176807b0cce119c335865f030a04d43ae87590e361efc455822b04620b3c123854908460f4c07c82e110fa14d42d68d5b1d52354207cc42516160fd46e280f9098a06a46a8830f1aa506161768183030e06140c482e100d62c2c0528823048e0a1c12f825d00a208ac21187830f0a0f4c3df875b026e02dc1698ac51ab60b047c882c30a6e14e410942d39d5234ba164c07b05a60b240c1818705aa199c1708b0b0fea0a1c67a8ea919cd0b865d981f517750b5666f87f517550b4e176846108ce337c1fa8fcf0df617842ec82870522352c6a486e306e22eac12c8a2285930bb403d81350eba1c6c455822b0462091c2a482c91a8235241fa85d90b5e130c21242c98cce0b3c1648d2e859f17842ec8d5a85933aa469e42c5853600cc68b879d01a2378405782a11f921d5c3f5875d0e3611a40c582ed0dd6349c69e84e5058a08c434d83e5097d0b162f088ab045608c469d82470a9216ba150cfc518910a6e0578ca8851b112c79e421b8be627ba101c51d03d507de2fe85f908ed07d62f08ea883a307ac2fe85f90a46404a068c1d101a107b616287af06021e6415041d18f3a02bc0198d1700f6192458c40e78f5a00741e380fd08bd03461a58983006602346d9827100f603440fb897f01ce2474141828d1282257c16786db12fe102c0e8897b040607b441688170b9a16242c885470a8603044c383dd0bf20fd451f842509861ae20f6c6290592181c4a480d712d107460fd858f0535039e06881f712fe0d2c4c18033011a36cc3ce80af04e23784205807b041e0b4c0f6897b03f207d44a8821b050a25042c7834905361aec36186d9130e25d41ac83990572074448580e70a210a6e2e688150e02382429d85ed0c51086e057803301a207dc10781f512a201ec6f08d171b6602341a5898303da25ec4bf82d310d609c44af82970db6091c1a082ed19560ddc2a687b50f621dec10d41f585ea0d6c1a941ed83ea07b20fbc34b130602bc03d82e10f4e25420f6cce305a6083c138840b12fe1bec0f682bf056e0aec106820b05ea031c00e8941052e37144a888eb01920d241cc81a512921aec485829b059107b62a285f50a3225e40f6894901920aa400e82d7078a257c36d82d483eb09c420581f503ee2504143828512fe257c36d86fb05ab1ecc2a389790b120bc416a40d18696260c0688422869702bc0198d17069624745208deb1e790d2e31a894903da25e430a8dc30a6618dc2fc838f05f6257c4a8830119510b860198db30522257c2f080af01a210744ba86dd04b70bb465740d1806636cc1438941011a0a3c48e81f704e2259c06889490c121df44758ddf075d034606b80d112d223ac303877c81cf00cc05782f512a202346d98de100f625fc21284ff01ce257c1768caf0d961b6c4c3898312d6193c6ea86b30b520a5a073c285051a22cc1708399128224744a488eb05860b8c0fb80e7130618241a541d192fe06a40d28425012613fc26584c910be07444c3896d058623ac2c8825a82e305c41f84a07832a281a24cc02509313bbe3c488088ef307c43bc8d8888cb36dc2324e898f121f9a405cdb71d1111f61fe880b08f91e6e6db857307e9135e280819d03422c2c21284d70f361172774c03707be21c41d786211b6e110c232461b8b5e16ac10585448ae311b441584471842317c1fa861b0c9215c4348447f880e056423f4edb806e34541d84ecf9e6641026f6c3df1afd290e0b4812e94672db4517cd731e4d27e60208dec877b0ef41f7837a87e308e41f8479b8bf611cc2d284d889af135c26d84750b490bc678685cc843707e410d879b004a08b479d80b505e1277616c82c0900b062c60c46eb900a1bac65548058cca20121a1c3430682277235fc6c70d9627e2078c0f10d7e28bc5218a3282470adc15f81229cb7120c72d8bf09d832fc472d8bbc9b27009410b8d9280eb00c41ed804f00e93abe10b8a849877062c61d46bf8d361afa514c6c7145103160d780c49c7f06bc76d41bd868206f25aac3a116a92006204880098af11cc62b45878bba161a6cbc19f1fc5054e2058e3e80d3054c0344d1d87de34726b6c64f07e912665728d97093111fe6b6847f0e5e3aba75bc43b15913ab6310844c9d3317047bd4e95808e1a9c06ec5af0b56091c29a80dc91630f541ff846911621e1c39784b1202d39a628084249ca3029c7668acc9877194c274813d020a30ea716c5b91fc1385627f8ca69be30e847eb4b97809237c45cb480b8fa2202c3e74e13804a085c0324e118a7e276224cc499042e0f4c6e981f09bf71f4423d8f60836f00840db4729842e1ca26f6c3f707aa39a26dac54b1b6a32f26f3c4270af21e2a6eec89904d137662d5889912b137362858f009b8f17f42fa844c9b8736f437888c29b33111c6bdc0371e8535762048d5c9ad7126c4574d1187923c246f6407783b601da0e9ce7d0092074a0eec11502ce07722d2c5a51a130d8c3594a3592de09aa518c8a90d7f1afc5178a4314611afe36186cb0d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2681b8f8f10e227bc4498def00e926fe2338e42876710ec1d9448597121212207c371028226fa191c047080623240018bec841b103c1914207840e083400e4d6b92b235b435a4d5b87aa364a577c13f15dd29864388a6113dd2bbe5778da8825b01543718247025a0f425c5c3d907962e2c1e44d53842e3232366c04d203a3962306c0210d99145630685148a7707e429d4b6185722d826a5cc49020a2fea691ce1b1a5933ae62384e919f91b9e3738f3888f711ec3d04ce785b2380265ec45d01f61362448c02b112113d61f78e9283a7074c7aa430b861613d2442c16f11090a9611a82a48f970e843e542cf87be0b3a0e9c1d3084130862368c2093df0f7c4f743478dda0d1a267c433099d32e62018e9480bb000402e40d9822e036265ac5b91c411e4e2df87929967009c8044c53804e3fb202bc2b900ad31466f3808e937313ec4dc432387f60c8a14ec1af0539305e0128c16987b056c6fe4c2786aa409260dc2b71bb53006201804703222f7a5f8c40314792f0e176903897671cec3dd9006971b083c080806e963b05ac0464add80fa0f1e23a83c6873b0ae41ce49bb806211cc37e8ead075d1d4e56e8149163912b625684f586020c344dd443188621132084c4f50ea6042245ec55311792a261ff8047032202646128a8896cb176c6174b238fde1ecc2d54b1993ce0ec228fc5450a8e147c35785ae95c30ccc56b4ad9880e1e02425c5bb10950dde1bb88dc95af127c55244518b7611447ff4ac599062a5e5d0806b15552a361ab8355161529be07d903c94c3371c50d49c78a9a271a0e0c57d038127ae24f89ea94930c7c1ae45cd9e3e0212261cb650b9902ae61e80aa868f130c1a34a419c66380a3f7c5ab041616ba290c521003912fe3f784be947b0934629854d000208b46b88f6893df00c41d746c18d8227ba51dc4710c92129a515c3fd14c12216284888494473b5c7594a218c1e10fc2228873009e0f6c2388e290bfd287e6de86f10769211604188451df922fe1c588be8b1b16345d74a1d8d1a1a1c2f14a15810635e46a14a13947628f43698a2a9423174c75c4a0381d62a5a360c6c114261af450846c18d8e1b0450e49ef944228543698a1e8c6b1a3431a49e79b6e368a4e5c3dd184d2726231866317851ae62e386b8938f3b1c13e49c387ee0f5472344cf899e3d124d0c2fd0671267e2a985d10695022e11b808a933b1bbc7648a03130f00341438dc492f713cc2768c1a816700ac05880b292f3152c12c8ad500021e646ab4965881225921acc3d906b125d665e87ff10121cec39c8d430002020a4b6c031184d02a61ea80a892d3133c3fa4967824a3cf246dc8db0e79254623983f4926725bc0d448c580b215041e648bd8ba216ba209cb8d082522ce70580828c3b1874450c42f089920e641c8d9090f316ec7d3411f8b6a154c2d640ed81da047a435c54d1385217e24d8495093e2c52416c5530ba6378a368c4450da1205e4388519156d1d3e0d483650b621ba62d7851f0a89033e2ef8da104c61b8c06746cd80821ba403246a1806e0ed462b84648c33173c769435995422c8a1a3c35912b1042e0df83470d9a042c3508e450e9d0b7630c82dd055903f607e8f1c901f0fec2de88788fd710ec65c47e9811e3c844fe47cd82ee3d623e5c54f08021f3238ec54b08121f32096c54d0a6a0fec2dc859681671c7405987130e7a1e0c04c812d1a091efe27e819d1d1d1ed65b38d7115ad1e560148f8901051c5e7f786e28c8309ac58544b793ce203c36086d30dae28ea228c3fb0ffe1f2c40487950e7609444008d43013a09fc165834708a212dc38b86411eb90c866c483211ed11ec63368ea08f5f0f643c547999ae23c923bec52710e10de618083788ef72ee467583df1ad51da60b589fc8dd715e4047439987b20e6235cc3fd0fd2105a355c025042e1de2335c9fd011e05ac11e466592920c044a8465f849a1dfc572434f80760ff404181b7069e2d2a059cd9b01663602232c53108c9193e4b989750d7a25da31acd871e2d18a635e89328c2b15344504613827e40aa304c3f30039181e23780bc845310cc11445ed9bf2050c0a68af08b9b2b7c0a48b288b53012405545919c7e310a2c7c14f18d912ee25d8ca68b1732bc65384e7194515861ab81a889c7138c524453980b23f2a29bc5e1084912e625c8145180112e625c8a6e8a67152c7fd45238a46307c0a18cb28a4705040a78c50897312e40a3814f15c112e60ae8c00896716e46a244af895e12cc4e384b9139512ce25984b1139112be4cf899d095e268228ec053014908061e0845c83fb08040fe434f8e6618ec397873b00420d3a1ccc3991fc913762ba869488bf0fbc26e88c50b520d8c27f86b287e3198c73143c78ab60fd218bc46d00f605cc4158447196a128c7dd84fb0c920c5a1ccc05515b21b8a1c7c1911cc90dde6bc8bf086b7100c7958e95089e0fbc546426f89f211b40ce886715ea3ea445e826f18bd0d4e2c583be819f154c05382630ace1ecc58585af019e15fa06ec047080603721a5c6311b7a184c2bf434987fa1fa477e430f87fa061c464809900121cf439d87cf0ac10bc602480a700e201cc4b780ef0ed10b860a6808483fb07f400e422184e20ae415f83950442243a16ac64f0d610b4e2e8841e859f0f6454542c98d560d8426c42c58fea) (q (ReplayFast.packedGroup 6 0x119c01582e918da0e8453d80410c791c461d080470c4f119c015863c85d305ac174427380fe0edc05782730cd5188e3118f3c84e704341fb803510da32a40158149053e189c13984168c4f00ac05882ed026e0a7c3ae87770e3630d22f3cae50e221cf2086c07f076e02bc2f3810d0cd600b4206886d0e46189c3e747238ea22fdc5cc8ba08c4f2d6c6198bd2821b10345e487ff08ce189c0868f308c4f10341fb8a6b0c4e105c2da85c91ab610341fb83a10e4a1c8c71b87bb0a92013429a8c0d1afa303a3ffc40d17ee10343a887d30c761ffc0208a6a8fff10347098a648bcf179c2068bcb0d72011c20687ff17362f2a3ffc3f7120e105c3e7873b0ffd241e20685b50ffe1cf439d87cf0ea23ca42768bfb081a0fdc1d0888117962fdc71b8dfd0a9232bc65c8bd68fff10345728bca8faf00b4436874182fa023239fcba900d62ad231ec14701620bb43898eba8bcf11f4623440d80fe0edc2064317977204ec18b442988ea0fd2206cde1015d0c5e3eb840d0faa363c21441778b8e0c82086cb550fa102be5968079815e311c03c83170e7e05dc02380930bce043427481911cb60f4c4578bb9093618f2086c0350cbe32044d3810d194d179e01a80471a5a409c72d8ec10e7a0f4c1ea85c70ee61e2c46f8a7b0a4e29944d381f3195105de18b873f0abe05dc2f38ba082ef2aac0bb8c468e3f04145ab417780820f5469681770e3d1cfe18b873f0ffd04be03d812e8e7f34d401a8047188e30e46968ca909d2409c39f87410c761dac38f8aab1dce39b4641471f8816016c38f883f87c2237c5fc47ff88162e8469a87c501de211a18bc83f120e1ffc01a89a7062e011c1fb83a101662fe2187c30f15c9241e03d88611a6920fe3ff8271158a102c02d8de68fff01ec43087e88e531d5c6cd90388cc3154c581463d834e241a0bbc63b1ed901e605781771a6e342c69b8c4700f22b142af82710fd1164e38d8db10faa1ffc3308ffd05a30f4c6e940798b72102c2c9863d05a22d5c03c8bc885a30b4441545e780d61fa22c9c0250e5105de05781771c7e34da0bbc5930bce2e8c205817700d620fa0bbc9c3047a05dc5dc8aac93873dfc55645e79746102c69d8079107232122c9c593011e08e411b8c4715562e844e180ed158a348c6544593811e311c11c8237195234dc3ce85930e56363c2f38c8293872e946568c8701da34c4302c4e919d9179e2e08e8c8b2701041ea8d5b178e2f22178c5e719120dc463640ed805a01ec6b7879d00923b0c1358e9d056e0814076806e85af39cc7618d770e1907ee27984e91aa9041e6cd822e815f0bc40578b2c82070b5c15340af9a4a02bc0fd8c46815f34d46238d2502060fdc1d081070b262ddc233861f1eb602bc5be45938a9a0fdc1d0846713fe091c761410789de041a214c02d00923b0c7398247030609f45c681c2861f09346ce41fb89de11f42c98da91a1a38e2086c0f91b51040e6238d250206011c0fd830f1579040e6238103157a13bc1fb83a11dda2a14083867114f9041e1fb8a888207311c27783f707420f5402089c31c8600943e887cf0fa627e431d8105020e040c0328211085232d46cd810c88532ed46478c0b015e30cc65541fb93861f3c39d87e30f7601340fd83d507ee1d143e9863b0fa23ac4302818d031e011c72d84ef004a3c2c5e88219036210a2561c66d1d012a2677e87d10742153471b4a37887638e24aacf3d051a255241fc0791585159e6a4807917550bc617885671dce2cb22b3cc47107e0bc45748a5107aa270c3e787bb009a14d451b8b470aa6174c2b3837b15a528de4e187cf0e76102c03c8d2115a520fe1788ae916511f1611b8dea85e328dc69282f1165917b63ee846100fa279c79685ed107d0bc66238e4519060bc43e28ca885e300b403d84ef02b6391c1e982f116322e845448d2c9c8f13bc1fb8e470fae10347b881831ce611f45d04e4580f6311c27783f708160f847838e450f1622bc7318e470a6210ec21787d10fa61134758863b02e2121c0ad8c6d1ab62a1251bcd25188e13bc69b8a37190520e62e088389cc701ec6d145e786da179a722c4611b4528de4698a369c87270c313c6271ab50bc601682f08cf7174c11a867b1d710ef61fb808310ae1cbc26f83bc91e323f40ab88f09c7f011c1bc4e338c9211da710cd15160537ee2a585b900523acc70f872f072e37ec6f847919f7e1e444074e1b89a235aa705c5c715c503e607c873c9c1308ec2c04b9b8b822e6a0c2c24d03092e6e1288ebc830b0bb40c28b9a8e2300ac3884e038cce13b47cb8f289bfb0934176818515c92936526899a900f0bb440348478fba11bc2388d151bc9201e058880681df35dc024802d1ce6029c03d886103520ae407788468f53195c17d431188c61384244427385da1f443e787730f523cbc0f78273062137e62a7846705da1e243e540e984321c6c3dd863b0e8a018c074810c9bd73e0441449a78466269a6f3c3e1162d324e1f088ae8157324c055479988da3a12097c8df02e604ba086c54d021a355a1bcc2590f322d9a1a0c34106f1377e2fb84769073093c10b88389bb70ffc1d0854f049e3f6c3984d9389be1a0c29785dd0a6203ac252813b094239740428de3088e149c6548bf90e6e1ddc0f94a25944a1bf26bcc195080e05345ef4d718aaa0fd23d5c6210f55) (ReplayFast.packedGroup 6 0x230a3a2c19f1ced1cfe3248e748a5b0dd427881c485d31f5c01682e90a5a1f72396c14f05da06545264725830e29322a8c553157216042c285cf0aa110de2bc84368e4739d41da4719809633f221bc04900621f7403e852f0e32369421b47198aa61f7459186511b6e11da388c22512191c066ca8dca8dff11dc0e88437886e0072366c6ad0cdf1a942884661817611da322c1f707e918d66ee85ac8c4f37442bf461d8c92377c3494619967e00cc4de460b842e320a2f7ceaf18d911ee23d8a9e8bcf14c42be82af0a75172e79e861d0afd14ee29d891c8aa31924349453b92220c24489452d80fa01247618e73005a2ee4132817d17320664279c1d1003a10dc05e44b5806636ca23dc21718f5112615d87b311310b861cb82e0886b143c47b44298b8e173220bc16318d90f5651a8dc4877f112464c43bd88da13ec3438b148727154c2e785aa8633173c330411f89c24032080c557085103a62ee82a51cba18d2071c5310a5e038a062c58d094d02a646d8da6809b14344b8404b809a2cb4074804b15de00a402580a904e2031421a8ac4818b020c1cb87d10e5e1eec1fb840b0e7e2ea41ea8417077e031442b84830b6a14d46a284f31a7e098c2d886a71a8d012e1db8c47015200a4041872f072e1cec3e8810108f61f8c1238d25077a2aac1e9803100960aec15a83931a5a12d469a86fd0a621ecc31b83191a7213b44078a2b023e34da18cc5030bba0c6225ac029077a0f4c041872f0e761f8c12380a90abe37ec1bf851b1a6e1d8469c4393808e35e2080c083072e1f44399863b04e20fdc6928ba1158a0f54020806310ae1d4408084df09da34b469c83931d1511ee1ea847a86ff13b42e18a2a86330dfc7f840e981d2311c57783b701d2311c054840b152e016c18c883e81d303a401484b5077b0fdc42b80830e5e1eec795873b1b4e12c41cb8b4515c616d469b83bd1a5912d601480830e5e1eec07483f710ae02a420583b7152e016c3a2844f17420f8439688df17f222c469640e987a6237c1ea80e9015200a404187370eee2a5c0238aab17f200c437e83af0a4e10fc68a837903e634dc33d8ca881d312d4054852d008200a41fb8ae308f62d2c1078ba11a6a03a465285c31a7114b601483f70106215c571872f0b6a1cec3dd852d1b4e3cac5d984b10a762afc1de8aba8a7700a41fb885701061cbc39d8da70f763cac258887d0a6a060c3f1824715c62ecc2da84df1a6e0ef42d88d4d0b86353c4a68875135d14b601480830e5e0e842968abd14ba412455f8e351fbe2aea296c06b174112d605483d307aa237c01480830e6e231c54b8aab1a6a2fe437e80310a4e012c7fe8d371b2e22ec696447b808e00a41d0834f06a7051425a40e987ee03a469d86ff0f760d4c3a28469089e1cb469740e9808200a413883f71d6641243668b4b0e6e1cbc39981f901d10d4e1d0835287db154c70443b39de22dd2054c0a919050d4e3d087bb06a502a61d98eb30e6e1c6c6c880a91a6d09ce29382748153320c1d983ed07ee09cc054802908f6154c3ee847108de345479686fd09260f4c81f857e88f700c403e840b1a6a382c42283d30a362e5c75a8ceb1a5902a60548aaa84e702a402683f7155600c475983970fa21cd46d58d2508f634d42438d2d173209cc2f6448780621d441e98b97075e2c04623447b8052171c705884907a62e5c62343ed87da2e82229c5c3209510f6014822b045a19141f585511de6121c305843d0be21f1c41d87ed0cde14b40f9440d8a9a11ec4ef43ed876601e464143b3809a2cb20e0cd2d1a72154c30c417794323b4a057c527076501e658f8eb2809b01e4692807f076e013405783d3081a0fdc0bb8ae90f1622bc69a87690c420abc04783a107da32a409281c108a50fb67768bce8327118c2708f971ecd05de02683d503262b140c9807f076e0134057817707a600d41fb83a108ce2e845cb8fdd1a6d064e03f83b7015e05dc5dc816b081a0e84023819318da189c5e5419380fe0edc0578177177205ac0c9810d1951064e2068bf882ef013403f83b7015e0f5420683a102ee299453e8a5d0ed2023c11e8a8501623ecc0c98abe82ef013401a807f076e02bc1ea840d012605dc5328a7d07da0ba40868a8487db02c41f64177809a0f4c3c583d514f6011c29383f702ed0e3e0828023071d01e603f83b70c0202ba026c3b7009a01fc03c404d8c0201321f6c3a114be011c2f3406980563d5c14f82ed00d21e3a129c2ed008e094a026c04d1a490c3e05882ed04a718f438c83eb1ee9064e14f802b05da1f74766846105ea18f44a18039055e39842fb85f308ed043601583a1008e0c3c1f5863c809b1034086861f0e46043401a8f7307ee0e8448380351ee632ac026806b13fa04ec138840d07ee0e841768df9181602c4388873d0f7a1f443a88417082a13b40c98bb4809b013401a8f7307ee1ffa026c0351ee632ac6fc82ed08ce09c41fb83a1138602c419287110eb61c943de87d107da105c20a855109da172c40a8701155a0104011804d0a7601920c9c047149a1f8c43e8f2b0326094c2f749c3881a2fea483ceed19511ffe0518ca88e472ba4086471188ce1d5c6c08fc284e713bc623410d821a01fc1db866b015d0436139807f076e02bc086872300b600b41748c6d0e222b12391c27300fe0edc057810d006a))) (q (q (ReplayFast.packedGroup 6 0x15405387f50906074453c43938b02381c2c14161842e322c636816117950cb629f852503d218d218fcae901c50c3e49189250602249a179c73f0afd070618083051222055c48e40e381c633f2077c71900da2a2a071c06d0e320fb454580e307da03ba071c02901c60fb403681c105e60c3c1e988df01061cbc6ba8a5d16da29aa187c07d03820f4c07185530cfd0bce036830f03820f4c462802901c60fb42a9831f14b60ff4554886108da004c007832d079a0f2c1d883af0d1a1dbc46f853f08ae1eac356865905e609a40d28e0d1d1e16d426f8b6b028a291a18fc7dd1ec611c423780eb1a2a11141d6430f8382038c1f6806d105a3e5418783d30052020c39788df0ec2298c408430f905a174c1e9806d0822329c46f8e7f061e29a20e0c0e307da01b421e85ed090e2aec430885d065a07042da88ad14b507063468861003211b42a983931e2e0e9c298852f094e070418f8fbc890f00a41fc8487207e1a341fc80290aa615fc04188570e5e137c298852f14b603ac408813b0949121e01484868bdb10f401480e307da01b42e9882d08222aec416848781061cbc52e8f3f150910462a9886108da0e4c2088019188a14c429781c10cf23ef221ec0e307da01b403e87dd1f2a2184238846f15760fe40148a7d1a2a0c6457185c915810fb659687bd07da121c071843d00da08942f68851042e354c0bd8c1510a61dbc11d43ed80fa038c2a9843d0cce0fb41e9867f9ec63eac79a87dd08de11c433f8d15168119fe2d184cf103d0fb61fc87dd08de11c4012855315c616d468a857f0d1a0fb2333c0e300fa17b64308d2c887b3e5421e84879cb21cbc39d8f27174110f641685d3004a34b420882471fea32a2208c39310c200642a98e0d0b5a1ab429f853103810e4e430801b0032154c2bf86890cf238440e0c46d0bfe115421f843881c734940368aab03822cb4071802917420d0601d8d7884cb1bb448741c181c62cb413284ed00522e841fe81c1048e2e4c410426581c62cb413283d31a5a053423382b108760eb41d7800f13cd09965d0802907fa215a071c0e301cf01b455540e38f7a2cb40718f9509c212ac03e855f0dc6091c132839307a63d8c79a8fab03d6320c10b8eb31b761cdc39a85c90eee1c6c6d580e7006e2fe40af843c845719242bf40e380da2aac3de8b2d1f2a121c27784ed0456311c0ce8d3901c6292a115c4ed09de1b8c1238029191a354c7598dbb0e6e10446c787770e361d545a5827b03de08ac1668340890f1ef459686e3048e154c3fa807d07260f4c79a84cf07e90e4e0148e5910ae1cdc1f28a9285d3199c0c940ef80da293a071c78f047619fa036c06d1dbe1f8c036871901c601ac07782e91bc23dfc5dc8e731d86292413282391aee311c1c98edf00d6326c666836d05da088c16f894a87273b7c03580ef17723dfc11c82e91bc2311c0168392890724cc05240e381c63b7c03640e380da038c03e8719090621846678719188e2c3475987351b5613bc03e88610bd9120e38c806d01c6311c5868eb3072e1f443978d7500fa154c2438ce519ba0fd4329848308e211bc5f083d31db51fb6506831881c701b438c8e7d03062e6458987ed19ba3394071882517c11fb65cc84879d661cd41cb8dab0fa2121c6724459902226b20d8c143030e101c2728e6d0ece1d943ab873b1df101b603687bd00f600b40d883db163106c62a9807b07ea3b9c027860f07b610bc40a83ca80db20fc3de883b0fda21240d8806d08b221323f6c83f109206c43de883b00da1fb4426cb5f10e6336c2938891169d212656781b1907621240d8884d08b31ef4036886119b620fc09f845890eb00145ef484d836221243f6c06d0f7a20ec0d38cdb107e288409f81791b461a6443d41b18f7a20ec0d88861109201b466d883f02f22bfc1768141030e1fb20d8c83f0f7a06c41e98f8d0a7e20ec03681a70c1e336c2228a030f422b7c57f8699053e22520d8c06d0f7a20ec0d38849107e2134027860f07b6288421f83cb1b46358444d81b110ed2136510884d1b45212641d88490f7a01b44398cdb107e149c5e08891183121361ed8cdb02f22222424c06d15d520ee41f883a908b338c1e8483b8f7a20ec036803107b6077c0bf884d1631210600d81d0907f1ef4027860f10e60f6c29783cb118a1eac33d8a9d103a210241dc7bd009e183c1ed83cb1bde2a72407cfb111f11fb643d835d110501b603686970fd91fee37f8477086614e2036c7ed0f7a0f6c027860f1c4a28841e588c5087e01b4407876f138a19e42a9823b1d72168432c835d05ea1fec7da47ed8fda1ef240ac8c5101f37bc03a82230572116a3f6c8730c1e0f6c02783cb0a5e1eac42c81248fc71c6466047bd8e32334a313c3db153a2104462881c85c30b843e845f9830212e442645218aa60fd44f38626886f0fe41fe8b8487271f7402480a5014e01f421b88c31fa603d4069801d0a4201bc0f581d104460b9c16f85f909a213141c98c8915ae0bc45098a29144d047e3e88eb1023d1eee2a9867f07e9189e239862707691e8615786250a623cb23c7c5cf0d0a22fa3b0ca4514ae298c52a8029010e0c3e6c182ed1ea622e2015c02b061d1c9620180470e491c8e01b872284a700ac058825288b305e442640ef8d2e03ba071c031022a05a406d844710561164071473f8e7e) (ReplayFast.packedGroup 6 0x2f9221bc87305d2183a20dc5310afd049e20b869d0b7a1aec01e81271c2e2602093c03d0b7a1aec20d89811faa049a20dced11301105e01e8d3685ab0b54358865107e90ee62df84050d3a093e12783b8881f16fc6ed43f78d6e06e40cd85a88773153c1dc8d9087db09b449e43c595f63aca1e1c02914550f0601d83788773204c2cc43958a9e1a8a1b7c9e90d7e27ea1b2c36506de31ea1c9c61d07e90dbe2df8d1886cb17242de8c9084cf372c6fb865883830704133814517b906161b2818512fa1b144c0436592ee25cc3618970823f3f3c08f434f82861c920d8c46703610d0e10b8abe865b11b44dd41fb83f61fca18fc07b0bf10c664cf803c861b175c354430b87ee10da166c021069d088615e822082170b3408542f7950e219a179c07d10bd0bc601e8b4c85770aec28f42e9874e25b2163c8171f1d0b0e15f8df2855720bc26b428d89ee05fc1dc42818dbe1b244b04267829a070212dc0c9030107a66e5843883a32bdc20b8c7083832c3c0a48ada833f24bc314893080db309c0364127824e067c36a86db1305067e4ae86cf12bd065e4e7901914ce1b744c2419592fa260435e897e830b1b64364898482e70ad431b416592b6253c182897e82c323bc4928303124d02ae05581610db61b2c4c2416192fa1b1c4c0412792fe25f4369895a823f0bdc09382f481e312b44d989b7060a26d2077c3651ad5038e0348caf203222a2055c95b12ba1b0c4b0406d8fde09a42d740698e1e1994182830d128501661b283610b5d015e657814b029e2cf201fc6f90dda2c8c787403d807e038c03d8da30f5201b418f803d08f6089402b8ca2807b038c01e87cd00da1c64071803d00d2016403d88610156326c6728b87030a31d2055c0e3007a01b4034884680b301ec4308bb70f8a08dc5088c47034e39e40558a8f14b2065402c406981c600f43e680e3007a01b403480ef00f6368c43087a9150a2aec53e82ed0c0a29dc6f0816d11e6051c535406981c600f43e680e300f6368c01e846f08e201a41e98cb080d3038c03d8da3007a1ea403680ef044a11bc23888610c0200d468a83b50632144c42f80f1042e01a2078c39b18da32246468c1509ce103a034c39b01e2047c6538c591a9e30142e4806881e30e6c0b980f1023f047c60f8c6505da0dbc4f1411f89d20bc44f18e570b92096a078cca70f4a3162077c07b1b4621842a985d3046e28444a28b350a7e376201fc03f01c5039e082803b185502ae6728c3b17c100f6071803d007f08e4047403d807a00fc077405994fe193425e403f81c60164055807b007a1c6401a803f16320f4c073403f8e3200f401f8b8681cf180c63a40ab8aa601ec1fa83c70ba608dc0554059807e00f438c80591929019608f875080b3337421b8ce5170e00ec396403f81c600d401f803d00f601b41f08b18807f00f403687191522038c01e806d0e3200fa02bc2ed122500fe3ee8c9b0f8a31d410b87a900f6089401f8c471bc227f404789130bce070479e8915085e0aac23b86490a7500fe3028ce4807b039c0b280e300f6368c18f805700b211cc230806d0aa600d44f38b190e82089479e855107a614842268dc70b9e185c01f853903d600f410b829b0bde05846448e0316ed00f629c85cf0af606bc1e9807b1b461ea423980250aa6157c01e819f04d2019426d85b314f20f1405e8dca80cb16d40d785a107a200e4032872b0c76363c3e9841b01e20a04489891d037a246a078cc8909da31fa01fc3c30782133407b87010b6500f62da84ab004a01ec6d1855f09be1314260841b0fa21f4c3b9863b00ca019c7858039007a00fc0f783d101e20b1c2d18e5706860acc3b1819713a6275c0de89d4833f067c35784da82cb038c03d8da3063e015c02c8473078e01b42a984b50f5234544aa828d044a14fc19689d90b6a173c2bd801703d2370c78d84cd098216cc1238269056a0d54154860b03a212dc0b28caf1912268c13e830b058507461cd8913123a245448b86d7060a32ba055c7bb072501763bb874900b90166036831f01c601642da85cf0156099c03d8da30c3a08943d4850d09c60742133c16105d107464fa89e503a211dc4b3857913b507462fb82af13c20c2465440ab80b2173c0718dc309c6143403d8da30c3a16d4036831f04ce1ea411281d101560a6a133c1f70ca21bac4aa41d193ca27dc4fa89f30d7a096a078cc6d053e2d4202cc0e3063e015c01a80f10aa601ec6d185cb0a62074402c8635078a228445740f18aa601b418f80e3044a01ec6d181f700ae0bcc298803503ee01ec0e880590c6a0f144578e750ca2192432b85af04d20ad41aa86370e0a143427180f11912085c12d89e483a31fec32886490fde16bc13482b506aa18dc382850d01e234e2055c5ef029e0ba202bc06d063e038c03d8da300aa08942a9803503a220bc74189e708e63cf41338521089a04742e786250c2e0e6c17580ab07a2015c26680f7206a16ca055ce830a82168c055426781c601ec0e889e715ba368c02a895512d23c6a0e8c0e3006a015403d8da30ff60fb40e886eb12cd0746071807b1b46015401a87fb0c9219442f9831f0aa61fbc2d781d109e6099c15c8a7901fa39441ca817d0a1e18dc384852301e212bc69944119c0a13842c843ed81c63784019807b07d90ba610b829b1aa617bc1748c8887db)) (q (ReplayFast.packedGroup 6 0x3cf409282fb021a2f6466580b11f66330a086c10d00d209441b38f04815f33e46518163062e17b2056c0af035a07ac00185b5007a02b40d6804b19aa325402580a3199d06b60578349007a33fc2fb8ca282bb1d0c81040af800616d401e80ad00ca33f402580af035a0a6c64a804b0b6a07e40ae84ad16a507e60258031010a173439783d317020ebc4dc847319a102be02580af16f212b465540af8096335402580af07c906b62848115111a20ac22381691e2612a400886f703c606b4154404d809a38c20f5c6970b01076e1fc8d30832b120423889a0830b1eb422d801d0bfa07aa093c597194501be37a8f9a80cb17ac01e85e8809b1cdc0fc872e8007000c032803d086d000e0018c6f009631e4001c065009a01bc5cc8003024e2e6423d406f80de0f14026406f80ca00f40498003009a012c66b825107950136032804d0062000c35d8a1f04fa00f41b28b8f00922e641fb8185032a02ac3468c1b03b62eb4037404d84fa019401e80030d760d945c78b9909c601321e5c03d06ca0fb213ec09300ca00f400183cb1bc21da4651826d04f90f2e2e58b2084fb043412885bf12790436665810d17e5088e7bc881880cb19ac67b822300ca0742111cc7900cb33f400185c9106d000e0018cfd00ca2e6428f83c48007000c1118cfc8007019467e80030ed2147c6f08b9900960f2c01e826d04fa1e8449e894704a210e21e5c04b07fa1a5c667804b0ed232540518cd4878b012c5c0400399fa000c01e843703a233f4001803d009610dc586804b078a335a13ec5c119dd000e0018c85000633f40328af919122e645b981d10bce25e464340039a6a33f403280030b022ccc2f38436800733f40328b99095a2e9c0328cfd000612b45cc81090bce389429a85c716ae2e941fd8027116504260258b991701000e0328109111a31fc67e80650212322413e81150a060e2c0b381e103062e641e5804b16e2000c57b427d82123214084806519fa32242c7811515f2012c636866d010a1cdc4638fff18de174c643410999fa0194084827d1a7a2ccc5cc84ad174d09f64468167022a140c1c581e1009609f41f583cb19bd0fae02581150a06059c1c581e1111a0f2c5cc8b0f07cb12b45c1427d822a140c0b3838b03c2060c5cc827d0797013c1ed80750796134c6e7427d80962c340258b8100070ff40a6888f000621d2084c27d1a7a0f9413e8cfd0b8e019408a80bf095606bc69584fd00b6091408443e599fa09f469e84790d2a32bc2e3843c84fb33f4032888d022a2e6402583e504fa32ac66f8b39175601d40a585e7041e3a646a4427d87ca33f40258065111a04545cc85c707d62b445878e2500ea179c29a820f1676094413e43eb87ca01941f5888d022a01d41078b99173a212c2f38d2887d7019467e804b07ca171c4468b99170602b451e43e599fa01941f281150536389403a85e7112621ca1f2ccfd00ca0f9457f866d0b022e6456785e708a22cc21f2ccfd00ca045405785a300ea083c5cc8b7b1096179c65640af8b8e19b47d681631c3a1cdc39a83e507d6231c6d58429091615b41e980ae8213285c084898c8bef33045c784030a4511ae201846a8b9700f42e545ed95e6332a215c42b0769179e28183db0ba6231408a8ac7065a1d122e9c6a7009e140c1ed8075079623146e784570701173e1c584bc8b970c5c68044bd822a12f22decc6d190e37e463745a3809632522ccc04b199d165e6808cf917d202c47d9406580ca33f401e84370ac7012c669454187b6183c43985310a82113218bc2510a9e2c2456a873d062d0ab615683388a1f1a7c04244e998fa012c63b42238a3e0742095c38b15da01240b380a7047e088c6e282a31ede0cd433b812a897b059c0f3406580ca320a0e8c04b18dd064e0258c6d18e20744336819283f3363c3ba873b03f111ce79f8c94867708fc6b2833a876700ec3c043498d2e2c6a18bc0011a850b2e39e809c8537012c66a40659a6a33f425e829b00ca11cc16583170d2e311c02584e906910c5e34b8c470b8e2ef42748316859733f41d982ca8537147c032c47319fa12f414d80650c02012c5458c4709d20fe42cb8c470b8e2ef43e9863b00961e2c41583d3183a2f6a032c29b08e633f425e83b30096333c62385c709d20fe42cb878b1e7a0f4c21d850f00c90ece335847286930d245c04065919e28e403285630765165e2938f4e8b231e2c79e843b07a6104a2c1c04b09c2333a14dc4730fd20a6c67e84bd044a160c1a4854d0b8e297410b88a307662e722c1c4e11a490a6e2398cfd097a19ac2e38225095e0f4c208850f119e27c47d2829a8b03012c586447388e633f22a8c4e1154d0b1665f82c48a83013c620453b817a07f229cc4630a9a2b64003900e8a4b09344e34523814633e2290c031115e371c512451f8c1e21cc31382e889ef0fd42d383d0863b152c18e44f388c6056427282b084e720ac75982730e6d135e0108f40899b012403844c189be21a225ecc811a5e33ec25e82250b8e2aec6a98918897b33ec0258cf719a112d65cf83fd147a2caa257c0550f1622bc7148a1a895b0ff451e4487824a1eaa13ec27d1bfe38b223dc04b19a111ce2e388368597171c287841112e107e62dd854b04a210244ba884b1a86200440c8d5d0596165c0fc851700860d443cf443d8cda1db221ccc9f053e) (ReplayFast.packedGroup 6 0x13bc0828cc883270afc07d83d10a860304322416388f2053c0ef817f0b12058c3fa835d032634d403e8055006e007423c81df02fe1a840668ca90dc60a3414288ee83270d7402a807d073e0f4426781770fe223ca0bbc1010d4235c473a416388f2077c0bf840b082210d2091c0371186080c700812301bd058615c82b70e15053e02a8c5d05ea31ac1c68479029e12e40c08ca902a723d44798301060a23c20a7c58902a6053c654415398d611e42058ca9026f045c02a8c5d05ea0e3415b82b9105e00dc3fa805500fa04dc0a9870b0039054e12d80f5061e01a4121857d118504de479816103ce23d4121850d060a23f42ba86730dfe0fd2095c3c11741049e2218c56824316e42a583fb0042020c70f87910e6e1cbc1cb86690cba231c3ba871b0fa210647b3840d074a0e8c11688ab0be21f1c12a88430ffa0d3429e8594822b1ed45d04113821e3d1a086c0751955002e0058d3680cb3eac02a807d006a22bc0468ce3021a1fd2005c065001503de371825d0fea20bc02a807d006a37844fe8841003a03dc07a83d11b7e3cf2085c6e3048e075472c40af87f2138444e4099874200aa03cc64913d637a479e40659f2a158a005cba11a6e01740058065004200ec1fe80af1d661cbc39d88210132091c0c180791af234b2084c54d01062b5439782470e7630b403c40af80420dfc69c400b80162cb203cc5d702ed01960848d3700bb102c042402380ca2b0a005c03500f22ba46f08f7313fa04ec0578cab004600ec0058bfa80472d742338023016204dc1f4829f0eba1d6402e863c815f00d47b98ba107fa1ffa03cc109015e13bc03c83fd08fa33c41e9873d115e3ac451b410997421b8462340af9896102c01e8c48810b00f469a4079974a102c01e8ba280eb119c2a78fcd0e360fa43d1406f846e345c048803302f901961768e8880bf39c41068e6f0e6a1dac39b871b0eee0564010854f045a22ac123881f030607147cf81c300be1c540f681ee803f152c2dc8e1c8037195c1fa400380361da40018065003e01bc03a81130b0101d603a806f003e006c3b485810a82006c3b4801f00de33dc2c0407580f233dc01e807480df000c032801b003e012c037811319a501be001806f0bca02bc03cc563003d01be00d87690006019401e807919ee01bc0e8801e80f30e2c03c406f803e012c01e800300ca006c3b480310b6a01bc024812b047e371473e81c111de091c0e58e671b7101be00f804b007a006c001806507161da42da806f0956140c3538cd5199e042c08481c107fa0214214872f07a635d45ed832d125a2a0a085c0bf022a059c0f081831d661cbc6ba823f029a223c4cd8989136226ac4d480b50c86042a037c04b0ed20c2c66a84b50b06288a00fc01b0ed22c8400f806f1dbe3302037c06f18f1044e510888480df000c032801b00de1794342801f02261dbc44285091cbe28845f48ccb16fe33140a2825106d5044e001806f0bca007c0578cc680df00f400f8031198e0f6c712853f1449007e00f801b0ed22c6a00fcc7900de2e6400d800300ca0e2c00f85e50d0a044c0b78833110a142473e844508e2079c74b8b26822701bc5cc8d0f1a0e007c00183a1003601941c58031022634041ca8bee82270534231811502ce12f40ee84df0306232c0a6872f0e6a35d46d58e48815b362c573406f80de31e203cc16f0d0e20cc2848447067608fc38382dd067901be03c8b94803f007c5cc8e7d030601fc01e800300ca006c0958f18803f00f467f8bf1171d006e67e801b1dbe168c67e801f00060194056801b1dbe2e64090806f0d2e3b7c2da811307a6012c0c98b0c8227012403e8031099a01cc1d78d8d022610fc29d40ad8006006c00f806500de012403e80311b8a39f42cf819907ea181c00e8e7d0332029c766850904063cb4563838105e6079a037c509022a05a40378e5e803f006c76f801f015a16f463f40ad80363b7c5cc8003003e179409085b5015a27f46f08f7f027615e4093859908f613842318590815b006c76f8b990006007c2f2812119fa02b40a983d30b4616d45968ae30b9a012c013816317b902b667e801b1dbe2e6400f81210006168c76f8bff07a616d40c981ad0b6a2e645ff83d316562bb408a8031047602b42d4835d029e3a9c3e88eb108c6138420983110876196c1da8ce70022073450241ad80962c3a0c9c14b0b99054e024807d0062133403986fd075e2074298843103f902b674e82b503fd007e001801b17323b7c2da803d106a007c274819318f1007e01e88350482007c25c818111dd007e00d803d00063b7c00f80491b8a091c2da8bff15da02b41e9820f1caa328a056c01b007a3b7c00f80491b8a091c76682f5000616d46f08bff04820f4c0568b2d0b9a24941818152815b00f4056410d81ea0072056c52319fd006e056801b015a000c08685e5015f150403ac8730a5e04540578074821b0434056c0ad03a202b463c41938096064c639410d807a33da00dc3db0dfa183c174860f087e1114510804f0062000c0328e250a12166c29f85a1159617fc00c801b0cea196413381bb0e0d02be6b18e24815b147c2b18003015a17940328ca3015e1a5c34185091cbe2fa45c78b1b004e051404387370e3604341178cca821b051457940af971e328c00180ad0bca16d40578b1b1bc2023c3d085790af6)))) (q (q (ReplayFast.packedGroup 6 0x20e4005405d821a017207cc2ed030e1ca439e8e4f000a04c411840f789f61e6474385d70d4e115c22a81a50d020d5c38440e99a3e120a072c25f1d95032602a87f5090603ec4228a788047153401140c580fa11b457a8e910f7d02f652188de8017002c64140b3830e1ee202fc991132e0c044ca400b80162aaa02ec5511565002e00580b300be017405e85990816012c5c389fd05e6324a05ec0bd0b3218040628c46817b1e742cc405d80be02cc005805c80cb1dfc04d405d80ba349401a89a70c023e5403d879d01ca04740328b690e3e2d6c5be80bd05da0a7c75a8fcf131d01964d3803b07fa311c0328ca8817b2df41098bb080cb03e4727405f8166002c05e805f0816023c574823300ca32ac06486010f3a311c0258be301b633ca064cae9011e08cc655809319be0e8402085671bc200ac6014065811e08cc06486010f3a03943ce8065188e0414025811d11c60a7c64a40e5855e1114311406580962f940328bcc8193023c119804b19c2325c032c5931f99017e05980bd00161fd4371808f15d227f40328233050a292414383d300be18043ce811d0192352c65588e711ca3184182830106e223ac4718a0b055d03260648d370b7223a40828bf88193318c2dc8f5f129e256c3e88c1f060a401202fc9fd0dc6023c14387f514920a141198ae904ba015403d80f700f2017c30f80bf024e03240bb8d27096625c44a7897f134a256c4a3897b0a29031606180c481b7305c0da874c817b04ac69b40b38ac602f402e80bd0166002c59680db01ca311c07f8d2c81cb098c40f807d081600f46928eb50272156407483d301c903a60908f3481cb01f409c8263103e060c01080e507c603a40418737072e1c6c3e88fe71a72406c1de8ca881d31e1c0418bc50e6e0eec38d901b183d039675a854908da00840418ae310ae1cdc2e184df118e34e421584a3006e0ef40bc40db88163e541f08829001a029c7ca8599075e0ec4222843f0f661d2c06d40e3828a1d1a059c00b017a2cb45d0840b0166349401e8d3500760ff407183d311be311c5fc837711ba0544696839701ca1f440c184531d0e34e2071c1b7188d02ce02e8d2501662e8407183d311be34b445d8bf881c70b345198d2c816722340108eb30e6e231c5d08bf907fa00ec2a681091a72170c65983c30ad232a40a286d7070e05bc44380b281b73b34411826300fa0fd41be85b30bae386a05ec0bd0ac503160258bda817b07040058d25021606645968d35017a048c06d81db018a06ec0fd40db87f603140dd8184818b102c03e80c5025a3eac1d681d11b7e207c15f8ef4818b111421f8e5d16b20fd4297848d092a124c074814f035a15fc15787a905aa1bc414880e2817b008402a807d18d61b8c3fa82b9071a036c0b08247030602f406281d107a607740ef812d15c606ec16a82811ab1077e1f1878717f90776010840b07f604b40dd8ff50b1507467d58dc10759053e34185dd029e129c51d8d8708de38820a7c445087e39745ac852f1605048e02a807d006e111c41582570a6214bc5ac80bb003a053c09140c5846a1a340b780c4817b015403e843f017a116c00e83a91e69036e01b8447105605a408b80db147634520ccc11b1a6904b61e98198823701f423683f51cba1554236805500fa1b8c3fa85a707a211542648b590d121282085c10b02350486236845509923474250867d196e20ac0bc411b83a2102c08d8af1053a2d1a08dcc6b05722cc437182470fea157c03e8121023604b20e8cb31105e102c14e8aea83832e843da8d368333008442b40e98d1a08d40748513033106ee26f85dd1b262c0c72e852a835b2e442c241998b1a12920c9ca331a5d061669684e71a71008e2338022819300d406b80c91e7a080c00e41778fea1b8c02a807d098a29bc27b41659a3e015403e826b056e082c1e887ad2069002e0058c8282c70f3c3e54153872e1d5c7a88e6a8017002c555414f80aa0582090c45b099e17ec2fe9014822b366c5b3410d89c22aa200fc187137d002e23c800b0ac6045403e801f011e00d457482330dc61fd40468287050a0d7403c810d0b720594654410d87f6043202fc7f500aa01f40a9401f801604542b1805f003d006e32a801a815f01f40a7405f80be04542b180af0331017e2058563022a02bc1db81210ac604540b180af00fa017c27684ef189231340bb83ef0549017e2b1811502c602bc03e83fb08f206146248b2f0042184c02f4185846a040435081770876110c2308db710162ebc76d85b50cb60f4c2428f5e82430a740908aea82c7158c08a80af08f2015403e85890fea054e0c9848281e70cd416d81e6815f20bc63582b908f2162437180f308b617f42fd87f5099e01f4057855f202903ce02a807d02a502be23c8589105e31ac37180af0fea060c15c83fb089e1eb422d84cf0bfa2cb40b18d2f17f61384079416388f220bc63580550dc60adc15c807d08160fd43fb870b1f5618241e983ab0b0e138c1708414815f0adc15c805500fa02bc0a9c3d1029f1fdc2d38644826f0c1c2ba80f0815f00dc0c2401f829e102c14e87f50306007c02a858908f2102c4178c6b18ba0e3417a80af194e12ec09b818102a502be2dc8f670faa1f3c3ba87c9025a113c0574137905e329c25d8136803f32a400f8aea829f053c0b181998fea060c5fc8b2d188e) (q (ReplayFast.packedGroup 6 0x34bc69e810503221c9c61281c6815302c409e81870151096e12d8826859b140420f42c38afe0aee0f0855305750afe0fb861a85772c8c2248d6a856700f444081e11d9230bc734807b0aa60e4a033c60119421da434a8cab13fa378403d85d90636019c212826903b235ac51842af8de236f479e406780ce33d20bfc17f0df5096e0168bb904b6075c76e42ad8bb239a2150c03107be394c530851b144a2164009864484f7000c44b8127806240cc093903684d328fc381425582ce3b52104c1f10f6e2822103c55300f60fd401a81e107b23d0c20f8b1900da0982102c2351d7105762ea86a709fe05720bfc7af07b222bc310803500f61134093842f04aa0f220b9c33f11a904be150817e80db00f42a9807b07ea078409781f701a200cc036861b0d9a19844aa8205040e1eca036c553007a0784097851103b601ec1fa80d107b235ec462844308ee1b343398e0d04d205cc0368704840b16ac2d686350d9a08241028661003903ae01e81ef07b2076c2a981e11056111c29780eb09421a0c13d41b383c2154c26284cb07ea06cc70642a183c2154c0fc83330afd0a762a9807b07ea0784236826113ce3cf2130c42f04c10a362a9807b051a0fd214dc55300f60fd45dc828d892207b2078c0f1195d0a0617c803c84fb38cc1fa427b96461124323426793de0f7c18d8815206d09866e8841b0899097e43889ef0a62113212ec39b00d1096e1ee8a9a84030e6c5b08a410baa1a9c27f8b0509b613642198201139909562cd83f4813b09340c88407013a1f9439e42538076085c19782a0834b242447f8279120903e675b89ee81ef03e40da405989f211b47708fa880971e6474380fb034a016402583f301ed092e1d0825284830bb41a7415d99720d6c1f787c102ba136211dc0d10c3d08de046859d1b6508c63458f3c8383111c61040fd87b235ec01b8443076218842ec841f14361d2c28c85ab0382131c1e440719b5a3eba027cbb9006601ec1ee804f00e1019601a807b0f5e0f647a18b8b1f26110c07e846508b5000620482590a66000403241d584b207547d7422f87a62f52093c3d91e86049c1d8422d96de0abc3128f3c84533854657420d9c6e1cf4727416b82d63b8a03cc07b00f1042602d810881e70e14079420b82962f0a0e0c3d9038107fe6f6803c83fb0adc16141fb917a00f2067c0cf007907e66cf803c83df0b4c01e41ed94e200f20f5cd7f007907862e8803c83bf19243474107820e1cf20eec5db1ff1076e298844b118507462838426819304e40648b2c82470db413d40c99742074401a8123019230e46418aab1952094410b89d106da1f62064c123190634d40648aaa82471fa4091816483a32e840e881651dca03446548aab01b62fe20e8c02d134e32a4204854f01f107061e68d11001a3d0a0ddc5db062906de5188a05195d045608a873c81f3050407c400b80161d4a0dac00b194506b60058cfe8357002c1eb419980162faa0c2c00b17d105de0058d0082cb002c67e41618016346a0a7c00b1981031e0058a9880e301c47c980c6827334946238601165904c65f38b88825b1784617412b8f5e2e2c01a8f43024f371c2434123977227bc1ef849b18a104860058cf88237002c63c410d801630da085c00b163503fe1ef8520817b1f0c159404b84c20aec186400b8016102c025803d0ac6389429f8ab680cf0e845dd82531821012e02580668113012405281a31b8a3a74500826a80cf334c21b800a80bb09344018d8880172aac033800b00ba157c09140678816019c0448de480cf019c05e800b00ba1ae45d040bd80ce02f401d8ba0817b019c1e9878b0a4e2e8402e800b0b8e0ff41904067817a002c02e85c7042e0094033805500f6271c3bc82470a4e207c79e8445087e280c56584cf1e35019e02e800b0abe12bc1e9821704e219ac0338ca9188e002c02e85c706da2194692406780ba002c2af84af07a6085c138866b05fe311c012805d0016171c69284ef11ae15344e3824b1cae1f443e9837303561dcc31d856903de019c70981050f2d032610b8879174102f602e855f0016102c13885e50b8e0422044c52700ba002c2e386aa80bb012c07f8a8b0112017407f840b007a2abc0058a5b0b820ff4588837911a614d401c8aa31e61017602e808981fe2ab202ec05d081600f40058271006a015403e89fd0dc625bc04781650f36022479e405d81fe2ab402e80bd0236102c01e8055001609c406481210d1a01540b78dc5007a015468f810b07a208a422d40c980ba046c205803d00aa002c138812100ba02f402a80c9021a3eaa064c40b007a0f4c633812b025a04e205ec11b00fa00dc05e80c880bb049c02e840b007a04ac5278eb3072e1f4420c83f91551049e205803d02561b8c123812d024e053c0984127881600f43718247025a01f4080812b024e3b6c0a7c3d31f322942098cfab1b8204c209cca4f14c61732098c3ad1b8e1fda096c12b00160fec52983431b7504ae00585c1157d048e138823f042e1c4207fc0ff1a6903d607a8bfc82430294371896f0e19043603e80bd0816002c13886e3021700f42d387f71b82082c2fa82f104d63afc11d82b506aa1a340b782ac81ff102c07f8416821309c410b822512310366052800d01b103d60828c4a8113015403e80890dc61fd4707896f034203d415b864a81ff) (ReplayFast.packedGroup 6 0x2f02023c1650956000404981af114e018403c804707be21c44f781e10aa607bc297843b1592069c0338bf50da2126c445406793de21c476284430a2239d413386a5164501860008bfd13de3b1421d8ac91a51011e00080f9004f2fec7628d26803f1e545558d3700022fe401380470042007c178404780f20084697803b00022fec0238d791a4d011e2038079009a04a446f8c8507a6085c503402780f234d401082f10aa6078402680930d32069c37d81ed109e0c5424782c2803f00f428380ea8003011c09383d90842137c00080b9003e041401d8151008e0edc01388310e661cd431d876b1dee01840e181ab042208640c6818f0179007e00080bf155e049c02383d90172007c4538aa8803f000405f8aaf024e3d247c38aa68003000409380bf008e0f640338d25003e311a033c0790a0a3d2403381eb038e2ab205fc047024e02fc81b83dd01aa0b1c307854103de10b427c826681ab0354093804707ba3d240238b89024d03563ca80b9008e049c81b844f07ba02fc694847f1a62115412f82c6817300043ca8c4a808f011c0008c46808f02e40238cd28173259405c80d5003e333a06ac02717d902e605c81510002009c03f819f01aa2fb405f811d08da2a2c66b810500f233546d1882d02f221ba06ac19f017205440008067037233a454a8407032203520dcc00100ce011c1bb8d30833f02e40a88127004e2d8c18d8d311802335a05cc02701722fb463740b9804e061c12680b8832716dc3984127809a1e540bb4001824e000406ec177009b01e4042400181ba01340dc8f9d0326013406e81bd0c7e3e74000819e837b06e40de8c8500f208bc64341bd837234d403c8027009a00ec50a8d36837306e40de872f0e76037402681d110b60bca0e8c0dd037206f4397873b009a27440f5819e837306f439b8d8f037203740268501059a22940f785b500b607441708fa283a331fc7c38c86837b0514418804c83731f8406ec0dd1a6a01e40008d36833f28cc69840dd824e0f4c1ec819f19a622942ef804d00b602fc69b85530252328413480dd0d6a35ac33d831e833f01346698c831a6e07842a982170c19049e3da804d82ca2aac1ef804d0846059203bc1dd1f3a37b42af81af04a201dc7ea81b91da2385c1af8939128224fc0de893680ef07746f68251084e024c7c58d390b7e02ac49e8df500ed01360b28aab009a049c098c1dd1f16177c7ce8ded10e215e42bb8c8304a234e449081b9033d049e0b28aab009a038e6f68d36813f2bcc53d404d809a0592041ce970e0d013604f80790106013455783df17ce27bc0988d3108760c9c66b87e11a52057c2318963056212c4287409f955a0f7c11140838b12020c04f8aac81072aac1ef81d0809b0f4c026808301c6049c0e8c54b017e2984438852703a216d40a288d0824f038c2c4809f826233545f38d2f04b2051404f40e381c60c6c69d40e390e2149c09381d10b6a038a093c0790262335c5f38d31004e34a40af846305f5020e02683d3004e1f84093822300f234a4643808317ce1cbc29c8d3084471f846938be713de1084697843b0981049e1e9804d0fc20b4c6938c85024e088c66a42d3804e0b4463f82a102be049c23182fb18dd0b463be897485432f9c640404d87a61f841e982d105422ab40268a7a85a32a9c80182a1155a152c55885b718a50a865568079155d08be69a804d1905082e487829718d9053e3b481b480cf019c03c80850636024c073882d19521a640a5814f10621cdc397871b1aea082a0a7c4591551039e03c8d3480cf039c0a78079010a328459b8093165e0abc03340e7845e039c0a7cae91659039e03c80850636053c6978b2f1892349c06880e717f508be03c80850636053c09480c3105a2ba457f8b2b15d628bc7e440c380f20214094831b029e2cbc62480d101862fea0a7caad15d2293a07ec40703220b4c393407981fa01e475987370e36282464140fd82ca053c11780790a9a03f459b82ad155639643978d2519a618cc69640fd80f2157c0b2814f045e3acc397873b1aea2aac01d8d25188e0c8c66980fd119a2fe2117c07902ca04a41688e590e5e1cec117900b1e920f64669422f854208bc7a442d1829e2aaa150c73b01261a646d3414f8636059207fce530005027622183ae80f3157c04e80ff165a01ec01a8b1d011a3284300866b195201e43d382af055a0c6c2ec8269084a35ac0ec8a310f6234aa08fcbe7054103fe04e810b01fe046c001830d018d03fe3008121006a37847b9814f030a06d406383e9007600aa04ec165165a157c08f830f01fe027401282d1061e320a04ecaa714e629ec04e861506162aa207fc61901fd0c3e2af80d1011e27f41198ca900f208b4692866d12920a7c5fc430d804a0b4610b860305a2082208fc55f0fd200d404985d901a2269c4fe8867084a047c654822d0d32069c24e890b12060c24480414f8abe19c467b81b508d6053a185cab1160a0f4c0ae82ce8607149c3d7430197923204609838f14f50bee1d0840301590bd60be899885e73c9c64042f1955634b41a08d24840b078469c8467030e13c47798c3d0cb6081465442e985f609c4540836d05da089417089e28393072468141b195522a040d88aa685c3085c55542dd86f60f4c20f42db8806011c41e42d389ca12fa0fdc24703f5071e6428c49027b))) (q (q (ReplayFast.packedGroup 6 0x15e41fa878b083a12dc2d284d11615013e5748c6d0b12013a032c0e91b890186452806e80bb0aa406f404f877232ea026c3d500a206a4320404b80020aac23b404983c2154c11c815716de15fa022c2ed1f9a1bcc192403b8a9a3bbc435403380120f9c099400180022e82017c04900d60d8474e807280271a7420284eb08810016053819d0a063b340894003800a0fd2000c003000200bc0098079016634a2000c0030002024c06480670025007e0ab8306802700cc00980030002024c0648d36802700cc00f8013051a27f2019c0031a4900be00180010271007e0178013003e000c6428d270ef62ab402580031a4e004c00f80930002032469d80350dde31243bd8aad005e32141ec8d990a0a2c5c09e8bfa805f000c00080931a4e030c0648d3a803f000c090804d02ee000c04980010191001627a804509a9000e00280030026017400f802f00662abc0278b3f19ae09046564033805e01740198d3b0006004c00f80d1190e085c012865f04120c0c66b40338026000c00f805d005e034464380650932335a017c013003e000c0688005035e01ec23c809301ce07fc2a981e102e201841e3820100da00ec019802f13ce0f4c79e857f02ba2a92036c2e914f500ce009800301ce11e400281af0126081c009800301ce007c0b8800501a207fc6378c9505c2050c0c3836d00650186009807b0006039c2a983f508c207840498005035e007c23c806d03ee07bc1ec861b0d3601dc07e806119a101de009801f01ce05c40ff80050006034423c81b114f5018607381e10006154c00281af0026007c068809300da07bc1e9869905b614d42d6824706f61e3403d83f508f207dc1ec861b0d3611840b880fd194e32046a981228097126466a401f809601e469a8013009600d40018061000a06bc03d84790126154c14e81e115d20fd41128261115e3d0c79e83d305760c045838699034e0b8400f82f480970014030805d155e2ff4082804b04a6321a025c005035e004c025800280c3004c001825b00ba00140d7847908ce1f5c05c80a919ae01e466a405d81660012025c4790475011e2fd8475008a32f426a404588ea35b2021c5fd0aba2542019c24d0391009e5fc81051555007e0ad8155179d001662380130006001469a8881195237845fc801f0b1211e4095824b19a5007e00980031bc2001423c8d35003e34da002c0791a6e004c6238769000a32a200fc17f1bc201ec15981e10aa60a7465082c28033119c689821e8027000459640038006000408540078a96064a001c0dd0812000c003888100ea06d2003c1ad0006053c06e80058812028a001c005000611e430f4005821a001c00280dc800f004c0d64005800a001c20480190009004e019800302e23b9c04581b50276031c086803b01ba102412c809b0e7a1d5c8004003803e03742048013000606b408681710a9e03da001c11b003e037400181ad018e05c44e881070369004e08d80130006037420483b3018d004e06e811b0a9609442048013188d0016233854b0812083438e80050ebe40a200fc11b01ba0944013801f036a0134049810d06da061414f826d1272040c49a40278006009c01d80c6804f046c06e81151a85007e013810d003e22040d6402781ba046c0c280b1030e40a46b98d5c803f046c06e84090b762c444b28d0b049e017429287b90a2e01140218351042a1e7a009c013000e006600488c88027061c71b82ca80031e54000400f8c92407a000c013003e037469b8079004e0ab40008aad1892008459b8bed19a900060098d37003e037401382ad0bb200040498553008e218427c8de3009600640078097143e0184532830b088e23040b98c5f0dce037a030cd37004e004c00f80dd0aa617640238de31952052c7a483d907a620c43978bd519a5011e009801f01ba34dc01382ad00020d140308077154e2fd402386ad106207ec42a40779a6e037403083d903de137c009801f004e0ab41408345000201dc010893b188e1cd43b5820480ef29946bd846718610186009801f01ba34dc01382ad00c1009e69b80791a6a004c013801f01ba34dc0f581ed07b213e4030cc4719a60c8c6924027802634dc03c80dd003e00042808061155a29940f7888d059e009c553406180c23494009801f000222345fc40619a6e01e469a80211a6e0374009801f0a0207842a981ef07b2334c16e8bbe808f0f64017c037013a3b6a013c14d013d004e009802701ba0c6c69b402782ca009c01788710a4e0f7c0148b670f0635a40f8820f00e600e44b24027800200c42c488711396342c5ed40138026011c06e83df004e2f9c698807903d634ba013c0010026011c030802703fe34da013c027189201e46254027804e019e03c8d36804f0f7c0008d3b004e34bc0ac8faf160a1cd469e81870ed614b2030cc8102362f246098c8702f601e47748c84808f004c0008047062e320408d8bc918263b140bd8c7f1dd2075464240478026000c150806105a22f9c6974013990605942558047002611e418b807700cd02e65fe807917f501de071811e80cf21c44f7862107be00045e08c4b088601e43a58c4903c207bc76d82670cde2c8a009c04702ca12ac00088710a4e004c4ba802700c22f047628c4280c30f7c0988076802721c41ef80611d8a34a4621807910b209ec6e6802700260aea030cbf501fe) (ReplayFast.packedGroup 6 0xac2348c04802732bc65d8bd3183e004c65340a98cda1534176878910121f9c2b587eb0915024615c8c4e811300040528b0b001a0a1c6d9407780020d64669407586b20002034c0211de501860b283d91906016c0008d37019e34d202dc02107a605946418cd307420104200803f188e00146968c9d1a4a141c6d08469029602b469a403f916e0c4c3978bf91aea00fc7e48d2c807f01f40b281f50ae201d4692403195fa34da017c001000a01ac05480ec805b00b417c802f1a4a001401889fd011e187c555811d02fa0ccc1128c83042e238448e80770cc6352a016c005047600bc00289fd02fa00b4555803f011e00140168329023a2aac2f18225190602cc08480f50b76352a016c001000a00b4044403f807e0014623403f89fe016c1128005011e04741948c83042e245c47081bf122900be03e8001000a017401f80b905fe05f4030839b0f4e02340488069001a00ba024c049000102f6000842505160a3c7c08dc4809302344c38090805f012401782a6803f0a6400f8dd70669007e00f8ca881730004002803f05fe05f40468091001a15d42bd80a50fb6131421240b391d2239c13c88e0806300041ef803103a502a617b8000814700040f080cf000a10940d98e7c80fb01f4000409f891e15fa04eca31113e35aa04dc5f314d9025e1ec8aa0812b176402c409383ea07f42ec8263084a2c2c31784cb0dd10166212835903fa22d403e826310522c2c00680588037006c17e4043916a219c27c85d9008501ce1318b0b1f2a176403e8005194203bc03985ae811707f43428235054a0e2481182950aae089c17389c0810b04fc57e408398661cba03dc3d3101e254a038c15900e2122203cc07d000a154c0f081ed036625ac3fa8b2280b318bc3688e9a801f003c2474047828e201a002c0050001010e2368003008e010c22e8059057a1aca005c16f01e500160b282ab033a140c41781a115ea001416483631d4900160ce851d15ea001413585030a6e0592002ce35000a005c3354005818a38d400280790556002a03cce6100a201540ce8a4b1d4601ea01ec2df13ba2812002c0791c6a046c08580c5024200f40d68b99018e008449d8737118e001203dc5031c8100167308055173218ac2938a2d000a058203cc2f9055501962a68fea80c7008472c87370e66363c31d827f012a018a005c00b02c2021408d85c5010a042c090866300c9002e0058145029a066203bcdaf189901ce0fe8ecd0bb2098c2ad85590d6a15142d8406f86ea06bc03e895712560e6c1ce8a8d06560b046b582e30c9d01b62728faf10c60c72033c1a31acd01961c889de80bb176c75440539f5e36b4390404f9e1e1f7201dc2ed007501360b785070bc628744428e27071611c4026808303c500d601a823e809b05bc31c81e71b923edc419404b828a02b201ac0010a0e09bc76485b500fa22d4094828705220b546e28b0b002a00340cd8a1f006a32a4726804d009634d2026c16f0a0e38640ca8fe88097196c19889df01c2202439c8e3117f100d60cb8b48805f0adc1ea401782ca017479e808f006a023401f82ff00f6005c017856f0bb60fd424a842f024a012c0be402f80f600d4046808f00ba3cf400b802f007e0bfc11687a7084a126c027402f8aea15ec24f826107e9005e02e8f3d006a023401f82ff00f61e7422180170aa607842bf864915ae3aa413e4017806a0004046805d1e7a035c22181db1bc200fc17f807b0f4e0d64574802f00ca005c0298547009a276454685ff0c9201a2017c05d1e7a00d4000808d0196034c06b81db1bc21e2c1ac808f005e2ba401f82ff00f6019c212857b0bb60972033c1a11c560404112841d09fe0e6c3188ae105d615fc0338dc51616014c634406788be068c050864a80bb00040478035011a04ec574802f044a00fc17f807b0ae615f42bc83f5084a01b46f087a71906017475484c507362c2c123806e80bb01cc000806d1bc201ec047857307ea15e42118425074e00d404684910a6200bc574803f05fe14440328067002a014c585804d1d9e0ad402e4073807e0bfc03d803500021e9c04785790ae60fd4212808d0afa04ec1ac8ae9005e08940538b230f660d1c2d68247190601be170806f12260c1448e406f93c627b4184862c80db00fc17f822d00f6023c2b983f50af2109401a808d092215f43d3804f82fa0764034403f806a21b401a800115d206d4636808d073200bc11285ef009e32bc2ed8c2f037610942118ea904520b1403685530fba029c037803f057e1a943728f0f074e080c0be84770cc207a40508805034900fe2a9803e80df09942d7406d836a00bc0278caf0002176c7548c2f15d217bc1128c6d00ce08845858561121d019e00085db1d5206ec617802f006a023c0468ae900f6019c28e80a504d63f6400a82b51e660d8c0be81db055218dc06f8705088615d413e40679a3e0284241402f806a00047398ec303fe0f7c017404f809e019c0f08cac80cf019c0da803515d217bc11286bb011a01ec2128e3b04160abc05583631ad5019e00081b5006a2ba42f782250d76023403d810105560abc1cd8067084a219c105817d03b61a4c51884c712d6132c22f404f800206d457485ef044a1aec636807b0b1216fc0278ca702020aac1cd82af00ce0dbc684820a80cf1aec00082af00f60404047856f0af6)) (q (ReplayFast.packedGroup 6 0x7844ac838501550046001800102ca2d9469c835919a60014696840f1905003e0018c83001632a40028d2d08c605947e384051c7a1cbc3318e59125234e45558bf90a16173a005c00102ca044455580831cb1002669284671bc22fe40a48769015232a2003c003000234940b28c830276311c0c584e5000e2cb40118ca9167e2fe45418d750eca04446c28aaa800f13940c5846702763bac0a98071111e388c39b872f0ece19a400480b5016e1c6c0e28d571b16341413b837304923aac29482ee80070164669800100d62aac02083a1004a003c002800b02ca40b400380591886001c007800508ce000c0a680010016033c0358aab0006008461481631895003e0008011001e001c005816510b6033c001806b155609c40098ca900b6312a009c0010022002c0b285df1b42033c035801301161442009c07d0016004400382571789003e000816503fa002c2ef8da1019e003a008c001011207f4008838d15990046000808903fa2b3403e800102ca07f4005806b0112006c096801305ca375416c8011046a0cd419b813b02ce196c00a8bf70002000c0b2800b1b42137c0358aab08c601a200ac1650016177c7648bf48023002c00a85550aae006473a8010803301f40b2800b0112006c09685df1d92000c03f81810032137400f4015800201f40b2800b025a177c76487db03ee00540088393003301f40b2800b0bbe3b24001807f09720604044801b025a02740784011800205940058da1006e004406f81cf18110056000807d02ca002c3ed85df10b600741304013800201f4005816510b604b42ef8ec9052e29d412380130fb60d2c0fb8019002a00761d3822b1ce90066000806b1556000c0108ff517a5005600581650bbe0a5c1238a75053204b404488c30afa0274657800100d62aac00180211fe9004e0b2800b0bbe0a642aa85570ae61c8c03e800b02ca022400d812d0bbe3b24001807f030212e4009881b026e32a2009c1650016177c14c8575025a022404e8c0e800f0004001806b1556002c0b2885b019e157c1388015106201845fc8d371952004c0034015827e000a003c1af0016059442d83d30bbe1cdc399871b0c7630fc1238006801b00043fc83bf02e9002e0b2800100fa00340448005003207f4087801b159a0e340968dc3001601cc16a801d002a02ec6e280331186112c06680cb03be0bac19c8283051606da019c00104361a2c23b87da803b01f4000800d000a002c0fe80190112043c420801b159a0e3415c812d1b8600dc03982d5000601fc12a801d0d2a090c3608057195e00f450288ef05260a6406b80a1075e10740f240198016003409680051a6a000c03f84c3003234b403b8d250a9618cc3ef83f11a71006600680731a6d002e000800d00ea01cc044800503fa34d40358aab00060084283800b19ae34c41d08469159a0ffc019804b17f9002e03e8001001a022400d87e10a0e01d413881fd000601fc0358aab00b62b3465480350015003662380191a6e01d402f800c803334d403a801919a600040358aab00062c9420080410a96008409f804501021cbc6f88467007e2fe46968d25038232a200cc07d1a6a152c03a83d3084616d42f080470742100469c8019008a34940218d2c808f00042a5800300d62aac0108cd9027e01140328cd11e92333a022c00100d62aac001802106d10036039800c806705a476c402b82960bb40c48134804b0d4c001400d8bb20142003c001000601ac5558dc5005600e47254003800e00040b280031052003403980950065001e0008003019e001a009c00100fa07f40d080670582006c08085df046a0a8c1c1880b066e1f6c5a185550e45003e00080550fea1b8c241800f01f6357a001c0031659001e0038b2e80070004012800702ca034400b8003000a26740b58c071aa235040228caa8007059400b80d1004a001c0018ee5005a34ba001c165002e0344012800719560234016807d000205940d0801701a2009400388b50026012402384f908da317c00180971c550236000806b1556301c6a880db18b5004e0098d2e804b2cb400b800100b22cb40b280d1000e34ec01280a5001a00e46d982331956335404c8bfa804b060c596805900020594068800700d62aac0128cd517f60e8402080b11d3e1c4c65587591dca05ac3298a831885003e03e8dbf0182027c007400782ca001c5968001011207f4068816b025a27f404782af045a02441438283050a10940eb808c812300040fe8b0b039a073c0e580bd05d62362046c2eb15990226072800080e701cc000405f80023e54049402b80560002003c0071659014600081fd04c620a458580510e9d0166000835902c9011e03e80010c92125c348809b0fb5004e433802c801f02bc0004007800205942af8013084a08ec003800d011a124424d87db000201641184007800201f411d88671dca1e9c45a806b01a2109408e855f1556371441480a5048e003c0c180911e6e355c15387830f0a366c6b4875b101a001c023810500be194c653405f853e07cc02f85651325011e6ab87851cf62f4c0a082ed0426087469940078a9a001c0238bc4800f308c6538007195d00ce06882368057371414b8b0b00a21582009c16500fa000411d8ee50112060c024813b0bb21784068855f06b2023c02182871b8a00e400982ed1a0a1e143ad8033026a) (ReplayFast.packedGroup 5 0x8003000e0014596800b02da0594004800d1efe00bc11e829b05ad00360018007000a2cb4005816d188e1e745fc8c831556089417086108017000c0038005165a1e745fc80091952051c6418bb9044a0b844764009800a2cb43b88006800b000c0b280071906002c62380050a0e34b400481ed16ca34dc1dc8d388013000c0058c47000a34b40b2800708d200240b48ec9190601fc69a8119001a34dc0268405195209146da814b10fd00360008d350016311c0028d2d02ca001c234800902d2141c728811701b2079c0c18385005632a2005c0030012320c0148007027e021c39b800d001634d2006c07d00520024003800f1a5a04fc04387370e3600344308ca91f9a34da007c00102ca04440018c8305c2000c0078d37010a320a007c003190600a4003800f1a6a04fc04387370e6a1ddc3b58e2f0fda34e2007c003190600240148273000d002e08c8274801300040018c8300fe05945fc800b0012311c11f8111044a0b8408e802713150026001800702ca320c00287e10a0e3b2469683d30b6a0022005c00300fa320c003800b188e054462a8d2d10c200c2005c07d000605940038c83000a141c5b28d2d03da34e416a8d370d3a002c11282e1123d002e00080051a5a0a2473e4009800220940c18e7d014a2c2c5558039048e018a003c003000e2cb40148c830012311c692800f1a6a3ebc3978737001634b4279843b02ca153413a86330a4e3bec669400f800600040058009001e14446968c471a4a001c5968159190605947d780530e6e196c3bb802915fa34dc027852703e20444170400f800600246238d251906001c596800f1a6e00443c98d388023003c69b8009188e34940058d2d000e2cb40b2806d1a6a176c212400f801e10940b2400f8002000c0048c471a4a002c69684e502ca320c2ea80a700de34e2005c001000600246238d25000e2cb40ac8c8302ca002c69a805d1a7213c41ba800f1a6e028c03c87dd063207b40f581e1155607e4097846111f6135c367807a801f000c0048c47190605940058d3500ba34e469280070f262cb2005c003000200246238d25000e2cb46418165141e3ebc69c87370e5e1c6c17c8d3708ce37c438b8cd2800f00246238d2502ca005c69a8007005a2cfc6548023001613c469c400b9a6a059475485b50075001e6968009002e34d400389fc8013002c5968009002e34d2005c003000234940028d2d08c60594641800b195204441ac8aab19a60e840088d35001e396469b87370e6a32844638dab1a720fc44e48a2d02be10ec29388c317f100460008165000a2d9469c80111a6e1f7418c8ecd1ca2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27507 : (runProg 6 (evenMask 217) (s27507,get4 s27507 0) p27507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h18 h21 h22 h38 h44 h52 h72 h77 h82 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6637 u44 44) u52 52) u108 108) u116 116)
  have u89 := (R (R (R (R Z6638 u44 44) u52 52) u108 108) u116 116)
  have u59 := (R (R (R (R Z6639 u44 44) u52 52) u108 108) u116 116)
  have u123 := (R (R (R (R Z6640 u44 44) u52 52) u108 108) u116 116)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z970 91),(R Z5431 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1970 37),(R (R Z7279 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2946⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4134,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z6832 u44 44) u108 108),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2345,(R (R Z7668 u44 44) u108 108),Z2345,Z2345⟩,Z3196⟩,⟨⟨Z565,(R (R Z4771 u8 8) u72 72),Z565,Z565⟩,⟨Z1501,Z6986,Z1501,Z1501⟩,⟨Z2470,(R (R Z7801 u44 44) u108 108),Z2470,Z2470⟩,Z3310⟩,⟨⟨(R Z722 u77 77),(R (R Z4900 u8 8) u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1642,(R (R Z7138 u44 44) u108 108),Z1642,Z1642⟩,(R Z2802 u102 102),Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3839,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u82 82),(R Z5508 u22 22),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7441,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z2980 121)⟩,⟨⟨Z343,Z4246,Z343,Z343⟩,⟨(R Z1330 u25 25),Z6860,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2376 u102 102),Z7704,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4799 u8 8) u22 22) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1536,(R (R Z7012 u52 52) u116 116),Z1536,Z1536⟩,⟨(R u121 Z2529 121),Z7817,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3341⟩,⟨⟨Z768,Z5072,Z768,Z768⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z7154 u44 44) u52 52) u108 108) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2837,Z3577⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u85 85),Z5870,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2150,Z7467,Z2150,Z2150⟩,(R u57 Z3117 57)⟩,⟨⟨Z480,Z4538,Z480,Z480⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6880 u52 52) u116 116),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2409,(R (R Z7769 u44 44) u108 108),Z2409,Z2409⟩,Z3268⟩,⟨⟨(R u13 Z674 13),(R (R Z4824 u8 8) u72 72),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R u27 Z1554 27),Z7028,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2639,Z7834,Z2639,Z2639⟩,Z3386⟩,⟨⟨(R Z798 u8 8),Z5143,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1799,(R (R Z7195 u44 44) u108 108),Z1799,Z1799⟩,Z2869,Z3651⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4022 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1183,Z6749,Z1183,Z1183⟩,⟨Z2276,(R (R Z7483 u52 52) u116 116),Z2276,Z2276⟩,Z3170⟩,⟨⟨Z510,(R (R Z4735 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1426 91),Z6911,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2437,Z7785,Z2437,Z2437⟩,Z3288⟩,⟨⟨Z690,(R (R Z4858 u8 8) u72 72),Z690,Z690⟩,⟨(R u91 Z1596 91),Z7073,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2755,Z3463⟩,⟨⟨Z826,Z5345,Z826,Z826⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7261 u52 52) u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z2905,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3817,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z979 91),(R Z5450 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1974 37),Z7286,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z290,Z4150,Z290,Z290⟩,⟨Z1232,Z6848,Z1232,Z1232⟩,⟨(R Z2353 u38 38),(R (R Z7672 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3201⟩,⟨⟨(R Z587 u44 44),(R (R Z4780 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1507,Z6991,Z1507,Z1507⟩,⟨Z2477,Z7805,Z2477,Z2477⟩,Z3314⟩,⟨⟨(R u13 Z727 13),(R Z4906 u22 22),(R u13 Z727 13),(R u13 Z727 13)⟩,⟨Z1647,Z7142,Z1647,Z1647⟩,Z2806,Z3525⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3860,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5736,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u57 Z2067 57),(R (R Z7454 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4326 u22 22),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z6864 u44 44) u108 108),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2381 u102 102),(R (R (R (R Z7714 u44 44) u52 52) u108 108) u116 116),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3246⟩,⟨⟨(R u13 Z624 13),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u13 Z624 13),(R u13 Z624 13)⟩,⟨Z1540,(R (R Z7016 u44 44) u108 108),Z1540,Z1540⟩,⟨(R u18 Z2548 18),(R (R Z7821 u44 44) u108 108),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3355⟩,⟨⟨(R Z773 u77 77),(R Z5091 u22 22),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u98 Z1753 98),(R (R Z7159 u52 52) u116 116),(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z2847,Z3599⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3895 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1149 21),Z6716,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2162,(R (R Z7471 u44 44) u108 108),Z2162,Z2162⟩,(R u121 Z3136 121)⟩,⟨⟨Z491,Z4594,Z491,Z491⟩,⟨(R u27 Z1398 27),Z6886,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,Z7773,Z2415,Z2415⟩,Z3272⟩,⟨⟨(R u13 Z678 13),(R (R Z4836 u8 8) u72 72),(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u27 Z1564 27),(R (R Z7033 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2700,Z7840,Z2700,Z2700⟩,Z3415⟩,⟨⟨(R Z803 u8 8),Z5171,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7231 u44 44) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2879,Z3666⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4042 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1195 u85 85),Z6759,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 (R u13 Z2291 13) 37),Z7487,(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,Z3175⟩,⟨⟨(R u27 Z522 27),(R (R Z4747 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1430 91),Z6938,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2444,Z7789,Z2444,Z2444⟩,Z3296⟩,⟨⟨Z710,(R (R Z4874 u8 8) u72 72),Z710,Z710⟩,⟨Z1608,(R (R Z7078 u52 52) u116 116),Z1608,Z1608⟩,(R (R Z2777 u22 22) u38 38),Z3471⟩,⟨⟨(R u65 Z872 65),Z5369,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1883 37),(R (R Z7265 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2910 u116 116),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z992 18),(R Z5461 u22 22),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z2028,Z7291,Z2028,Z2028⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4182,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1242,(R (R Z6852 u52 52) u116 116),Z1242,Z1242⟩,⟨Z2359,(R (R Z7683 u52 52) u116 116),Z2359,Z2359⟩,Z3206⟩,⟨⟨Z593,(R (R Z4786 u8 8) u72 72),Z593,Z593⟩,⟨(R Z1521 u22 22),Z7004,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2484 u108 108),Z7809,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3319⟩,⟨⟨Z733,Z4987,Z733,Z733⟩,⟨Z1651,Z7146,Z1651,Z1651⟩,Z2815,Z3547⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3866,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z5748,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u121 Z2100 121),Z7458,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R (R Z3099 u108 108) u116 116) u123 123)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R Z4354 u22 22),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u27 Z1365 27),(R (R Z6868 u44 44) u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2389,Z7718,Z2389,Z2389⟩,(R Z3258 u123 123)⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1544,(R (R Z7020 u44 44) u108 108),Z1544,Z1544⟩,⟨(R u98 Z2584 98),(R (R Z7825 u44 44) u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3373⟩,⟨⟨Z778,(R Z5101 u22 22),Z778,Z778⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z7163 u52 52) u116 116),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R Z2857 u103 103),Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3986 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,(R (R Z6727 u52 52) u116 116),Z1158,Z1158⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7475 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z3143 121)⟩,⟨⟨Z497,Z4662,Z497,Z497⟩,⟨(R u27 Z1402 27),Z6895,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2424,(R (R Z7777 u44 44) u108 108),Z2424,Z2424⟩,Z3276⟩,⟨⟨Z682,(R (R Z4847 u8 8) u72 72),Z682,Z682⟩,⟨(R u27 Z1572 27),Z7041,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7846,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3434⟩,⟨⟨Z809,Z5192,Z809,Z809⟩,⟨(R (R Z1817 u97 97) u103 103),Z7243,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2888,Z3690⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4054,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1201,Z6785,Z1201,Z1201⟩,⟨(R u101 Z2310 101),Z7654,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3181⟩,⟨⟨(R u91 Z546 91),(R (R Z4755 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u21 (R u13 Z1467 13) 21),(R (R Z6942 u52 52) u116 116),(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨Z2451,(R (R Z7793 u52 52) u116 116),Z2451,Z2451⟩,Z3302⟩,⟨⟨Z714,(R (R Z4885 u8 8) u72 72),Z714,Z714⟩,⟨Z1622,Z7109,Z1622,Z1622⟩,Z2784,Z3488⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u22 22),Z5399,(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R u101 Z1902 101),Z7269,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z1003 18),(R Z5492 u22 22),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7437 u44 44) u108 108),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4210,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1253 u72 72),(R (R Z6856 u44 44) u108 108),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2367,Z7700,Z2367,Z2367⟩,Z3210⟩,⟨⟨Z605,(R (R Z4795 u8 8) u72 72),Z605,Z605⟩,⟨Z1527,Z7008,Z1527,Z1527⟩,⟨(R u121 Z2516 121),(R (R Z7813 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3325⟩,⟨⟨Z755,Z5057,Z755,Z755⟩,⟨Z1655,Z7150,Z1655,Z1655⟩,Z2830,Z3564⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1141,Z5839,Z1141,Z1141⟩,⟨(R Z2112 u97 97),Z7462,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨(R u65 Z434 65),Z4498,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1381 91),Z6872,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,Z7725,Z2401,Z2401⟩,(R Z3263 u123 123)⟩,⟨⟨(R u13 (R Z644 u5 5) 13),(R (R Z4815 u8 8) u72 72),(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨Z1549,Z7024,Z1549,Z1549⟩,⟨Z2613,(R (R (R (R Z7829 u44 44) u52 52) u108 108) u116 116),Z2613,Z2613⟩,Z3380⟩,⟨⟨Z787,Z5127,Z787,Z787⟩,⟨Z1773,Z7170,Z1773,Z1773⟩,Z2862,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4002 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1164 21),Z6739,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7479 u52 52) u116 116),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3155⟩,⟨⟨Z506,Z4714,Z506,Z506⟩,⟨(R u91 Z1422 91),Z6906,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2432 u103 103),(R (R Z7781 u44 44) u108 108),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3281⟩,⟨⟨Z686,(R (R Z4854 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1586 91),Z7047,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2738 101),(R (R Z7851 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3445⟩,⟨⟨Z819,(R Z5210 u22 22),Z819,Z819⟩,⟨(R u98 Z1845 98),Z7257,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2895,Z3716⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4094,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1219,Z6792,Z1219,Z1219⟩,⟨Z2329,(R (R Z7660 u44 44) u108 108),Z2329,Z2329⟩,Z3192⟩,⟨⟨(R u91 Z555 91),(R (R Z4764 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1496 u77 77) u89 89),(R (R Z6975 u44 44) u108 108),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨Z2463,(R (R Z7797 u44 44) u108 108),Z2463,Z2463⟩,Z3306⟩,⟨⟨(R Z718 u77 77),(R (R Z4892 u8 8) u72 72),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1629,Z7119,Z1629,Z1629⟩,Z2792,Z3496⟩,⟨⟨(R u27 Z945 27),Z5412,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1960 37),(R (R (R (R Z7274 u44 44) u52 52) u108 108) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2939 121),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z971 91),(R Z5432 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1971 37),Z7280,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4142,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1228,Z6834,Z1228,Z1228⟩,⟨Z2348,(R (R (R (R Z7669 u44 44) u52 52) u108 108) u116 116),Z2348,Z2348⟩,Z3198⟩,⟨⟨Z570,(R (R Z4772 u8 8) u72 72),Z570,Z570⟩,⟨Z1503,Z6987,Z1503,Z1503⟩,⟨Z2471,(R (R Z7802 u44 44) u108 108),Z2471,Z2471⟩,Z3311⟩,⟨⟨Z724,(R (R Z4901 u8 8) u72 72),Z724,Z724⟩,⟨Z1643,Z7139,Z1643,Z1643⟩,(R Z2803 u102 102),Z3521⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5521,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z7442,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z347 u72 72),Z4299,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1345,Z6861,Z1345,Z1345⟩,⟨(R Z2377 u102 102),(R (R Z7705 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R Z3236 u59 59)⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4800 u8 8) u22 22) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1537,Z7013,Z1537,Z1537⟩,⟨(R u121 Z2532 121),(R (R Z7818 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3351⟩,⟨⟨Z770,Z5077,Z770,Z770⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7155 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2839,Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5871,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u98 Z2152 98),(R (R Z7468 u44 44) u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u57 Z3118 57)⟩,⟨⟨Z481,Z4542,Z481,Z481⟩,⟨Z1394,Z6881,Z1394,Z1394⟩,⟨Z2411,Z7770,Z2411,Z2411⟩,Z3269⟩,⟨⟨(R u13 Z675 13),(R (R Z4826 u8 8) u72 72),(R u13 Z675 13),(R u13 Z675 13)⟩,⟨(R u27 Z1558 27),Z7029,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2642 u116 116) u123 123),Z7836,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3390⟩,⟨⟨(R Z799 u8 8),Z5144,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1800,Z7197,Z1800,Z1800⟩,Z2873,Z3658⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4023 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1184,Z6753,Z1184,Z1184⟩,⟨(R u37 Z2278 37),(R (R Z7484 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3172⟩,⟨⟨Z511,(R (R Z4738 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1427 91),Z6912,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,Z7786,Z2438,Z2438⟩,Z3292⟩,⟨⟨Z691,(R (R Z4860 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1597 91),Z7074,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2758,Z3465⟩,⟨⟨(R Z827 u72 72),Z5352,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1879 37),Z7262,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2907 u116 116),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3818,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u91 Z980 91),(R Z5452 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2011,(R (R Z7287 u52 52) u116 116),Z2011,Z2011⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z294 u72 72),Z4154,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1234,(R (R Z6849 u44 44) u108 108),Z1234,Z1234⟩,⟨(R Z2354 u38 38),(R (R Z7674 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3203⟩,⟨⟨(R Z588 u44 44),(R (R Z4782 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1512,Z7001,Z1512,Z1512⟩,⟨Z2481,Z7806,Z2481,Z2481⟩,Z3315⟩,⟨⟨(R u13 Z728 13),(R Z4937 u22 22),(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1648,Z7143,Z1648,Z1648⟩,Z2807,Z3539⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3861,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z5737,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u57 Z2076 57),Z7455,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R Z352 u103 103),(R Z4334 u22 22),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1356 u89 89),(R (R (R (R Z6865 u44 44) u52 52) u108 108) u116 116),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2382,(R (R Z7715 u44 44) u108 108),Z2382,Z2382⟩,Z3247⟩,⟨⟨(R u13 Z630 13),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u13 Z630 13),(R u13 Z630 13)⟩,⟨Z1541,(R (R Z7017 u44 44) u108 108),Z1541,Z1541⟩,⟨(R u18 Z2559 18),(R (R Z7822 u44 44) u108 108),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3357⟩,⟨⟨(R Z774 u77 77),(R Z5095 u22 22),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u98 Z1754 98),Z7160,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R Z2853 u103 103),Z3602⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3974 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1150 21),Z6722,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u98 Z2163 98),(R (R Z7472 u44 44) u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 Z3137 121)⟩,⟨⟨Z492,Z4614,Z492,Z492⟩,⟨(R u27 Z1399 27),Z6892,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,Z7774,Z2418,Z2418⟩,Z3273⟩,⟨⟨(R u13 Z679 13),(R (R Z4838 u8 8) u72 72),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u27 Z1565 27),Z7034,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2703 37),Z7841,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3417⟩,⟨⟨Z804,Z5177,Z804,Z804⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7234 u52 52) u116 116),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R Z2881 u52 52),Z3668⟩⟩,⟨⟨⟨Z183,(R (R Z4043 u8 8) u72 72),Z183,Z183⟩,⟨(R Z1196 u85 85),(R (R Z6760 u52 52) u116 116),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 (R u13 Z2294 13) 37),Z7488,(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,Z3177⟩,⟨⟨(R u27 Z524 27),(R (R Z4749 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1446,(R (R Z6939 u44 44) u108 108),Z1446,Z1446⟩,⟨Z2445,Z7790,Z2445,Z2445⟩,Z3299⟩,⟨⟨Z711,(R (R Z4876 u8 8) u72 72),Z711,Z711⟩,⟨Z1617,Z7079,Z1617,Z1617⟩,(R (R Z2778 u22 22) u38 38),Z3472⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z5370,(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R u37 Z1885 37),Z7266,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2911 u116 116),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z995,(R Z5462 u22 22),Z995,Z995⟩,⟨(R Z2032 u38 38),(R (R Z7427 u44 44) u108 108),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2973 121)⟩,⟨⟨Z300,(R Z4194 u22 22),Z300,Z300⟩,⟨(R Z1248 u72 72),Z6853,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2361,Z7697,Z2361,Z2361⟩,Z3207⟩,⟨⟨Z596,(R (R Z4787 u8 8) u72 72),Z596,Z596⟩,⟨(R Z1524 u22 22),(R (R Z7005 u52 52) u116 116),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2486 u108 108),Z7810,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3321⟩,⟨⟨(R u13 Z735 13),Z4989,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1652,Z7147,Z1652,Z1652⟩,Z2819,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1135,Z5749,Z1135,Z1135⟩,⟨(R u121 Z2102 121),Z7459,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u1 Z415 1),(R Z4358 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6869,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2392,(R (R Z7719 u52 52) u116 116),Z2392,Z2392⟩,(R Z3259 u123 123)⟩,⟨⟨(R u13 (R Z640 u5 5) 13),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨Z1546,(R (R Z7021 u44 44) u108 108),Z1546,Z1546⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z7826 u44 44) u108 108),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3375⟩,⟨⟨Z780,Z5115,Z780,Z780⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7164,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R Z2858 u103 103),Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1160 21),Z6729,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7476,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z3144 121)⟩,⟨⟨Z498,Z4666,Z498,Z498⟩,⟨(R u27 Z1403 27),(R (R Z6897 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,(R (R (R (R Z7778 u44 44) u52 52) u108 108) u116 116),Z2427,Z2427⟩,Z3277⟩,⟨⟨Z683,(R (R Z4849 u8 8) u72 72),Z683,Z683⟩,⟨(R u91 Z1580 91),Z7044,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2729 101),Z7847,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3439⟩,⟨⟨Z810,Z5196,Z810,Z810⟩,⟨Z1818,(R (R Z7244 u52 52) u116 116),Z1818,Z1818⟩,Z2889,Z3691⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4062 u22 22),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1206,(R (R Z6786 u44 44) u108 108),Z1206,Z1206⟩,⟨(R u101 Z2313 101),Z7655,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3186⟩,⟨⟨(R u91 Z548 91),(R (R Z4756 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1477,Z6944,Z1477,Z1477⟩,⟨Z2455,Z7794,Z2455,Z2455⟩,Z3303⟩,⟨⟨Z715,(R (R Z4886 u8 8) u72 72),Z715,Z715⟩,⟨Z1623,(R (R Z7111 u44 44) u108 108),Z1623,Z1623⟩,Z2786,Z3489⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u22 22),Z5400,(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R u101 Z1903 101),Z7270,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2931 121),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1014 u52 52),(R Z5504 u22 22),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7438,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4214,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1307,Z6857,Z1307,Z1307⟩,⟨Z2368,(R (R Z7701 u52 52) u116 116),Z2368,Z2368⟩,Z3211⟩,⟨⟨Z608,(R (R Z4796 u8 8) u72 72),Z608,Z608⟩,⟨Z1531,(R (R Z7009 u44 44) u108 108),Z1531,Z1531⟩,⟨(R u121 Z2519 121),(R (R Z7814 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3326⟩,⟨⟨Z758,(R Z5058 u22 22),Z758,Z758⟩,⟨Z1656,Z7151,Z1656,Z1656⟩,Z2833,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5851,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2117,Z7463,Z2117,Z2117⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z441 65),Z4502,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1387 91),(R (R Z6874 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2402,(R (R Z7728 u52 52) u116 116),Z2402,Z2402⟩,Z3264⟩,⟨⟨Z671,(R (R Z4819 u8 8) u72 72),Z671,Z671⟩,⟨Z1550,Z7025,Z1550,Z1550⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7830 u44 44) u108 108),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3382⟩,⟨⟨Z789,Z5136,Z789,Z789⟩,⟨Z1782,Z7171,Z1782,Z1782⟩,Z2863,Z3642⟩⟩,⟨⟨⟨Z141,(R (R Z4006 u8 8) u72 72),Z141,Z141⟩,⟨Z1173,(R (R Z6741 u44 44) u108 108),Z1173,Z1173⟩,⟨(R (R Z2219 u108 108) u123 123),Z7480,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3158⟩,⟨⟨Z507,Z4722,Z507,Z507⟩,⟨(R u91 Z1423 91),Z6908,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2433 u103 103),Z7782,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3282⟩,⟨⟨Z687,(R (R Z4855 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1590 91),(R (R Z7049 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2740 101),Z7852,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3446⟩,⟨⟨Z822,(R Z5320 u22 22),Z822,Z822⟩,⟨(R u98 Z1848 98),(R (R Z7258 u44 44) u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2899,Z3719⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4122,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z6822 u44 44) u108 108),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2332,(R (R Z7663 u52 52) u116 116),Z2332,Z2332⟩,Z3193⟩,⟨⟨(R u91 Z557 91),(R (R Z4765 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),Z6976,(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨Z2464,(R (R Z7798 u44 44) u108 108),Z2464,Z2464⟩,Z3307⟩,⟨⟨(R Z719 u77 77),(R (R Z4896 u8 8) u72 72),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1631,(R (R Z7121 u44 44) u108 108),Z1631,Z1631⟩,Z2794,Z3510⟩,⟨⟨(R u27 Z954 27),Z5414,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1961 37),(R (R Z7275 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2940 121),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),(R Z5441 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1972 37),(R (R Z7283 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4146,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1229,(R (R Z6835 u52 52) u116 116),Z1229,Z1229⟩,⟨(R Z2350 u38 38),(R (R Z7670 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3199⟩,⟨⟨Z576,(R (R Z4773 u8 8) u72 72),Z576,Z576⟩,⟨Z1504,Z6989,Z1504,Z1504⟩,⟨Z2475,Z7803,Z2475,Z2475⟩,Z3312⟩,⟨⟨(R u13 Z725 13),(R (R Z4902 u8 8) u72 72),(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1644,Z7140,Z1644,Z1644⟩,(R Z2804 u102 102),Z3522⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3858,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5730,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7443,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4314 u22 22),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1352,Z6862,Z1352,Z1352⟩,⟨(R Z2379 u102 102),(R (R Z7712 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3239⟩,⟨⟨(R Z617 u108 108),(R (R (R Z4801 u8 8) u22 22) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1538,Z7014,Z1538,Z1538⟩,⟨(R Z2537 u97 97),(R (R (R (R Z7819 u44 44) u52 52) u108 108) u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3352⟩,⟨⟨(R Z771 u77 77),(R Z5089 u22 22),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7156 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2841,Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u82 82),Z6713,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u98 Z2160 98),(R (R Z7469 u44 44) u108 108),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 Z3123 57)⟩,⟨⟨Z484,Z4546,Z484,Z484⟩,⟨(R u27 Z1395 27),Z6882,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2412,Z7771,Z2412,Z2412⟩,Z3270⟩,⟨⟨(R u13 Z676 13),(R (R Z4827 u8 8) u72 72),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u27 Z1559 27),Z7030,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7838 u52 52) u116 116),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3412⟩,⟨⟨(R Z801 u8 8),Z5146,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1801,(R (R Z7198 u52 52) u116 116),Z1801,Z1801⟩,Z2874,Z3661⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4034 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1193,(R (R Z6757 u44 44) u108 108),Z1193,Z1193⟩,⟨(R u37 Z2281 37),(R (R Z7485 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3173⟩,⟨⟨Z512,(R (R Z4739 u8 8) u72 72),Z512,Z512⟩,⟨(R u91 Z1428 91),Z6935,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2439,(R (R Z7787 u52 52) u116 116),Z2439,Z2439⟩,Z3293⟩,⟨⟨Z708,(R (R Z4861 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1598 91),(R (R Z7075 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2764,Z3469⟩,⟨⟨(R Z828 u72 72),Z5356,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1880 37),Z7263,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2908 u116 116),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),(R Z5457 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2016,(R (R Z7288 u52 52) u116 116),Z2016,Z2016⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4162,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1238,Z6850,Z1238,Z1238⟩,⟨Z2356,(R (R Z7678 u52 52) u116 116),Z2356,Z2356⟩,Z3204⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1513,(R (R Z7002 u44 44) u108 108),Z1513,Z1513⟩,⟨(R Z2482 u108 108),Z7807,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3316⟩,⟨⟨Z729,(R Z4962 u22 22),Z729,Z729⟩,⟨Z1649,Z7144,Z1649,Z1649⟩,Z2808,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z5745,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u121 Z2093 121),Z7456,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z406,(R Z4338 u22 22),Z406,Z406⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z6866 u44 44) u108 108),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2383,(R (R Z7716 u44 44) u108 108),Z2383,Z2383⟩,Z3251⟩,⟨⟨(R u13 Z634 13),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1542,(R (R (R (R Z7018 u44 44) u52 52) u108 108) u116 116),Z1542,Z1542⟩,⟨(R (R Z2562 u34 34) u52 52),(R (R (R (R Z7823 u44 44) u52 52) u108 108) u116 116),(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,Z3359⟩,⟨⟨(R Z776 u77 77),(R Z5098 u22 22),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z7161,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R Z2855 u103 103),Z3603⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3978 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1151 21),Z6723,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2166 u108 108),(R (R Z7473 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z495,Z4658,Z495,Z495⟩,⟨(R u27 Z1400 27),Z6893,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2420,Z7775,Z2420,Z2420⟩,Z3274⟩,⟨⟨(R u13 Z680 13),(R (R Z4842 u8 8) u72 72),(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u27 Z1566 27),Z7036,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7843 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3418⟩,⟨⟨Z806,Z5189,Z806,Z806⟩,⟨(R (R Z1814 u97 97) u103 103),Z7239,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2884 u52 52),Z3670⟩⟩,⟨⟨⟨Z187,(R (R Z4046 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1197 u85 85),Z6782,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2304 101),(R (R Z7636 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3178⟩,⟨⟨(R u91 Z541 91),(R (R Z4752 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 (R u13 Z1455 13) 21),Z6940,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨Z2449,(R (R Z7791 u52 52) u116 116),Z2449,Z2449⟩,Z3300⟩,⟨⟨Z712,(R (R Z4881 u8 8) u72 72),Z712,Z712⟩,⟨Z1620,Z7080,Z1620,Z1620⟩,(R (R Z2779 u22 22) u38 38),Z3473⟩,⟨⟨(R u18 Z898 18),Z5371,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7267,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2916 57),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1000 18),(R Z5463 u22 22),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7430 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2974 121)⟩,⟨⟨Z320,Z4202,Z320,Z320⟩,⟨(R Z1251 u72 72),Z6854,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2362,(R (R Z7698 u44 44) u108 108),Z2362,Z2362⟩,Z3208⟩,⟨⟨Z602,(R (R Z4788 u8 8) u72 72),Z602,Z602⟩,⟨(R Z1525 u22 22),Z7006,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2487 u108 108),Z7811,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3322⟩,⟨⟨(R u13 Z739 13),Z4998,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1653,(R (R Z7148 u52 52) u116 116),Z1653,Z1653⟩,Z2827,Z3551⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3873,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1136,Z5750,Z1136,Z1136⟩,⟨(R u121 Z2106 121),Z7460,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R Z4362 u22 22),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u91 Z1379 91),(R (R Z6870 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2394,Z7720,Z2394,Z2394⟩,(R Z3260 u123 123)⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R (R Z4813 u8 8) u72 72),(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨Z1547,Z7022,Z1547,Z1547⟩,⟨Z2594,(R (R (R (R Z7827 u44 44) u52 52) u108 108) u116 116),Z2594,Z2594⟩,Z3376⟩,⟨⟨Z783,Z5116,Z783,Z783⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z7167 u52 52) u116 116),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z2859,Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3994 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1161 21),Z6731,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2207,Z7477,Z2207,Z2207⟩,(R u121 Z3149 121)⟩,⟨⟨Z501,Z4670,Z501,Z501⟩,⟨(R u27 Z1404 27),Z6899,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2429 u103 103),(R (R Z7779 u44 44) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3279⟩,⟨⟨Z684,(R (R Z4851 u8 8) u72 72),Z684,Z684⟩,⟨(R u91 Z1584 91),Z7045,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2732 101),Z7848,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3441⟩,⟨⟨Z813,Z5205,Z813,Z813⟩,⟨Z1825,Z7245,Z1825,Z1825⟩,Z2893,Z3694⟩⟩,⟨⟨⟨Z191,Z4078,Z191,Z191⟩,⟨Z1208,Z6787,Z1208,Z1208⟩,⟨(R u101 Z2316 101),(R (R Z7656 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3187⟩,⟨⟨(R u91 Z550 91),(R (R Z4757 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),Z6945,(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨(R Z2458 u44 44),Z7795,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3304⟩,⟨⟨Z716,(R (R Z4887 u8 8) u72 72),Z716,Z716⟩,⟨Z1626,Z7113,Z1626,Z1626⟩,Z2788,Z3491⟩,⟨⟨Z936,Z5401,Z936,Z936⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R Z7272 u44 44) u108 108),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2932 121),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3835,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1021,(R Z5506 u22 22),Z1021,Z1021⟩,⟨Z2054,Z7439,Z2054,Z2054⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4226,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u18 Z1321 18),Z6858,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2371,Z7702,Z2371,Z2371⟩,Z3219⟩,⟨⟨(R Z613 u108 108),(R (R Z4797 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1533,Z7010,Z1533,Z1533⟩,⟨(R u121 Z2523 121),Z7815,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3327⟩,⟨⟨Z759,Z5065,Z759,Z759⟩,⟨Z1657,(R (R Z7152 u44 44) u108 108),Z1657,Z1657⟩,Z2834,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5852,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2124,Z7465,Z2124,Z2124⟩,(R u57 Z3111 57)⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4506,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u91 Z1388 91),(R (R Z6878 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2404,(R (R Z7729 u52 52) u116 116),Z2404,Z2404⟩,Z3265⟩,⟨⟨(R u13 Z672 13),(R (R Z4822 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1552,Z7026,Z1552,Z1552⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7831 u44 44) u108 108),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3384⟩,⟨⟨Z793,Z5140,Z793,Z793⟩,⟨Z1787,Z7193,Z1787,Z1787⟩,Z2867,Z3644⟩⟩,⟨⟨⟨Z149,(R (R Z4010 u8 8) u72 72),Z149,Z149⟩,⟨Z1180,(R (R Z6744 u52 52) u116 116),Z1180,Z1180⟩,⟨(R (R Z2220 u108 108) u123 123),Z7481,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3166⟩,⟨⟨Z508,Z4726,Z508,Z508⟩,⟨(R u91 Z1424 91),Z6909,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2434 u103 103),(R (R Z7783 u52 52) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3283⟩,⟨⟨Z688,(R (R Z4856 u8 8) u72 72),Z688,Z688⟩,⟨(R u91 Z1591 91),Z7050,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2748 u85 85),Z3447⟩,⟨⟨(R Z824 u72 72),Z5328,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1851,Z7259,Z1851,Z1851⟩,Z2900,Z3724⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4130 u22 22),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z6825 u52 52) u116 116),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2341,Z7664,Z2341,Z2341⟩,Z3194⟩,⟨⟨(R u91 Z558 91),(R (R Z4766 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),Z6983,(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨Z2465,(R (R (R (R Z7799 u44 44) u52 52) u108 108) u116 116),Z2465,Z2465⟩,Z3308⟩,⟨⟨(R Z720 u77 77),(R (R Z4898 u8 8) u72 72),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1640,(R (R Z7124 u52 52) u116 116),Z1640,Z1640⟩,Z2797,Z3512⟩,⟨⟨(R u91 Z964 91),Z5415,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1962 37),(R (R Z7276 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2942 121),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3816,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z977 91),(R Z5443 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1973 37),Z7284,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4147,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1231,Z6836,Z1231,Z1231⟩,⟨(R Z2351 u38 38),(R (R Z7671 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3200⟩,⟨⟨Z582,(R (R Z4777 u8 8) u72 72),Z582,Z582⟩,⟨Z1506,Z6990,Z1506,Z1506⟩,⟨Z2476,(R (R Z7804 u52 52) u116 116),Z2476,Z2476⟩,Z3313⟩,⟨⟨(R u13 Z726 13),(R (R Z4903 u8 8) u72 72),(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1646,(R (R Z7141 u52 52) u116 116),Z1646,Z1646⟩,(R Z2805 u102 102),Z3524⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5735,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R Z2063 u72 72) u102 102),Z7453,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4322 u22 22),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z6863 u44 44) u108 108),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R Z2380 u102 102),(R (R Z7713 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3245⟩,⟨⟨(R u13 Z621 13),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1539,Z7015,Z1539,Z1539⟩,⟨Z2541,(R (R Z7820 u44 44) u108 108),Z2541,Z2541⟩,Z3353⟩,⟨⟨(R Z772 u77 77),(R Z5090 u22 22),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u98 Z1752 98),(R (R Z7157 u44 44) u108 108),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2845,Z3598⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3888,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z6714,Z1148,Z1148⟩,⟨(R u98 Z2161 98),(R (R (R (R Z7470 u44 44) u52 52) u108 108) u116 116),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u121 Z3132 121)⟩,⟨⟨Z486,Z4550,Z486,Z486⟩,⟨(R u27 Z1397 27),Z6883,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,(R (R Z7772 u52 52) u116 116),Z2414,Z2414⟩,Z3271⟩,⟨⟨(R u13 Z677 13),(R (R Z4834 u8 8) u72 72),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u27 Z1560 27),(R (R Z7032 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7839 u52 52) u116 116),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3413⟩,⟨⟨(R Z802 u8 8),Z5165,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1811,Z7200,Z1811,Z1811⟩,Z2875,Z3663⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4038 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1194,Z6758,Z1194,Z1194⟩,⟨(R u37 (R u13 Z2285 13) 37),Z7486,(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,Z3174⟩,⟨⟨(R u27 Z518 27),(R (R Z4740 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1429 91),Z6937,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2443,Z7788,Z2443,Z2443⟩,Z3294⟩,⟨⟨Z709,(R (R Z4866 u8 8) u72 72),Z709,Z709⟩,⟨Z1606,Z7076,Z1606,Z1606⟩,(R (R Z2776 u22 22) u38 38),Z3470⟩,⟨⟨(R Z829 u72 72),Z5366,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1882 37),Z7264,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2909,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R Z5460 u22 22),Z989,Z989⟩,⟨Z2019,(R (R Z7289 u52 52) u116 116),Z2019,Z2019⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4178,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1240,Z6851,Z1240,Z1240⟩,⟨Z2358,(R (R Z7682 u52 52) u116 116),Z2358,Z2358⟩,Z3205⟩,⟨⟨Z592,(R (R Z4785 u8 8) u72 72),Z592,Z592⟩,⟨Z1516,Z7003,Z1516,Z1516⟩,⟨(R Z2483 u108 108),(R (R Z7808 u52 52) u116 116),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3317⟩,⟨⟨Z732,Z4979,Z732,Z732⟩,⟨Z1650,(R (R Z7145 u44 44) u108 108),Z1650,Z1650⟩,Z2813,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5747,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u121 Z2096 121),(R (R Z7457 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R u1 Z408 1),(R Z4342 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z6867 u44 44) u108 108),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2388,(R (R Z7717 u44 44) u108 108),Z2388,Z2388⟩,Z3257⟩,⟨⟨(R u13 Z637 13),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u13 Z637 13),(R u13 Z637 13)⟩,⟨Z1543,(R (R Z7019 u44 44) u108 108),Z1543,Z1543⟩,⟨(R u98 Z2573 98),(R (R Z7824 u44 44) u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3372⟩,⟨⟨Z777,(R Z5100 u22 22),Z777,Z777⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z7162,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R Z2856 u103 103),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3982 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1152 21),(R (R Z6724 u44 44) u108 108),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2170,Z7474,Z2170,Z2170⟩,(R u121 Z3142 121)⟩,⟨⟨Z496,Z4659,Z496,Z496⟩,⟨(R u27 Z1401 27),(R (R Z6894 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2421,(R (R Z7776 u44 44) u108 108),Z2421,Z2421⟩,Z3275⟩,⟨⟨(R u13 Z681 13),(R (R Z4845 u8 8) u72 72),(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R u27 Z1570 27),Z7038,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7845 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3432⟩,⟨⟨Z807,Z5191,Z807,Z807⟩,⟨(R Z1815 u97 97),(R (R Z7241 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2887,Z3689⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4050,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1198 u85 85),Z6784,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2307 101),(R (R Z7653 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3180⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 (R u13 Z1461 13) 21),Z6941,(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨Z2450,(R (R Z7792 u52 52) u116 116),Z2450,Z2450⟩,Z3301⟩,⟨⟨Z713,(R (R Z4884 u8 8) u72 72),Z713,Z713⟩,⟨Z1621,Z7081,Z1621,Z1621⟩,Z2783,Z3475⟩,⟨⟨(R (R u18 (R Z904 u17 17) 18) u22 22),Z5372,(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R u101 Z1901 101),(R (R Z7268 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2926 57),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z1001 18),(R Z5490 u22 22),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7435,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4206,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1252 u72 72),Z6855,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2365,Z7699,Z2365,Z2365⟩,Z3209⟩,⟨⟨Z603,(R (R Z4792 u8 8) u72 72),Z603,Z603⟩,⟨(R Z1526 u22 22),Z7007,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u57 Z2490 57),(R (R Z7812 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3323⟩,⟨⟨Z749,Z5008,Z749,Z749⟩,⟨Z1654,Z7149,Z1654,Z1654⟩,Z2829,Z3563⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3874,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1137,Z5751,Z1137,Z1137⟩,⟨(R u121 Z2109 121),(R (R Z7461 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R (R Z3102 u108 108) u116 116) u123 123)⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R Z4366 u22 22),(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R u91 Z1380 91),Z6871,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2398,Z7724,Z2398,Z2398⟩,(R Z3262 u123 123)⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R (R Z4814 u8 8) u72 72),(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨Z1548,(R (R Z7023 u52 52) u116 116),Z1548,Z1548⟩,⟨Z2606,(R (R (R (R Z7828 u44 44) u52 52) u108 108) u116 116),Z2606,Z2606⟩,Z3378⟩,⟨⟨Z784,Z5125,Z784,Z784⟩,⟨Z1765,(R (R Z7168 u52 52) u116 116),Z1765,Z1765⟩,Z2861,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3998 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1163 21),Z6737,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2214,Z7478,Z2214,Z2214⟩,(R u121 Z3150 121)⟩,⟨⟨Z504,Z4710,Z504,Z504⟩,⟨(R u91 Z1421 91),Z6900,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2430 u103 103),(R (R Z7780 u44 44) u108 108),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3280⟩,⟨⟨Z685,(R (R Z4852 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1585 91),(R (R Z7046 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2734 101),(R (R Z7849 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3443⟩,⟨⟨Z816,Z5206,Z816,Z816⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),Z7246,(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,Z2894,Z3696⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4082,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1210,(R (R Z6789 u52 52) u116 116),Z1210,Z1210⟩,⟨(R Z2325 u77 77),Z7657,(R Z2325 u77 77),(R Z2325 u77 77)⟩,Z3188⟩,⟨⟨(R u91 Z554 91),(R (R Z4761 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z6973,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2460 u44 44),Z7796,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3305⟩,⟨⟨Z717,(R (R Z4888 u8 8) u72 72),Z717,Z717⟩,⟨Z1628,(R (R Z7114 u52 52) u116 116),Z1628,Z1628⟩,Z2790,Z3495⟩,⟨⟨(R u27 Z941 27),Z5402,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1959 37),(R (R Z7273 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2933 121),Z3764⟩⟩⟩,⟨⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨Z1032,(R Z5507 u22 22),Z1032,Z1032⟩,⟨(R (R Z2058 u102 102) u103 103),(R (R Z7440 u52 52) u116 116),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z326 u5 5),Z4242,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u18 Z1324 18),(R (R Z6859 u52 52) u116 116),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2374,Z7703,Z2374,Z2374⟩,(R Z3233 u59 59)⟩,⟨⟨(R Z614 u108 108),(R (R Z4798 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1534,Z7011,Z1534,Z1534⟩,⟨(R u121 Z2525 121),Z7816,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3339⟩,⟨⟨Z760,Z5066,Z760,Z760⟩,⟨Z1658,(R (R Z7153 u44 44) u108 108),Z1658,Z1658⟩,Z2836,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5869,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u98 Z2148 98),Z7466,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z3112 57)⟩,⟨⟨Z459,Z4526,Z459,Z459⟩,⟨(R u91 Z1390 91),(R (R Z6879 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2406,Z7731,Z2406,Z2406⟩,Z3266⟩,⟨⟨(R u13 Z673 13),(R (R Z4823 u8 8) u72 72),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1553,(R (R Z7027 u52 52) u116 116),Z1553,Z1553⟩,⟨Z2632,(R (R Z7833 u52 52) u116 116),Z2632,Z2632⟩,Z3385⟩,⟨⟨Z796,Z5141,Z796,Z796⟩,⟨Z1788,Z7194,Z1788,Z1788⟩,Z2868,Z3645⟩⟩,⟨⟨⟨Z161,(R (R Z4014 u8 8) u72 72),Z161,Z161⟩,⟨Z1182,Z6745,Z1182,Z1182⟩,⟨(R (R Z2221 u108 108) u123 123),Z7482,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3168⟩,⟨⟨Z509,Z4730,Z509,Z509⟩,⟨(R u91 Z1425 91),(R (R Z6910 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2435,Z7784,Z2435,Z2435⟩,Z3284⟩,⟨⟨Z689,(R (R Z4857 u8 8) u72 72),Z689,Z689⟩,⟨(R u91 Z1592 91),Z7071,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2753,Z3449⟩,⟨⟨(R Z825 u72 72),Z5341,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u98 Z1857 98),Z7260,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2901,Z3742⟩⟩,⟨⟨⟨Z247,(R Z4131 u22 22),Z247,Z247⟩,⟨(R (R Z1225 u8 8) u22 22),Z6830,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2342,(R (R Z7667 u44 44) u108 108),Z2342,Z2342⟩,Z3195⟩,⟨⟨Z560,(R (R Z4768 u8 8) u72 72),Z560,Z560⟩,⟨Z1500,(R (R Z6985 u44 44) u108 108),Z1500,Z1500⟩,⟨Z2469,(R (R Z7800 u44 44) u108 108),Z2469,Z2469⟩,Z3309⟩,⟨⟨(R Z721 u77 77),(R (R Z4899 u8 8) u72 72),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1641,Z7137,Z1641,Z1641⟩,(R Z2800 u102 102),Z3517⟩,⟨⟨(R u91 Z967 91),Z5417,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1969 37),(R (R Z7277 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27507 ok27507)
